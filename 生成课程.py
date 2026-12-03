"""从引擎导出的 Lean 课程生成逐关讲义、章节索引和可独立编译的参考解。"""

from collections import Counter
from statistics import median
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parent
GAME_URL = "https://ai4mathproject.github.io/brick_pmath/"


def exported_levels():
    # World metadata is shared by reference inside the browser module.
    # Omit that object for each lesson so the JSON stream stays small.
    script = """
    import {levels} from './course/compiled.mjs';
    console.log(JSON.stringify(levels.map(({authoredCourse,...lesson}) => lesson)));
    """
    raw = subprocess.check_output(
        ["node", "--input-type=module", "-e", script], cwd=ROOT, text=True
    )
    return json.loads(raw)


def brick_labels(level):
    labels = {}
    for brick in level["blocks"]:
        choices = brick.get("args")
        if choices is None:
            labels[brick["code"]] = brick["label"]
        else:
            for choice in choices:
                code = brick["code"].replace("{arg}", choice["value"])
                labels[code] = f"{brick['label']}（{choice['label']}）"
    return labels


def source_ref(ref):
    source, sep, role = ref.partition("｜")
    if source.isdigit():
        source = f"原书第 {source} 章"
    elif source[:1].isdigit() and "." in source:
        source = "§" + source
    return f"{source} · {role}" if sep else source


def write_concept_guide(worlds):
    """Read exactly the concept cards and activity kinds shown in the game."""
    prefix = "概念与例题 · "
    guide = [
        "# 概念与例题",
        "定义给出判定条件，例题示范怎样使用它。想知道一条性质为什么成立，"
        "可以打开定理关拼证明。想知道少了哪个条件会出错，可以打开反例关。",
        "例如，算术平方根要同时满足「非负」和「平方验回原数」。"
        "3 和 −3 平方都是 9，√9 取 3。把两个根号直接相加却可能出错："
        "√(9＋16)＝5，而 √9＋√16＝7。",
    ]
    roles = ["定义", "例题", "性质", "定理", "反例", "应用"]
    for lessons in worlds.values():
        topics = {}
        for level in lessons:
            for reading in level.get("readings", []):
                if not reading["title"].startswith(prefix):
                    continue
                topic = reading["title"][len(prefix):]
                body, by_role = topics.setdefault(topic, (reading["body"], {}))
                if body != reading["body"]:
                    raise ValueError(f"{topic} 的概念卡正文不一致")
                role = level["upstreamTitle"].split("｜")[-1]
                if role not in roles:
                    raise ValueError(f"{level['id']} 的学习活动没有分类")
                number, title = level["title"].split(" · ", 1)
                label = number.split()[1] + " " + title
                link = f"[{label}]({GAME_URL}?lang=zh&level={level['id']})"
                by_role.setdefault(role, []).append(link)
        if not topics:
            continue
        guide.append("## " + lessons[0]["worldTitle"])
        for topic, (body, by_role) in topics.items():
            guide.extend(["### " + topic, body])
            rows = ["| 学习活动 | 试玩 |", "|---|---|"]
            rows.extend(f"| {role} | {' · '.join(by_role[role])} |" for role in roles if role in by_role)
            guide.append("\n".join(rows))
    (ROOT / "概念与例题.md").write_text("\n\n".join(guide) + "\n")


def named_routes(level):
    """withMethods appends distinct proofs after any parameter variants."""
    names = [r["title"].removeprefix("解法 · ") for r in level.get("readings", [])
             if r["title"].startswith("解法 · ")]
    if not names:
        return {}
    routes = level["fixtures"]["valid"]
    start = len(routes) - len(names) + 1
    return {0: names[0], **{start+i: name for i, name in enumerate(names[1:])}}


def write_brick_inventory(worlds):
    levels = [level for lessons in worlds.values() for level in lessons]
    menus = Counter(len(l["blocks"]) for l in levels)
    lengths = Counter(len(l["fixtures"]["valid"][0].splitlines()) for l in levels)
    def summary(counts):
        return (f"{min(counts)}–{max(counts)}，中位数 {median(list(counts.elements())):g}，"
                f"平均 {sum(k*n for k,n in counts.items()) / len(levels):.2f}")
    lines = [
        "# 逐关积木数与一题多解",
        f"共 {len(levels)} 关。工具箱大小为 {summary(menus)}。主参考解步数为 {summary(lengths)}。",
        "工具箱按关卡配置的动作按钮计数，同一块的下拉选项合算一块，错因卡也占一个按钮。逐关表另列按菜单参数展开后的预设动作数。"
        "步数按实际拼上的积木计，同一积木可以重复使用。参考解长度表示一条已验证的路线。",
    ]
    distribution = ["| 种数或步数 | 这种大小的工具箱（关） | 主参考解用这么多步（关） |", "|---:|---:|---:|"]
    for size in sorted(menus.keys() | lengths.keys()):
        distribution.append(f"| {size} | {menus[size]} | {lengths[size]} |")
    lines.extend(["## 分布", "\n".join(distribution), "## 同一目标的不同数学方法"])
    methods = ["| 试玩 | 工具箱 | 方法与步数 |", "|---|---:|---|"]
    def link(level):
        return f"[{level['title']}]({GAME_URL}?lang=zh&level={level['id']})"
    for level in levels:
        names = named_routes(level)
        proofs = level["fixtures"]["valid"]
        if names:
            routes = "、".join(f"{name} {len(proofs[i].splitlines())} 步" for i,name in names.items())
            methods.append(f"| {link(level)} | {len(level['blocks'])} | {routes} |")
    lines.extend(["同一题更换方法时目标相同，可以使用不同积木和不同步数。另有一些开放题接受不同数值、分解顺序或多组答案。", "\n".join(methods)])
    for lessons in worlds.values():
        rows = ["| 试玩 | 工具箱（块） | 展开参数后（项） | 主参考解（步） | 备选参考解（步） |", "|---|---:|---:|---:|---|"]
        for level in lessons:
            proofs = level["fixtures"]["valid"]
            names = named_routes(level)
            alternatives = "、".join(f"{names.get(i,'备选')} {len(proofs[i].splitlines())}" for i in range(1,len(proofs))) or "—"
            expanded = sum(len(b.get("args") or [None]) for b in level["blocks"])
            rows.append(f"| {link(level)} | {len(level['blocks'])} | {expanded} | {len(proofs[0].splitlines())} | {alternatives} |")
        lines.extend(["## "+lessons[0]["worldTitle"], "\n".join(rows)])
    (ROOT / "逐关积木数与一题多解.md").write_text("\n\n".join(lines)+"\n")


def append_example(buf, level):
    names = named_routes(level)
    for i, proof in enumerate(level["fixtures"]["valid"]):
        name = names.get(i, "参考解" if i == 0 else "备选解")
        buf.append("/- " + level["title"] + " · " + name + " -/")
        buf.append(level["theoremHeader"].replace("theorem brickChallenge ", "example ", 1))
        buf.extend("  " + line for line in proof.splitlines())
        buf.append("")


def main():
    levels = exported_levels()
    base = levels[0]["prelude"]
    examples = ["import Lean", "set_option maxRecDepth 8000", "", base, ""]
    # Additional environments are verified exactly as shipped. One later chapter
    # reuses a proved theorem from chapter 34.
    environment_names = {}
    docs = [
        "# brick_pmath · 全书逐关设计",
        "依据伍鸿熙《数学家讲解小学数学》。各章的 Lean 源文件包含题面、数学命题、"
        "操作积木、错因提示和参考解。下文列出积木的一条可行路径。",
    ]
    contents = [
        "# brick_pmath · 章节与关卡索引",
        f"全书五部分、42 章、{len(levels)} 关。字母后缀表示紧跟原题的练习或证明，原有关号继续使用。"
        "各章的概念卡、已解例题和分类试玩入口见[概念与例题](概念与例题.md)。",
    ]
    game_worlds = {}
    for level in levels:
        game_worlds.setdefault(level["worldId"], []).append(level)

    write_concept_guide(game_worlds)
    write_brick_inventory(game_worlds)
    group = None
    for world, lessons in game_worlds.items():
        first = lessons[0]
        ch = int(world.split("-")[1])
        file = f"Game/Chapters/C{ch:02}.lean"
        title = first["worldTitle"]
        source, teaching = first["worldDescription"].split("。", 1)
        if first["worldGroup"] != group:
            group = first["worldGroup"]
            contents.extend(["## " + group, "| 游戏章节 | 教材映射 | 关号 | 本章怎样教 |",
                             "|---|---|---|---|"])
        start = first["title"].split()[1]
        end = lessons[-1]["title"].split()[1]
        contents.append(
            f"| [{title}]({file}) | {source} | {start}–{end}（{len(lessons)} 关） | {teaching} |"
        )
        docs.extend(["## " + title, f"{source}。{teaching} [本章 Lean 关卡]({file})"])
        for level in lessons:
            reference = level["fixtures"]["valid"][0]
            labels = brick_labels(level)
            path = [labels[line] for line in reference.splitlines()]
            docs.append("### " + level["title"])
            docs.append(source_ref(level["upstreamTitle"]) + "　" + level["intro"])
            names = named_routes(level)
            docs.append("**" + names.get(0, "一种拼法") + "**　" + " → ".join(path))
            for i, route in enumerate(level["fixtures"]["valid"][1:], 1):
                docs.append("**" + names.get(i, "另一种拼法") + "**　" +
                            " → ".join(labels[line] for line in route.splitlines()))
            docs.append("**提示**　" + level["hints"][0]["text"])
            docs.append("**过关后**　" + level["conclusion"])
            env = level["prelude"]
            if not env.startswith(base):
                raise ValueError(f"{level['id']} 与共同环境不一致")
            tail = env[len(base):].strip()
            if tail:
                # Keep each environment private, even when another imports a
                # longer chain containing some of the same earlier theorems.
                is_new = tail not in environment_names
                scope = environment_names.setdefault(tail, f"PracticeEnv{len(environment_names)+1}")
                examples.extend([f"namespace {scope}", ""])
                if is_new:
                    examples.extend([tail, ""])
            append_example(examples, level)
            if tail:
                examples.extend([f"end {scope}", ""])
    # Contents table rows need to be adjacent in Markdown.
    index_text = ""
    for row in contents:
        if row.startswith("|") and index_text.rstrip().endswith("|"):
            index_text += row + "\n"
        else:
            index_text += ("\n" if index_text else "") + row + "\n"
    (ROOT / "章节索引.md").write_text(index_text)
    (ROOT / "全书逐关设计.md").write_text("\n\n".join(docs) + "\n")
    (ROOT / "全课程参考解.lean").write_text("\n".join(examples))
    print(f"从 Lean 回读 {len(game_worlds)} 章、{len(levels)} 关。")


if __name__ == "__main__":
    main()
