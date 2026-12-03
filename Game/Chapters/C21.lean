import Game.Support

/-! 第21章　从分数走向实数 · 原书第21章。观察同一条运算规律怎样延伸到数轴上的新数。 -/

namespace PrimaryMath.C21
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-21-1"
    title := "第 139 关 · 对任意长的线段合并三份"
    upstreamTitle := some "21"
    intro := "盒里装着一条长度未知的线段。one、two、three 分别表示一份、两份、三份的长度。即使长度写不成分数，也能用“两份”的含义把三段接起来。"
    conclusion := "这条解释只使用份数的含义，不需要量出原线段的长度。"
    prelude := classroom
    context := #["X : Type", "join : X → X → X", "one two three : X", "pair : join one one=two", "next : join two one=three"]
    challenge := challenge% (X : Type) (join : X → X → X) (one two three : X) (pair : join one one=two) (next : join two one=three) :
      join (join one one) one=three := by
        rw [pair]
        exact next
    hints := #[hint "先把最左边两份换成 two，再用“两份＋一份＝三份”。X 表示任意一类可以接合的量。", correction "先把最左边两份换成 two，再用“两份＋一份＝三份”。X 表示任意一类可以接合的量。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "数轴上还有无法写成两个整数之比的数。书中继续使用实数运算的基本性质，例如相等的长度可替换、分配律仍成立。这里先体验使用假设，后面再认识一个无理数。"}
    ]
  } #[
    fact "把前两段合成两份",
    fact "再接一段得到三份"
  ] (wrongMoves := #[{id := "other", label := "把一份直接当作三份", code := "exact pair"}])
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-21-2"
    title := "第 140 关 · 为什么三条对角线加两条就是五条"
    upstreamTitle := some "21"
    intro := "一条正方形对角线的长度可以暂时叫 d。copies n 表示 n 条这样的对角线接起来的长。只用“合并同单位的份数”这条规律，证明 3 份加 2 份等于 5 份。"
    conclusion := "证明对任意满足这条加法规律的长度成立，连 d 的分数写法都不需要。"
    prelude := classroom
    context := #["X : Type", "join : X → X → X", "copies : Nat → X", "merge : ∀ a b, join (copies a) (copies b)=copies (a+b)"]
    challenge := challenge% (X : Type) (join : X → X → X) (copies : Nat → X) (merge : ∀ a b, join (copies a) (copies b)=copies (a+b)) :
      join (copies 3) (copies 2)=copies 5 := by
        exact merge 3 2
    hints := #[hint "规律 merge 对任意两份数成立。把这次实际使用的两个份数交给它。", correction "规律 merge 对任意两份数成立。把这次实际使用的两个份数交给它。"]
  } #[
    fact "把三份和两份写成同一单位下的和"
  ] (wrongMoves := #[{id := "other", label := "合并时把两份数相乘", code := "exact merge 3 3"}])
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

private def concept21 : Reading where
  lang := "zh"
  title := "概念与例题 · 用符号代表一段未知长"
  body := "用一个字母表示一个数，可以先凭数量关系推理，最后才决定要不要测量它。\n\n**例**　把长度叫 d 的带子接三段，再接两段，得到五份 d。即使 d 的小数还没量准，份数关系也能判定。"

def level03 : Level := withMoves {
    id := "pm-21-3"
    title := "第 139A 关 · 量不准也能做代数运算"
    upstreamTitle := some "21｜例题"
    intro := "一条斜边长度暂记 d，照片放大三倍后又复制两份。先数共几份原长，再用 d＝1.4 的近似值估计。"
    conclusion := "份数关系可以精确，代入的近似可能带有误差。"
    prelude := classroom
    challenge := challenge%  :
      ∃ count : Nat, (count=2*3) ∧
      ∃ approx : Rat, approx=count*1.4 := by
        pm_step count : Nat where count=2*3 using 6
        pm_finish approx : Rat where approx=count*1.4 using 8.4
    hints := #[hint "先对份数计算，最后代入近似值。", correction "先对份数计算，最后代入近似值。"]
    readings := #[concept21]
  } #[
    pick "合并两次操作" "5" #[option "6", option "5", option "9"],
    pick "最后才代入近似长度" "7" #[option "7", option "6.4", option "8.4"]
  ]

def level04 : Level := withMoves {
    id := "pm-21-4"
    title := "第 140A 关 · 替换等长的未知量"
    upstreamTitle := some "21｜性质"
    intro := "给任意一种可拼接的量 X。甲和乙等长，把它们分别接到同一条绳的左端、再接到同一条绳的右端。证明两种替换都合法。"
    conclusion := "即使不知道具体数值，等量替换也能工作。"
    prelude := classroom
    context := #["X : Type", "join : X → X → X", "a b c : X", "same : a=b"]
    challenge := challenge% (X : Type) (join : X → X → X) (a b c : X) (same : a=b) :
      join a c=join b c ∧ join c a=join c b := by
        constructor
        exact congrArg (fun z => join z c) same
        exact congrArg (join c) same
    hints := #[hint "在目标中按已知等式改写其中一段。", correction "在目标中按已知等式改写其中一段。"]
    readings := #[concept21]
  } #[
    fact "分左右两个位置检查",
    fact "换掉作为左段的量",
    fact "换掉作为右段的量"
  ] (wrongMoves := #[{id := "other", label := "只交出原来的等式便算两项都完成", code := "exact same"}])

def world : World where
  id := "pm-21"
  title := "第21章　从分数走向实数"
  group := "分数"
  description := "原书第21章。观察同一条运算规律怎样延伸到数轴上的新数。"
  prerequisites := #["pm-20"]
  levels := #[
    level01, level03, level02, level04
  ]

end PrimaryMath.C21
