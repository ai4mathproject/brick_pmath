import Game.Support

/-! Opening lessons on encoding and reading natural numbers in decimal notation. -/

namespace PrimaryMath.Decimal
open Lean4Bricks

def groupingNote : Reading := {
  lang := "zh", title := "概念与例题 · 十进制怎样记录数量"
  body := "十进制用位置记住单位。右起第一栏数一，往左一栏数十，再往左数百。十个小单位可以换成一个左邻栏的单位，总量保持相同。\n例：12 捆每捆十支，另有 4 支。10 捆装一箱后，是 1 箱、2 捆、4 支，依次写下 124。读回去就是 1×100 ＋ 2×10 ＋ 4×1。"
}

def grouping : Level := withMoves {
  id := "pm-01-33", title := "第 1D 关 · 一批铅笔怎样记成一串数字"
  upstreamTitle := some "1.1–1.2｜定义"
  intro := "仓库有 23 捆铅笔和 16 支散笔。每十支扎一捆，每十捆装一箱。交接单只写一串数字，接班的人怎样知道一共有多少支？请依次整理散笔和整捆，让每栏最后都只用一位数字。"
  conclusion := "2 箱、4 捆、6 支写成 246。位置记单位，数字记份数。读回总量，246 ＝ 2×100 ＋ 4×10 ＋ 6×1。"
  prelude := classroom
  challenge := challenge% :
    ∃ loose : Nat × Nat, (10*loose.1+loose.2 = 23*10+16 ∧ loose.2 < 10) ∧
    ∃ packed : Nat × Nat, (10*packed.1+packed.2 = loose.1 ∧ packed.2 < 10) ∧
    ∃ ds : List Nat, ds = [packed.1,packed.2,loose.2] ∧ PMath.readsAs 10 ds (23*10+16) := by
      pm_step loose : Nat × Nat where 10*loose.1+loose.2 = 23*10+16 ∧ loose.2 < 10 using (24,6)
      pm_step packed : Nat × Nat where 10*packed.1+packed.2 = loose.1 ∧ packed.2 < 10 using (2,4)
      pm_finish ds : List Nat where ds = [packed.1,packed.2,loose.2] ∧ PMath.readsAs 10 ds (23*10+16) using [2,4,6]
  hints := #[hint "先只处理 16 支散笔。每扎成一捆，这一捆要放到原有的 23 捆旁边。",
    correction "先把你的记录换回支数，检查总数有没有变。整理过的一栏最多剩九份。"]
  readings := #[groupingNote]
} #[
  pick "把散笔尽量扎成捆。现在共有几捆，另有几支？" "(23,6)"
    #[option "(23,6)" "23 捆、6 支", option "(24,6)" "24 捆、6 支", option "(23,16)" "23 捆、16 支"],
  pick "再把整捆尽量装箱。共有几箱，箱外留几捆？" "(2,14)"
    #[option "(2,14)" "2 箱、14 捆", option "(1,14)" "1 箱、14 捆", option "(2,4)" "2 箱、4 捆"],
  pick "从箱、捆、散支三栏写出交接单上的数" "[6,4,2]"
    #[option "[2,4,6]" "246", option "[6,4,2]" "642", option "[2,6,4]" "264"]
]

def readBack : Level := withMoves {
  id := "pm-01-34", title := "第 1E 关 · 507 中的零在记录什么"
  upstreamTitle := some "1.2、1.6–1.7｜例题"
  intro := "507 写的是 5 个百、0 个十、7 个一。用乘法读回去，507 ＝ 5×100 ＋ 0×10 ＋ 7×1。现在你收到另一批货，有 6 个百和 8 个一。请给它写交接单，再检查擦掉中间一位会发生什么。"
  conclusion := "608 ＝ 6×100 ＋ 0×10 ＋ 8×1。擦掉零就成了 68，数字 6 从表示六百变成了表示六十。"
  prelude := classroom
  challenge := challenge% :
    ∃ total : Nat, (total = PMath.readIn 10 [6,0,8]) ∧
    ∃ ds : List Nat, (PMath.readsAs 10 ds total) ∧
    ∃ parts : Nat × Nat, parts.1 = 6*100 ∧ parts.2 = 6*10 := by
      pm_step total : Nat where total = PMath.readIn 10 [6,0,8] using 6*100+0*10+8*1
      pm_step ds : List Nat where PMath.readsAs 10 ds total using [6,0,8]
      pm_finish parts : Nat × Nat where parts.1 = 6*100 ∧ parts.2 = 6*10 using (600,60)
  hints := #[hint "把 507 的每一项同它的栏名配对，再用相同的三个单位读新货单。",
    correction "在你写的数下方从右向左标一、十、百。检查 6 究竟在数哪种单位。"]
  readings := #[groupingNote]
} #[
  pick "哪一个算式记录了六个百和八个一？" "6*10+8"
    #[option "6*10+8" "6×10 ＋ 8×1", option "6*100+8*10" "6×100 ＋ 8×10",
      option "6*100+0*10+8*1" "6×100 ＋ 0×10 ＋ 8×1"],
  pick "按你的展开式，写出这批货的标准数牌" "[6,8]"
    #[option "[6,8]" "68", option "[6,0,8]" "608", option "[6,8,0]" "680"],
  pick "擦掉中间的零，数字 6 原来和现在各表示多少？" "(6,6)"
    #[option "(6,6)" "6 和 6", option "(60,600)" "60 和 600", option "(600,60)" "600 和 60"]
]

def expansion : Level := withMoves {
  id := "pm-01-35", title := "第 1F 关 · 怎样把任意长的数读回去"
  upstreamTitle := some "1.3、1.6｜定理"
  intro := "从右往左给位置编号。个位叫第 0 位，它的数字记作 d₀。十位叫第 1 位，数字记作 d₁。照此类推，直到最高的第 k 位。每位的数字乘这一位的单位，再逐项相加，就是整串数字所表示的数 N。"
  conclusion := "N ＝ d₀×1 ＋ d₁×10 ＋ … ＋ dₖ×10ᵏ。Σ 把从第 0 位到第 k 位的各项相加。数位再多，读法也一样。"
  prelude := classroom
  challenge := challenge% :
    ∃ contribution : Nat, (contribution = 3*10^2) ∧
    ∃ ds : List Nat, (PMath.readsAs 10 ds (4*10^3 + contribution + 6*10^0)) ∧
    ∀ (digits : List Nat) (n : Nat), PMath.readsAs 10 digits n → n = (PMath.decimalTerms digits).sum := by
      pm_step contribution : Nat where contribution = 3*10^2 using 3*10^2
      pm_step ds : List Nat where PMath.readsAs 10 ds (4*10^3 + contribution + 6*10^0) using [4,3,0,6]
      intro digits n standard
      exact standard.2.2.2.2.symm.trans (PMath.decimalExpansion digits)
  hints := #[hint "第 0、1、2、3 位的单位依次是 1、10、100、1000。没有份数的一位仍要留下位置。",
    correction "先从最右边标出第 0 位。每往左走一位，单位就乘十。"]
  readings := #[{lang := "zh", title := "概念与例题 · 十进制展开公式", body :=
    "设第 i 位的数字是 dᵢ，它表示 dᵢ×10ⁱ。把 i 从 0 取到最高位 k，将各项相加便得到 N。每个 dᵢ 都是 0 至 9 中的整数。正整数的最高位非零，零单独写作 0。\n例：2509 ＝ 2×10³ ＋ 5×10² ＋ 0×10¹ ＋ 9×10⁰。编号为 2 的位置上，5 表示 500。"}]
} #[
  pick "一张新数牌上，编号为 2 的位置写着 3，它贡献哪一项？" "3*2"
    #[option "3*2" "3 × 2", option "3*10^2" "3 × 10²", option "3*10^3" "3 × 10³"],
  pick "千位是 4，百位是刚才的 3，个位是 6，十位没有整十。写回数牌。" "[4,3,6]"
    #[option "[4,3,6]" "436", option "[4,0,3,6]" "4036", option "[4,3,0,6]" "4306"],
  fact "取任意一张标准数牌和它表示的数",
  fact "每位的数字乘它所在位的单位，再把各项相加"
] (wrongMoves := #[{id := "other", label := "先把数字相加，全部按一个一来算", code := "have bad : 10 = 1+0 := by decide"}])

end PrimaryMath.Decimal
