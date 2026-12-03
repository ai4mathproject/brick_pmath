import Game.Support

/-! 第33章　素数与筛法 · §33.1–33.3。列因子、筛倍数，区分有限检验与一般命题。 -/

namespace PrimaryMath.C33
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-33-1"
    title := "第 215 关 · 素数从哪里开始"
    upstreamTitle := some "33.1"
    intro := "1、9、11 中哪个恰有两个正因子？"
    conclusion := "1 只有一个正因子；素数大于 1。"
    prelude := classroom
    challenge := challenge% :
      ∃ factor : Nat, (1<factor ∧ factor<9 ∧ factor∣9) ∧
      ∃ chosen : Nat, (chosen=1 ∨ chosen=9 ∨ chosen=11) ∧ PMath.prime chosen := by
        pm_step factor : Nat where 1<factor ∧ factor<9 ∧ factor∣9 using 3
        pm_finish chosen : Nat where (chosen=1 ∨ chosen=9 ∨ chosen=11) ∧ PMath.prime chosen using 11
    hints := #[hint "列出每个数的正因子。", correction "列出每个数的正因子。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "大于一的自然数中，恰有两个正因子的叫素数；能分成两个更小正因数的叫合数。1 单独处理。筛法保留素数，同时标出它们的其他倍数。"}
    ]
  } #[
    pick "给九找一个非平凡正因子" "1" #[option "9", option "3", option "1"],
    pick "用正因子定义选出素数" "1" #[option "11", option "1", option "9"]
  ]
  (previous := some "refine ⟨11, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-33-2"
    title := "第 216 关 · 筛掉重复的倍数"
    upstreamTitle := some "33.2"
    intro := "在 2 至 30 表中，保留 2、3、5，划去它们的其他倍数。大于 25 的幸存数是几？为什么筛到五就够用在三十以内？检验两个因数同时大于五会发生什么。"
    conclusion := "30 以内的合数必有一个不大于其平方根的素因子。"
    prelude := classroom
    challenge := challenge% :
      ∃ survivors : List Nat, (survivors=(List.range' 26 5).filter (fun n => n%2 != 0 && n%3 != 0 && n%5 != 0)) ∧
      ∃ answer : Nat, (answer∈survivors ∧ PMath.prime answer) ∧
      (∀ a b : Nat, 5<a → 5<b → 30<a*b) := by
        pm_step survivors : List Nat where survivors=(List.range' 26 5).filter (fun n => n%2 != 0 && n%3 != 0 && n%5 != 0) using [29]
        pm_step answer : Nat where answer∈survivors ∧ PMath.prime answer using 29
        intro a b largeA largeB
        have lower : 6*6≤a*b := Nat.mul_le_mul (by omega) (by omega)
        omega
    hints := #[hint "26、28、30 是偶数，27 是 3 的倍数。", correction "27 没被二划掉，却会被三划掉。把每一轮筛出的合数都排除，最后再核验幸存数的素性。"]
  } #[
    pick "给二、三、五的倍数划线" "[27,29]" #[option "[29]" "只剩29", option "[27,29]" "剩27和29", option "[29,30]" "剩29和30"],
    pick "从幸存者中核验素数" "27" #[option "27", option "30", option "29"],
    fact "取两个都至少为六的因数",
    fact "两边至少六，先比较乘积与三十六",
    fact "排除三十以内还有这样的合数"
  ]
  (previous := some "refine ⟨29, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-33-3"
    title := "第 217 关 · 验证一个猜想实例"
    upstreamTitle := some "33.3"
    intro := "把 28 写成两个素数的和，其中一个是 11。另一个是几？"
    conclusion := "这是哥德巴赫猜想的一个实例，验证这个数只证明这个实例。"
    prelude := classroom
    challenge := challenge% :
      ∃ partner : Nat, (11+partner=28) ∧
      ∃ pair : List Nat, pair.Perm [11,partner] ∧ pair.sum=28 ∧ pair.all (fun p => decide (PMath.prime p)) := by
        pm_step partner : Nat where 11+partner=28 using 17
        pm_finish pair : List Nat where pair.Perm [11,partner] ∧ pair.sum=28 ∧ pair.all (fun p => decide (PMath.prime p)) using [11,17]
    hints := #[hint "先做减法，再验是否为素数。", correction "先做减法，再验是否为素数。"]
  } #[
    pick "求与十一配成二十八的数" "15" #[option "15", option "19", option "17"],
    pick "同时核验加数的素性和总和" "[13,15]" #[option "[17,11]" "17＋11", option "[11,19]" "11＋19", option "[11,17]" "11＋17", option "[13,15]" "13＋15"]
  ] (alternatives := #[#["17", "[17,11]"]])
  (previous := some "refine ⟨17, ?_⟩\ndecide +kernel")

private def concept33 : Reading where
  lang := "zh"
  title := "概念与例题 · 素数、合数与筛法"
  body := "大于一且恰有两个正因子的自然数是素数。大于一并能拆成两个都大于一因数的数是合数。\n\n**例**　13 只有 1 和 13 两个正因子。15＝3×5 是合数。1 只有一个正因子，单独处理。"

def level04 : Level := withMoves {
    id := "pm-33-4"
    title := "第 215A 关 · 因子总是成对出现吗"
    upstreamTitle := some "33.1｜定义"
    intro := "为 36 的因子 4 找一位搭档，再找搭档就是自己的那一对。"
    conclusion := "完全平方数会出现中间相同的因子对。"
    prelude := classroom
    challenge := challenge%  :
      ∃ mate : Nat, (4*mate=36) ∧
      ∃ middle : Nat, middle*middle=36 := by
        pm_step mate : Nat where 4*mate=36 using 9
        pm_finish middle : Nat where middle*middle=36 using 6
    hints := #[hint "在因子对中，两数相乘为原数。", correction "在因子对中，两数相乘为原数。"]
    readings := #[concept33]
  } #[
    pick "给四配对" "8" #[option "8", option "6", option "9"],
    pick "找重复的一对" "18" #[option "9", option "6", option "18"]
  ]

def level05 : Level := withMoves {
    id := "pm-33-5"
    title := "第 216A 关 · 筛表为何从平方开始划"
    upstreamTitle := some "33.2｜例题"
    intro := "筛 5 的倍数时，10、15、20 已经划过。找第一个没有被 2、3 划掉的 5 的合数倍，然后检查下一个奇数倍 35。"
    conclusion := "从素数的平方开始划可以少做重复工作。"
    prelude := classroom
    challenge := challenge%  :
      ∃ start : Nat, (start=5^2 ∧ start%2≠0 ∧ start%3≠0) ∧
      ∃ mate : Nat, 5*mate=35 := by
        pm_step start : Nat where start=5^2 ∧ start%2≠0 ∧ start%3≠0 using 25
        pm_finish mate : Nat where 5*mate=35 using 7
    hints := #[hint "若另一个因数比五小，它已有更小素因子。", correction "若另一个因数比五小，它已有更小素因子。"]
    readings := #[concept33]
  } #[
    pick "确定起划点" "5" #[option "20", option "25", option "5"],
    pick "指出三十五的搭档" "6" #[option "7", option "6", option "5"]
  ]

def level06 : Level := withMoves {
    id := "pm-33-6"
    title := "第 217A 关 · 素数的平方还是素数吗"
    upstreamTitle := some "33.3｜反例"
    intro := "选一个素数使其平方为 49，再给 49 找到正因子，驳斥“素数相乘还是素数”。"
    conclusion := "正因子在乘积中依然可见。"
    prelude := classroom
    challenge := challenge%  :
      ∃ p : Nat, (PMath.prime p ∧ p*p=49) ∧
      ∃ q : Nat, 1<q ∧ q<49 ∧ q∣49 := by
        pm_step p : Nat where PMath.prime p ∧ p*p=49 using 7
        pm_finish q : Nat where 1<q ∧ q<49 ∧ q∣49 using 7
    hints := #[hint "素数的判据是正因子的数目。", correction "素数的判据是正因子的数目。"]
    readings := #[concept33]
  } #[
    pick "找原素数" "49" #[option "7", option "49", option "1"],
    pick "写出非平凡因子" "1" #[option "1", option "49", option "7"]
  ]

def level07 : Level := withMoves {
    id := "pm-33-7"
    title := "第 216B 关 · 找到一个中间因子足以排除素数"
    upstreamTitle := some "33.1｜定理"
    intro := "若 n 有一个严格介于 1 和 n 之间的正因子 d，用素数定义推出 n 不可能为素数。"
    conclusion := "合数的一份短证据就是一个非平凡因子。"
    prelude := classroom
    context := #["d n : Nat", "proper : 1<d", "smaller : d<n", "divides : d∣n"]
    challenge := challenge% (d n : Nat) (proper : 1<d) (smaller : d<n) (divides : d∣n) :
      ¬PMath.prime n := by
        intro prime
        have one : d=1 := prime.2 ⟨d,smaller⟩ divides
        omega
    hints := #[hint "假设 n 是素数，检查这个 d 在其正因子表中的位置。", correction "假设 n 是素数，检查这个 d 在其正因子表中的位置。"]
    readings := #[concept33]
  } #[
    fact "暂时给 n 贴上素数牌",
    fact "用素数定义检查这个较小因子",
    fact "与中间因子大于一比较"
  ] (wrongMoves := #[{id := "other", label := "任何一个正因子都能推翻素性", code := "have bad : ¬PMath.prime 5 := by decide +kernel"}])

def world : World where
  id := "pm-33"
  title := "第33章　素数与筛法"
  group := "初等数论"
  description := "§33.1–33.3。列因子、筛倍数，区分有限检验与一般命题。"
  prerequisites := #["pm-32"]
  levels := #[
    level01, level04, level02, level05, level07, level03, level06
  ]

end PrimaryMath.C33
