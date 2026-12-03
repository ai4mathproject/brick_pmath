import Game.Support

/-! 第29章　为什么负负得正 · §29.1–29.4。保持分配律，用零积关系推出符号。 -/

namespace PrimaryMath.C29
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-29-1"
    title := "第 170 关 · 分配律遇到相反数"
    upstreamTitle := some "29.1"
    intro := "3×(2＋(−2)) 等于几？"
    conclusion := "按分配律，6 和 3×(−2) 互为相反数。"
    prelude := classroom
    challenge := challenge% :
      ∃ sum : Int, (sum=2+(-2)) ∧
      ∃ opposite : Int, 3*2+opposite=3*sum := by
        pm_step sum : Int where sum=2+(-2) using 0
        pm_finish opposite : Int where 3*2+opposite=3*sum using -6
    hints := #[hint "先看括号里的相反数。", correction "先看括号里的相反数。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "为了继续使用分配律，a×(b＋相反数 b) 的两个部分积必须合成零。沿这条线推下去，可以知道两个负数相乘应取什么符号。"}
    ]
  } #[
    pick "先把括号里两项配成零" "4" #[option "-4", option "0", option "4"],
    pick "反推出三乘负二的结果" "6" #[option "-6", option "6", option "0"]
  ]
  (previous := some "refine ⟨0, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-29-2"
    title := "第 171 关 · 负负为什么得正"
    upstreamTitle := some "29.2"
    intro := "先用 a＝3、b＝2 想一想。把 b 与 −b 合成零，再乘 −a。要继续满足分配律，第二个部分积 (−a)×(−b) 必须是多少？"
    conclusion := "第二块必须抵消第一块。负负得正因此和分配律、相反数的定义保持一致。"
    prelude := classroom
    context := #["a b : Int"]
    challenge := challenge% (a b : Int) :
      (-a)*(-b)=a*b := by
        have zero : (-a)*b+(-a)*(-b)=0 := by rw [← Int.mul_add, Int.add_right_neg, Int.mul_zero]
        rw [Int.neg_mul a b] at zero
        omega
    hints := #[hint "两块部分积合成零。第一块 (−a)×b 是 a×b 的相反数。", correction "两块部分积合成零。第一块 (−a)×b 是 a×b 的相反数。"]
  } #[
    fact "把两个部分积拼成乘零",
    fact "先给第一块乘积确定符号",
    fact "用相反数之和为零确定第二块"
  ] (wrongMoves := #[{id := "other", label := "把另一个负号也当成使结果变负", code := "exact Int.neg_mul a b"}])
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-29-3"
    title := "第 172 关 · 负分数相乘先判方向"
    upstreamTitle := some "29.3–29.4"
    intro := "(−2/3)×(−9/4) 等于几？"
    conclusion := "符号与大小可以分开处理。"
    prelude := classroom
    challenge := challenge% :
      ∃ magnitude : Rat, (magnitude=(2/3)*(9/4)) ∧
      ∃ product : Rat, product=(-2/3)*(-9/4) ∧ product=magnitude := by
        pm_step magnitude : Rat where magnitude=(2/3)*(9/4) using 3/2
        pm_finish product : Rat where product=(-2/3)*(-9/4) ∧ product=magnitude using magnitude
    hints := #[hint "先判符号，再约掉公因子。", correction "先判符号，再约掉公因子。"]
  } #[
    pick "先算两段长度的积" "2/3" #[option "2/3", option "11/7", option "3/2"],
    pick "按两个因数的符号确定最终值" "-magnitude" #[option "1/magnitude" "把乘积误取倒数", option "magnitude" "同号相乘取正的绝对大小", option "-magnitude" "仍取负号"]
  ]
  (previous := some "refine ⟨3/2, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-29-4"
    title := "第 173 关 · 让乘法表多长一行"
    upstreamTitle := some "29.2"
    intro := "从 2×(−3)、1×(−3)、0×(−3) 的数列继续一步，下一项比前一项增加几？"
    conclusion := "这给出 (−1)×(−3)＝3，与分配律推导相符。"
    prelude := classroom
    challenge := challenge% :
      ∃ atZero : Int, (atZero=0*(-3)) ∧
      ∃ gain : Int, atZero+gain=(-1)*(-3) ∧ gain=0-(-3) := by
        pm_step atZero : Int where atZero=0*(-3) using 0
        pm_finish gain : Int where atZero+gain=(-1)*(-3) ∧ gain=0-(-3) using 3
    hints := #[hint "每次少一份 −3。", correction "每次少一份 −3。"]
  } #[
    pick "写出零这一行" "-3" #[option "3", option "0", option "-3"],
    pick "少一份负三，确定变化量" "-3" #[option "3", option "-3", option "0"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

private def concept29 : Reading where
  lang := "zh"
  title := "概念与例题 · 带符号的乘积"
  body := "同号相乘为正，异号相乘为负，零乘任何数得零。这个选择让分配律在带符号数上仍然成立。\n\n**例**　因为 3＋(−3)＝0，(−2)×3 和 (−2)×(−3) 加起来也应为零。前者 −6，所以后者 6。"

def level05 : Level := withMoves {
    id := "pm-29-5"
    title := "第 170A 关 · 向负方向复制三次"
    upstreamTitle := some "29.1｜例题"
    intro := "一次后退 5 步，做三次。再计算撤销这三次后退的总变化。"
    conclusion := "先求一个乘积，再取相反数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ retreat : Int, (retreat=3*(-5)) ∧
      ∃ undo : Int, retreat+undo=0 := by
        pm_step retreat : Int where retreat=3*(-5) using -15
        pm_finish undo : Int where retreat+undo=0 using 15
    hints := #[hint "撤销一个位移要换向。", correction "撤销一个位移要换向。"]
    readings := #[concept29]
  } #[
    pick "求三次位移" "15" #[option "-8", option "-15", option "15"],
    pick "写反向位移" "-15" #[option "15", option "-15", option "0"]
  ]

def level06 : Level := withMoves {
    id := "pm-29-6"
    title := "第 172A 关 · 有几个负号才决定符号"
    upstreamTitle := some "29.3｜反例"
    intro := "比较 (−1)×(−2)×3 与 (−1)×(−2)×(−3)。求积并解释只改一个因数为何会翻转符号。"
    conclusion := "非零因子的符号取决于负因子个数的奇偶。"
    prelude := classroom
    challenge := challenge%  :
      ∃ even : Int, (even=(-1)*(-2)*3) ∧
      ∃ odd : Int, odd=(-1)*(-2)*(-3) ∧ odd= -even := by
        pm_step even : Int where even=(-1)*(-2)*3 using 6
        pm_finish odd : Int where odd=(-1)*(-2)*(-3) ∧ odd= -even using -6
    hints := #[hint "每两个负号配成一对。", correction "每两个负号配成一对。"]
    readings := #[concept29]
  } #[
    pick "合并偶数个负因子" "-6" #[option "6", option "-6", option "0"],
    pick "让一个因数翻向" "6" #[option "6", option "-1", option "-6"]
  ]

def level07 : Level := withMoves {
    id := "pm-29-7"
    title := "第 173A 关 · 两个负号怎样在乘法中抵消"
    upstreamTitle := some "29.2–29.3｜定理"
    intro := "先证明一个负号可移到整个乘积前，再使用双重相反数解释 −a 与 −b 的乘积。"
    conclusion := "双负得正同样适用于分数。"
    prelude := classroom
    context := #["a b : Rat"]
    challenge := challenge% (a b : Rat) :
      (-a)*(-b)=a*b := by
        rw [Rat.neg_mul]
        rw [Rat.mul_neg,Rat.neg_neg]
    hints := #[hint "把第二个因数的负号也移到积的外面。", correction "把第二个因数的负号也移到积的外面。"]
    readings := #[concept29]
  } #[
    fact "先把左因数的负号移出",
    fact "再把右因数的负号移出并消去两次反向"
  ] (wrongMoves := #[{id := "other", label := "两个负号留下负的积", code := "have bad : (-2:Rat)*(-3)= -6 := by decide +kernel"}])

def world : World where
  id := "pm-29"
  title := "第29章　为什么负负得正"
  group := "有理数"
  description := "§29.1–29.4。保持分配律，用零积关系推出符号。"
  prerequisites := #["pm-28"]
  levels := #[
    level01, level05, level02, level03, level06, level04, level07
  ]

end PrimaryMath.C29
