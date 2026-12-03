import Game.Support

/-! 第19章　繁分数 · §19.1–19.2。找主分数线，把上下同时放大。 -/

namespace PrimaryMath.C19
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-19-1"
    title := "第 132 关 · 主分数线上下同乘"
    upstreamTitle := some "19.1"
    intro := "(1/2)/(3/4) 等于几？把刚才的同时放大改成一个通用证明：上下都乘同一非零整数，主分数的值保持不变。"
    conclusion := "主分数线相当于除号。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (scale=Nat.lcm 2 4) ∧
      ∃ top : Nat, (((top:Rat))=scale*(1/2)) ∧
      ∃ bottom : Nat, ((bottom:Rat)=scale*(3/4)) ∧
      ∃ answer : Rat, (answer=(top:Rat)/bottom ∧ answer=(1/2)/(3/4)) ∧
      (∀ n d k : Int, d≠0 → k≠0 → Rat.divInt (n*k) (d*k)=Rat.divInt n d) := by
        pm_step scale : Nat where scale=Nat.lcm 2 4 using 4
        pm_step top : Nat where ((top:Rat))=scale*(1/2) using 2
        pm_step bottom : Nat where (bottom:Rat)=scale*(3/4) using 3
        pm_step answer : Rat where answer=(top:Rat)/bottom ∧ answer=(1/2)/(3/4) using (top:Rat)/bottom
        intro n d k _den scaleNonzero
        exact Rat.divInt_mul_right scaleNonzero
    hints := #[hint "分子分母同乘 4。", correction "分子分母同乘 4。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "繁分数允许主分数线的上下本身又是分数。先找到最长的那条主分数线；上下同乘一个能消去内层分母的正数，比依次数斜线更稳妥。"}
    ]
  } #[
    pick "找能去掉两个小分母的正整数" "2" #[option "4", option "2", option "6"],
    pick "去掉主分数线上方的小分母" "4" #[option "4", option "1", option "2"],
    pick "在下方乘同一个因子" "4" #[option "6", option "3", option "4"],
    pick "读化简后的比" "(bottom:Rat)/top" #[option "(top:Rat)/bottom" "读新分子除新分母", option "(bottom:Rat)/top" "把主分数线颠倒", option "(top:Rat)+bottom" "把上下相加"],
    fact "固定主分数和想使用的非零放大倍数",
    fact "在同一条主分数线上下消去共同因数"
  ]
  (previous := some "refine ⟨2/3, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-19-2"
    title := "第 133 关 · 上下同时清除内层分母"
    upstreamTitle := some "19.1"
    intro := "把 (1/3＋1/2)/(5/6) 的上下都乘 6，新的分母是几？"
    conclusion := "新分子 2＋3＝5，原式等于 1。"
    prelude := classroom
    challenge := challenge% :
      ∃ bottom : Nat, ((bottom:Rat)=6*(5/6)) ∧
      ∃ top : Nat, ((top:Rat)=6*(1/3+1/2)) ∧
      ∃ answer : Rat, answer=(top:Rat)/bottom := by
        pm_step bottom : Nat where (bottom:Rat)=6*(5/6) using 5
        pm_step top : Nat where (top:Rat)=6*(1/3+1/2) using 5
        pm_finish answer : Rat where answer=(top:Rat)/bottom using 1
    hints := #[hint "6 消去每个内层分母。", correction "6 消去每个内层分母。"]
  } #[
    pick "把主分母乘六" "6" #[option "6", option "30", option "5"],
    pick "把主分子的每一项都乘六" "2" #[option "3", option "5", option "2"],
    pick "读出化简后的数" "5" #[option "1", option "5", option "25"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-19-3"
    title := "第 134 关 · 用一千克作基数"
    upstreamTitle := some "19.2"
    intro := "0.6 元能买 0.8 千克菜，每千克几元？"
    conclusion := "把 0.6/0.8 化成 6/8。"
    prelude := classroom
    challenge := challenge% :
      ∃ cents : Nat, ((cents:Rat)/100=0.6) ∧
      ∃ unitPrice : Rat, unitPrice*0.8=(cents:Rat)/100 := by
        pm_step cents : Nat where (cents:Rat)/100=0.6 using 60
        pm_finish unitPrice : Rat where unitPrice*0.8=(cents:Rat)/100 using 0.75
    hints := #[hint "一元有一百分。把 0.6 元和 0.8 千克都按十分位来读，然后问一整千克应付多少。", correction "一元有一百分。把 0.6 元和 0.8 千克都按十分位来读，然后问一整千克应付多少。"]
  } #[
    pick "先把零点六元换成分" "6" #[option "600", option "60", option "6"],
    pick "算每千克价格，并乘回原重量" "0.48" #[option "0.75", option "0.48", option "1.25"]
  ]
  (previous := some "refine ⟨0.75, ?_⟩\ndecide +kernel")

private def concept19 : Reading where
  lang := "zh"
  title := "概念与例题 · 主分数线"
  body := "繁分数的分子或分母还含有分数。主分数线决定整个式子最后做哪一次除法。\n\n**例**　在 (1/2)/(2/3) 上下同乘 6，得到 3/4。因为两个量用了相同的新刻度，商保持不变。"

def level04 : Level := withMoves {
    id := "pm-19-4"
    title := "第 132A 关 · 添括号找到主分数线"
    upstreamTitle := some "19.1｜定义"
    intro := "比较 (3/4)/2 与 3/(4/2)。用乘回去的办法分别确定两个结果。"
    conclusion := "同样的数字与斜线可以因括号而表示不同的商。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Rat, (a*2=3/4) ∧
      ∃ b : Rat, b*(4/2)=3 ∧ b≠a := by
        pm_step a : Rat where a*2=3/4 using 3/8
        pm_finish b : Rat where b*(4/2)=3 ∧ b≠a using 3/2
    hints := #[hint "先圈出整个式子的除数。", correction "先圈出整个式子的除数。"]
    readings := #[concept19]
  } #[
    pick "先算左式" "3/2" #[option "3/2", option "6", option "3/8"],
    pick "再算右式" "3/8" #[option "6", option "3/2", option "3/8"]
  ]

def level05 : Level := withMoves {
    id := "pm-19-5"
    title := "第 133A 关 · 消分母要照顾每一项"
    upstreamTitle := some "19.1｜性质"
    intro := "求 (1/2＋1/3)/(1/4)。上下同乘 12 后得到怎样的一条整数分数线？"
    conclusion := "繁分数可化为分子分母都是整数的普通分数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ top : Nat, ((top:Rat)=12*(1/2+1/3)) ∧
      ∃ bottom : Nat, (bottom:Rat)=12*(1/4) := by
        pm_step top : Nat where (top:Rat)=12*(1/2+1/3) using 10
        pm_finish bottom : Nat where (bottom:Rat)=12*(1/4) using 3
    hints := #[hint "乘 12 时把它分给上方两项。", correction "乘 12 时把它分给上方两项。"]
    readings := #[concept19]
  } #[
    pick "重算新分子" "7" #[option "5", option "10", option "7"],
    pick "重算新分母" "4" #[option "3", option "4", option "12"]
  ]

def level06 : Level := withMoves {
    id := "pm-19-6"
    title := "第 134A 关 · 食谱中的单位价格"
    upstreamTitle := some "19.2｜应用"
    intro := "1 又 1/2 千克豆子花 4 又 1/2 元。半千克多少钱？一千克又是多少？"
    conclusion := "可以将一个繁分数的两个量同比缩放。"
    prelude := classroom
    challenge := challenge%  :
      ∃ small : Rat, (small*3=4.5) ∧
      ∃ unit : Rat, unit*1.5=4.5 ∧ unit=2*small := by
        pm_step small : Rat where small*3=4.5 using 1.5
        pm_finish unit : Rat where unit*1.5=4.5 ∧ unit=2*small using 3
    hints := #[hint "先找一个能同时量重量和价格的份数。", correction "先找一个能同时量重量和价格的份数。"]
    readings := #[concept19]
  } #[
    pick "先均分成三份半千克" "3" #[option "1.5", option "3", option "0.5"],
    pick "把份额换成每千克" "6.75" #[option "6.75", option "1.5", option "3"]
  ]

def level07 : Level := withMoves {
    id := "pm-19-7"
    title := "第 134B 关 · 两层分数线怎样读"
    upstreamTitle := some "19.1｜定理"
    intro := "若主分数线的下方是 c，整体是 (a/b)/c。证明将它依次乘回 c 再乘回 b，就会回到 a。"
    conclusion := "从最外层往里乘回，可以核对繁分数的括号位置。"
    prelude := classroom
    context := #["a b c : Rat", "hb : b≠0", "hc : c≠0"]
    challenge := challenge% (a b c : Rat) (hb : b≠0) (hc : c≠0) :
      ((a/b)/c*c)*b=a := by
        rw [Rat.div_mul_cancel hc]
        exact Rat.div_mul_cancel hb
    hints := #[hint "抵消的顺序与除法的顺序相反。", correction "抵消的顺序与除法的顺序相反。"]
    readings := #[concept19]
  } #[
    fact "先撤销最外层的除法",
    fact "再还原内层分子"
  ] (wrongMoves := #[{id := "other", label := "两次都只乘回 b", code := "have bad : ((8/2/4:Rat)*2)*2=8 := by decide +kernel"}])

def world : World where
  id := "pm-19"
  title := "第19章　繁分数"
  group := "分数"
  description := "§19.1–19.2。找主分数线，把上下同时放大。"
  prerequisites := #["pm-18"]
  levels := #[
    level01, level04, level02, level05, level03, level06, level07
  ]

end PrimaryMath.C19
