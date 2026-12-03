import Game.Support

/-! 第10章　估计 · §10.1–10.4。选择精度、测量单位，再衡量误差大小。 -/

namespace PrimaryMath.C10
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-10-1"
    title := "第 84 关 · 哪一个整十更近"
    upstreamTitle := some "10.1"
    intro := "把 346 四舍五入到十位。"
    conclusion := "离 350 只有 4。"
    prelude := classroom
    challenge := challenge% :
      ∃ lower : Nat, (lower%10=0 ∧ lower≤346 ∧ 346<lower+10) ∧
      ∃ rounded : Nat, (rounded=lower ∨ rounded=lower+10) ∧ rounded=((346+5)/10)*10 := by
        pm_step lower : Nat where lower%10=0 ∧ lower≤346 ∧ 346<lower+10 using 340
        pm_finish rounded : Nat where (rounded=lower ∨ rounded=lower+10) ∧ rounded=((346+5)/10)*10 using 350
    hints := #[hint "找最近的整十数。", correction "找最近的整十数。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "估计时先决定要精确到哪一位。靠近哪个整十，就取哪个；按四舍五入约定，正数在两个整十正中间时取上一个更大的整十。绝对误差是估计点到真值的距离。"}
    ]
  } #[
    pick "先夹在两个相邻整十之间" "330" #[option "340", option "330", option "350"],
    pick "按距离选择最近一端" "340" #[option "340", option "346", option "350"]
  ]
  (previous := some "refine ⟨350, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-10-2"
    title := "第 85 关 · 误差是两个刻度间的距离"
    upstreamTitle := some "10.2"
    intro := "真值 50，估计 48，绝对误差是多少？找到距离后，以真值为基数把误差写成百分比。"
    conclusion := "绝对误差和被测量的量使用同一单位。"
    prelude := classroom
    challenge := challenge% :
      ∃ direction : Nat, (48+direction=50) ∧
      ∃ percent : Rat, percent/100=(direction:Rat)/50 := by
        pm_step direction : Nat where 48+direction=50 using 2
        pm_finish percent : Rat where percent/100=(direction:Rat)/50 using 4
    hints := #[hint "量两点的距离。", correction "量两点的距离。"]
  } #[
    pick "从估计点补到真值" "48" #[option "48", option "98", option "2"],
    pick "把相同距离换成相对真值的百分数" "2" #[option "0.04", option "4", option "2"]
  ]
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-10-3"
    title := "第 86 关 · 同样差两厘米"
    upstreamTitle := some "10.2–10.3"
    intro := "同样差 2 厘米，测 10 厘米和测 100 厘米，哪次相对误差大？填真长度。"
    conclusion := "前者为五分之一，后者仅五十分之一。"
    prelude := classroom
    challenge := challenge% :
      ∃ short : Rat, (short=2/10) ∧
      ∃ long : Rat, (long=2/100) ∧
      ∃ base : Nat, (base=10 ∨ base=100) ∧ ((2:Rat)/base)=max short long := by
        pm_step short : Rat where short=2/10 using 1/5
        pm_step long : Rat where long=2/100 using 1/50
        pm_finish base : Nat where (base=10 ∨ base=100) ∧ ((2:Rat)/base)=max short long using 10
    hints := #[hint "把误差除以真长度。", correction "把误差除以真长度。"]
  } #[
    pick "按较短的真长度求相对误差" "1/50" #[option "2", option "1/5", option "1/50"],
    pick "按较长的真长度求相对误差" "1/5" #[option "1/50", option "1/5", option "2"],
    pick "选误差比例较大的那次真长度" "100" #[option "100" "用较长的真长度量这次误差", option "2" "把误差自身作分母", option "10" "用较短的真长度量这次误差"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-10-4"
    title := "第 87 关 · 一把公共的尺"
    upstreamTitle := some "10.4"
    intro := "两个小组用各自的步长量门宽。统一用米后，0.9 米是多少厘米？"
    conclusion := "共同的长度标准使两次测量可比较。"
    prelude := classroom
    challenge := challenge% :
      ∃ unit : Nat, (unit*10=100) ∧
      ∃ length : Nat, length=9*unit ∧ (length:Rat)/100=0.9 := by
        pm_step unit : Nat where unit*10=100 using 10
        pm_finish length : Nat where length=9*unit ∧ (length:Rat)/100=0.9 using 90
    hints := #[hint "一米分为一百厘米。", correction "一米分为一百厘米。"]
  } #[
    pick "求一分米有几厘米" "100" #[option "10", option "100", option "1"],
    pick "把九分米换回厘米" "9" #[option "9", option "900", option "90"]
  ]
  (previous := some "refine ⟨90, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-10-5"
    title := "第 88 关 · 用同一单位重复量"
    upstreamTitle := some "10.4"
    intro := "早期人们希望把从北极经巴黎到赤道的子午线弧长均分为一千万份，以一份作一米。按这一设想，十份合几米？最后请把同一段长度写成厘米。"
    conclusion := "这是“米”的历史构想。今天测量门宽仍要先统一单位。"
    prelude := classroom
    challenge := challenge% :
      ∃ metres : Nat, (metres=10*1) ∧
      ∃ centimetres : Nat, centimetres=100*metres := by
        pm_step metres : Nat where metres=10*1 using 10
        pm_finish centimetres : Nat where centimetres=100*metres using 1000
    hints := #[hint "同一长度基准可以由不同地方的人使用。", correction "同一长度基准可以由不同地方的人使用。"]
  } #[
    pick "数出十个标准单位的长" "1" #[option "1", option "100", option "10"],
    pick "给另一种刻度写同样的长" "100" #[option "10", option "1000", option "100"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

private def concept10 : Reading where
  lang := "zh"
  title := "概念与例题 · 精确到哪一位"
  body := "四舍五入要先指定刻度。绝对误差量两点间的距离，相对误差把这段距离同实际值比较。\n\n**例**　把 67 米记成 70 米，差 3 米。如果实际只有 6 米却多记 3 米，同样的 3 米已有原长的一半。"

def level06 : Level := withMoves {
    id := "pm-10-6"
    title := "第 84A 关 · 正好一半时怎样取近似"
    upstreamTitle := some "10.1｜定义"
    intro := "两队分别量得 244 厘米、245 厘米。都四舍五入到十厘米，各登记多少？"
    conclusion := "正数四舍五入的中点约定让记录一致。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Nat, (first=(244+5)/10*10) ∧
      ∃ second : Nat, second=(245+5)/10*10 := by
        pm_step first : Nat where first=(244+5)/10*10 using 240
        pm_finish second : Nat where second=(245+5)/10*10 using 250
    hints := #[hint "第二个读数恰在两端正中。", correction "第二个读数恰在两端正中。"]
    readings := #[concept10]
  } #[
    pick "给第一个读数取整" "250" #[option "240", option "250", option "244"],
    pick "处理中点" "240" #[option "240", option "245", option "250"]
  ]

def level07 : Level := withMoves {
    id := "pm-10-7"
    title := "第 86A 关 · 误差相同，谁量得更准"
    upstreamTitle := some "10.2–10.3｜应用"
    intro := "用同一把尺量 5 米和 50 米，两次误差都是 0.1 米。比较两次相对误差。"
    conclusion := "相对误差使用同一单位后才能约去单位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ short : Rat, (short*5=0.1) ∧
      ∃ long : Rat, long*50=0.1 ∧ long<short := by
        pm_step short : Rat where short*5=0.1 using 1/50
        pm_finish long : Rat where long*50=0.1 ∧ long<short using 1/500
    hints := #[hint "每次都除以那一次的真长度。", correction "每次都除以那一次的真长度。"]
    readings := #[concept10]
  } #[
    pick "对短绳求比" "1/5" #[option "1/5", option "1/500", option "1/50"],
    pick "对长绳求比" "1/50" #[option "5", option "1/500", option "1/50"]
  ]

def level08 : Level := withMoves {
    id := "pm-10-8"
    title := "第 87A 关 · 估到整十误差最多五"
    upstreamTitle := some "10.1–10.2｜定理"
    intro := "对任何自然数 n，把它四舍五入到十位。证明原数和近似值在数轴上相距至多五。"
    conclusion := "一半格距给出到最近刻度的误差界。"
    prelude := classroom
    context := #["n : Nat"]
    challenge := challenge% (n : Nat) :
      n≤((n+5)/10)*10+5 ∧ ((n+5)/10)*10≤n+5 := by
        have restore := Nat.mod_add_div (n+5) 10
        omega
    hints := #[hint "先把 n＋5 分解成十的整倍数和不足十的余数。", correction "先把 n＋5 分解成十的整倍数和不足十的余数。"]
    readings := #[concept10]
  } #[
    fact "从整除中取得商与余数的关系",
    fact "用余数范围同时夹住两端"
  ] (wrongMoves := #[{id := "other", label := "四舍五入总是往下取", code := "have bad : ((38+5)/10)*10≤38 := by decide"}])

def world : World where
  id := "pm-10"
  title := "第10章　估计"
  group := "自然数"
  description := "§10.1–10.4。选择精度、测量单位，再衡量误差大小。"
  prerequisites := #["pm-09"]
  levels := #[
    level01, level06, level02, level03, level07, level04, level08,
    level05
  ]

end PrimaryMath.C10
