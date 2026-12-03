import Game.Support

/-! 第38章　有限小数为什么有用 · 原书第38章。用有限精度给测量结果上下夹界。 -/

namespace PrimaryMath.C38
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-38-1"
    title := "第 237 关 · 用相邻百分位夹住七除以三"
    upstreamTitle := some "38"
    intro := "7÷3 米，精确值落在 2.33 和哪一个相邻的百分位小数之间？"
    conclusion := "有限位数也能给出可检查的误差范围。"
    prelude := classroom
    challenge := challenge% :
      ∃ lo : Nat, (3*lo≤7*100 ∧ 7*100<3*(lo+1)) ∧
      ∃ hi : Rat, hi=(lo+1:Nat)/(100:Rat) ∧ ((lo:Nat):Rat)/100≤7/3 ∧ 7/3<hi := by
        pm_step lo : Nat where 3*lo≤7*100 ∧ 7*100<3*(lo+1) using 233
        pm_finish hi : Rat where hi=(lo+1:Nat)/(100:Rat) ∧ ((lo:Nat):Rat)/100≤7/3 ∧ 7/3<hi using 2.34
    hints := #[hint "把两端各乘 3，与 7 比较。", correction "把两端各乘 3，与 7 比较。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "测量总要选精度。可以用两个相邻的有限小数夹住某个精确长度；它们相距 0.01，就把不确定的范围缩到百分之一。"}
    ]
  } #[
    pick "找七除以三向下截取的百分位整数" "234" #[option "233", option "234", option "23"],
    pick "给出紧邻的上界并检查两端" "2.33" #[option "2.33", option "2.4", option "2.34"]
  ]
  (previous := some "refine ⟨2.34, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-38-2"
    title := "第 238 关 · 按厘米读米尺"
    upstreamTitle := some "38"
    intro := "尺只能读到厘米。1.236 米四舍五入到厘米，写成多少米？"
    conclusion := "记录值的精度与测量任务相配。"
    prelude := classroom
    challenge := challenge% :
      ∃ millimetres : Nat, ((millimetres:Rat)/1000=1.236) ∧
      ∃ centimetres : Nat, (centimetres=(millimetres+5)/10) ∧
      ∃ metres : Rat, metres=(centimetres:Rat)/100 := by
        pm_step millimetres : Nat where (millimetres:Rat)/1000=1.236 using 1236
        pm_step centimetres : Nat where centimetres=(millimetres+5)/10 using (millimetres+5)/10
        pm_finish metres : Rat where metres=(centimetres:Rat)/100 using 1.24
    hints := #[hint "检查千分位。", correction "检查千分位。"]
  } #[
    pick "先换成毫米登记最后一位" "123" #[option "123", option "12360", option "1236"],
    pick "按五入原则选最近的整厘米" "millimetres/10" #[option "(millimetres+10)/10" "总是增加一厘米", option "(millimetres+5)/10" "先加半厘米再向下取整", option "millimetres/10" "永远舍去毫米"],
    pick "按题目要求写回米" "1.23" #[option "1.24", option "1.23", option "12.4"]
  ]
  (previous := some "refine ⟨1.24, ?_⟩\ndecide +kernel")

private def concept38 : Reading where
  lang := "zh"
  title := "概念与例题 · 近似与测量精度"
  body := "把一个数夹在两个已知刻度之间，可以用区间表达精度。按任务选截断、就近取值或向上取整。\n\n**例**　2/3 在 0.66 与 0.67 之间。若至少需 2/3 米只能购买整厘米，66 厘米不够，应取 67 厘米。"

def level03 : Level := withMoves {
    id := "pm-38-3"
    title := "第 237A 关 · 用相邻刻度包住长度"
    upstreamTitle := some "38｜定义"
    intro := "把 5/7 米夹在相邻两个十分位之间，再量这个范围有多宽。"
    conclusion := "区间宽度给出近似误差的一个上界。"
    prelude := classroom
    challenge := challenge%  :
      ∃ lo : Nat, (7*lo≤50 ∧ 50<7*(lo+1)) ∧
      ∃ width : Rat, width=((lo+1:Nat):Rat)/10-(lo:Rat)/10 := by
        pm_step lo : Nat where 7*lo≤50 ∧ 50<7*(lo+1) using 7
        pm_finish width : Rat where width=((lo+1:Nat):Rat)/10-(lo:Rat)/10 using 0.1
    hints := #[hint "分别乘 7，比较两端和 5。", correction "分别乘 7，比较两端和 5。"]
    readings := #[concept38]
  } #[
    pick "找下界对应的十分位整数" "6" #[option "7", option "6", option "8"],
    pick "量相邻刻度的间距" "0.01" #[option "0.01", option "1", option "0.1"]
  ]

def level04 : Level := withMoves {
    id := "pm-38-4"
    title := "第 238A 关 · 买多少米布才够用"
    upstreamTitle := some "38｜应用"
    intro := "裁剪至少需要 2.301 米。店铺按整厘米卖布，先取到不超过要求的厘米数，再决定最少应买多少厘米。"
    conclusion := "实际用途决定采用就近取值还是向上取整。"
    prelude := classroom
    challenge := challenge%  :
      ∃ below : Nat, (10*below≤2301 ∧ 2301<10*(below+1)) ∧
      ∃ buy : Nat, 10*buy≥2301 ∧ 10*(buy-1)<2301 := by
        pm_step below : Nat where 10*below≤2301 ∧ 2301<10*(below+1) using 230
        pm_finish buy : Nat where 10*buy≥2301 ∧ 10*(buy-1)<2301 using 231
    hints := #[hint "四舍五入后可能不够长，此题要求覆盖原长度。", correction "四舍五入后可能不够长，此题要求覆盖原长度。"]
    readings := #[concept38]
  } #[
    pick "把毫米先向下取到厘米" "231" #[option "231", option "23", option "230"],
    pick "确保长度够用" "230" #[option "232", option "231", option "230"]
  ]

def level05 : Level := withMoves {
    id := "pm-38-5"
    title := "第 238B 关 · 夹界随刻度细分而继承"
    upstreamTitle := some "38｜性质"
    intro := "已知 l≤x≤u。把两端分别向外放宽到 L≤l 和 u≤U，证明 x 仍在新区间里。"
    conclusion := "细区间里的数也在包住它的粗区间里。"
    prelude := classroom
    context := #["l x u L U : Rat", "lower : l≤x", "upper : x≤u", "left : L≤l", "right : u≤U"]
    challenge := challenge% (l x u L U : Rat) (lower : l≤x) (upper : x≤u) (left : L≤l) (right : u≤U) :
      L≤x ∧ x≤U := by
        constructor
        exact Rat.le_trans left lower
        exact Rat.le_trans upper right
    hints := #[hint "沿数轴把左右两条链各自接起来。", correction "沿数轴把左右两条链各自接起来。"]
    readings := #[concept38]
  } #[
    fact "先接下界的次序",
    fact "从放宽后的下界走到 x",
    fact "从 x 走到放宽后的上界"
  ] (wrongMoves := #[{id := "other", label := "外扩区间就让数等于新端点", code := "exact lower"}])

def world : World where
  id := "pm-38"
  title := "第38章　有限小数为什么有用"
  group := "小数"
  description := "原书第38章。用有限精度给测量结果上下夹界。"
  prerequisites := #["pm-37"]
  levels := #[
    level01, level03, level02, level04, level05
  ]

end PrimaryMath.C38
