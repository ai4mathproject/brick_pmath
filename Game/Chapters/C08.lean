import Game.Support

/-! 第8章　单位与四则运算 · §8.1–8.5。沿数轴走、改变单位、把乘法读成伸缩。 -/

namespace PrimaryMath.C08
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-08-1"
    title := "第 77 关 · 数格还是数米"
    upstreamTitle := some "8.1–8.2"
    intro := "一格表示 3 米，向右 4 格又向左 1 格，距起点几米？"
    conclusion := "同一段可以说 3 格或 9 米。"
    prelude := classroom
    challenge := challenge% :
      ∃ steps : Nat, (steps+1=4) ∧
      ∃ metres : Nat, metres=steps*3 := by
        pm_step steps : Nat where steps+1=4 using 3
        pm_finish metres : Nat where metres=steps*3 using steps*3
    hints := #[hint "先算净移动的格数，再换单位。", correction "先算净移动的格数，再换单位。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "先选 1 个单位，在数轴上把它反复量出去。移动表示加减，相同长度接起来表示整数倍。回答时要辨清问的是长度、倍数还是段数。"}
    ]
  } #[
    pick "只数净前进格数" "4" #[option "5", option "3", option "4"],
    pick "把格换成米" "steps+3" #[option "steps*3" "净格数乘每格三米", option "steps+3" "格数加每格长度", option "steps" "直接把格数读成米"]
  ]
  (previous := some "refine ⟨9, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-08-2"
    title := "第 78 关 · 把一段线伸成三倍"
    upstreamTitle := some "8.3"
    intro := "长 4 厘米的线段放大为原来的 3 倍，有几厘米？"
    conclusion := "乘法可以表示伸缩。"
    prelude := classroom
    challenge := challenge% :
      ∃ two : Nat, (two=4+4) ∧
      ∃ length : Nat, length=two+4 ∧ length=3*4 := by
        pm_step two : Nat where two=4+4 using 8
        pm_finish length : Nat where length=two+4 ∧ length=3*4 using 12
    hints := #[hint "在数轴上接三段同样长的线段。", correction "在数轴上接三段同样长的线段。"]
  } #[
    pick "先接好两段同长线" "6" #[option "8", option "6", option "12"],
    pick "接第三段再量全长" "8" #[option "8", option "7", option "12"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-08-3"
    title := "第 79 关 · 用三米作量尺"
    upstreamTitle := some "8.4"
    intro := "15 米长的绳能量出几段 3 米？"
    conclusion := "这里的商数的是段数。"
    prelude := classroom
    challenge := challenge% :
      ∃ segments : Nat, (3*segments≤15 ∧ 15<3*(segments+1)) ∧
      ∃ remainder : Nat, 3*segments+remainder=15 := by
        pm_step segments : Nat where 3*segments≤15 ∧ 15<3*(segments+1) using 5
        pm_finish remainder : Nat where 3*segments+remainder=15 using 0
    hints := #[hint "找 3 乘哪个数到 15。", correction "找 3 乘哪个数到 15。"]
  } #[
    pick "让三米尺铺满整绳" "3" #[option "3", option "4", option "5"],
    pick "检查有没有量不到的尾段" "3" #[option "5", option "0", option "3"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-08-4"
    title := "第 80 关 · 绳子对折"
    upstreamTitle := some "8.5"
    intro := "只用“几组”较难描述缩小。把长 8 的绳缩成一半，长度是几？再为这次缩小挑一个倍率。"
    conclusion := "伸缩的理解为后面学习分数乘法作准备。"
    prelude := classroom
    challenge := challenge% :
      ∃ piece : Nat, (piece+piece=8) ∧
      ∃ scale : Rat, scale*8=piece ∧ 0<scale ∧ scale<1 := by
        pm_step piece : Nat where piece+piece=8 using 4
        pm_finish scale : Rat where scale*8=piece ∧ 0<scale ∧ scale<1 using 1/2
    hints := #[hint "两条缩短后的绳正好拼回原绳。 写成 1/2 就读作“一半”。", correction "两条缩短后的绳正好拼回原绳。"]
  } #[
    pick "让两段拼回原长" "2" #[option "16", option "4", option "2"],
    pick "为伸缩选择倍率" "2" #[option "1/2", option "2", option "1/4"]
  ]
  (previous := some "refine ⟨4, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-08-5"
    title := "第 81 关 · 面积单位与长度单位"
    upstreamTitle := some "8.5"
    intro := "长 2、宽 3 的矩形面积为 6 平方单位。若把乘法看成把 2 单位长的线段放大 3 倍，结果长几单位？"
    conclusion := "面积与线段伸缩都能表现乘法；书中借几何说明乘法观念的发展。"
    prelude := classroom
    challenge := challenge% :
      ∃ area : Nat, (area=2*3) ∧
      ∃ length : Nat, length=2+2+2 ∧ length=area := by
        pm_step area : Nat where area=2*3 using 6
        pm_finish length : Nat where length=2+2+2 ∧ length=area using 6
    hints := #[hint "留意一次结果是面积，一次结果是长度。", correction "留意一次结果是面积，一次结果是长度。"]
  } #[
    pick "在两行三列中数单位方格" "5" #[option "6", option "5", option "3"],
    pick "另用等长小段量放大后的线" "3" #[option "3", option "12", option "6"]
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

private def concept8 : Reading where
  lang := "zh"
  title := "概念与例题 · 确定长度的单位"
  body := "一段路长几格，要看每格代表多少。单位换小，丈量同一段路需要的格数变多。\n\n**例**　12 米可量成四格每格 3 米，也可量成六格每格 2 米。四和六都必须和自己的单位一起使用。"

def level06 : Level := withMoves {
    id := "pm-08-6"
    title := "第 77A 关 · 一格的单位可以重新选"
    upstreamTitle := some "8.1–8.2｜定义"
    intro := "同一条路，用每格 2 米的尺量出 9 格。改用每格 3 米的尺，先求真实长度，再数新格数。"
    conclusion := "格数与每格的单位成反向变化。"
    prelude := classroom
    challenge := challenge%  :
      ∃ metres : Nat, (metres=2*9) ∧
      ∃ cells : Nat, cells*3=metres := by
        pm_step metres : Nat where metres=2*9 using 18
        pm_finish cells : Nat where cells*3=metres using 6
    hints := #[hint "换掉量尺时实际距离固定。", correction "换掉量尺时实际距离固定。"]
    readings := #[concept8]
  } #[
    pick "还原米数" "11" #[option "18", option "11", option "9"],
    pick "换尺后再读" "27" #[option "27", option "9", option "6"]
  ]

def level07 : Level := withMoves {
    id := "pm-08-7"
    title := "第 79A 关 · 每份多少与能分几份"
    upstreamTitle := some "8.4｜性质"
    intro := "把 24 米按 6 米一段剪，再把 24 米平均给 6 人。两个商数值相同，各自带什么含义？用乘法验算。"
    conclusion := "乘回去时应把单位也接起来。"
    prelude := classroom
    challenge := challenge%  :
      ∃ segments : Nat, (segments*6=24) ∧
      ∃ each : Nat, 6*each=24 ∧ 3*each=12 := by
        pm_step segments : Nat where segments*6=24 using 4
        pm_finish each : Nat where 6*each=24 ∧ 3*each=12 using 4
    hints := #[hint "一题单位是段，另一题单位是米/人。", correction "一题单位是段，另一题单位是米/人。"]
    readings := #[concept8]
  } #[
    pick "数整段个数" "6" #[option "6", option "18", option "4"],
    pick "算一人及三人所得" "24" #[option "6", option "4", option "24"]
  ]

def level08 : Level := withMoves {
    id := "pm-08-8"
    title := "第 80A 关 · 将一段旅程换单位"
    upstreamTitle := some "8.2–8.3｜定理"
    intro := "两段各为 a、b 格，每格 u 米。证明先合格数再换成米与先换两次再相加等价。"
    conclusion := "相同的单位率可以从各段中提出。"
    prelude := classroom
    context := #["a b u : Nat"]
    challenge := challenge% (a b u : Nat) :
      (a+b)*u=a*u+b*u := by
        exact Nat.add_mul a b u
    hints := #[hint "把共同的每格米数作乘法因子。", correction "把共同的每格米数作乘法因子。"]
    readings := #[concept8]
  } #[
    fact "把连接的路分为前后两段"
  ] (wrongMoves := #[{id := "other", label := "只给第一段换成米", code := "have bad : (2+3)*4=2*4+3 := by decide"}])

def world : World where
  id := "pm-08"
  title := "第8章　单位与四则运算"
  group := "自然数"
  description := "§8.1–8.5。沿数轴走、改变单位、把乘法读成伸缩。"
  prerequisites := #["pm-07"]
  levels := #[
    level01, level06, level02, level03, level07, level04, level08,
    level05
  ]

end PrimaryMath.C08
