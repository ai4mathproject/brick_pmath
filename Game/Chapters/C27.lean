import Game.Support

/-! 第27章　用箭头做加减 · §27.1–27.5。平移箭头，首尾相接，掉头做减法。 -/

namespace PrimaryMath.C27
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-27-1"
    title := "第 163 关 · 平移箭头后方向不变"
    upstreamTitle := some "27.1–27.2"
    intro := "有向箭头从 4 指向 1。平移到零出发，终点是多少？"
    conclusion := "同一位移可以从不同起点画出。"
    prelude := classroom
    challenge := challenge% :
      ∃ size : Nat, (1+size=4) ∧
      ∃ step : Int, 4+step=1 ∧ step= -(size:Int) := by
        pm_step size : Nat where 1+size=4 using 3
        pm_finish step : Int where 4+step=1 ∧ step= -(size:Int) using -3
    hints := #[hint "长度和方向都保持不变。", correction "长度和方向都保持不变。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "向右移动是正箭头，向左是负箭头。同样长、同样方向的箭头可以一起平移。把后一支的起点接到前一支的终点，就是有向位移相加。"},
      {lang := "zh", title := "在图上试一试", body := "```\n←──┬──┬──┬──┬──┬──→\n   0  1  2  3  4\n```"}
    ]
  } #[
    pick "先量始终点的间距" "1" #[option "1", option "5", option "3"],
    pick "按朝向标出位移" "3" #[option "-1", option "-3", option "3"]
  ]
  (previous := some "refine ⟨-3, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-27-2"
    title := "第 164 关 · 首尾相接的两支箭"
    upstreamTitle := some "27.3–27.4"
    intro := "从 −4 先向右 6 步，再向左 3 步，终点是几？"
    conclusion := "−4＋6＋(−3)＝−1。"
    prelude := classroom
    challenge := challenge% :
      ∃ middle : Int, (middle= -4+6) ∧
      ∃ last : Int, last=middle-3 := by
        pm_step middle : Int where middle= -4+6 using 2
        pm_finish last : Int where last=middle-3 using -1
    hints := #[hint "逐支接好箭头。", correction "逐支接好箭头。"]
  } #[
    pick "画第一支箭头的终点" "-10" #[option "-2", option "2", option "-10"],
    pick "从刚才的位置向左走" "5" #[option "-1", option "5", option "-5"]
  ]
  (previous := some "refine ⟨-1, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-27-3"
    title := "第 165 关 · 减去一个向左的位移"
    upstreamTitle := some "27.5"
    intro := "−2－(−5)，终点是几？换成任意两支箭头，证明撤去一个负位移等于加回它的反向位移。"
    conclusion := "−2＋5＝3。"
    prelude := classroom
    challenge := challenge% :
      ∃ undo : Int, ((-5)+undo=0) ∧
      ∃ point : Int, (point= -2+undo ∧ point= -2-(-5)) ∧
      (∀ a b : Int, a-(-b)=a+b) := by
        pm_step undo : Int where (-5)+undo=0 using 5
        pm_step point : Int where point= -2+undo ∧ point= -2-(-5) using -2+undo
        intro a b
        rw [Int.sub_eq_add_neg]
        rw [Int.neg_neg]
    hints := #[hint "减去向左五步的位移，等于接上反向箭头。", correction "减去向左五步的位移，等于接上反向箭头。"]
  } #[
    pick "把要减的箭头反向" "-5" #[option "5", option "-5", option "0"],
    pick "从原点位接上这支反向箭头" "-2-undo" #[option "-2-undo" "再次把方向翻转", option "undo" "忘记原位置", option "-2+undo" "把反向位移接到原位置"],
    fact "给两支箭头命名",
    fact "把减法改写为加相反数",
    fact "反向两次回到原方向"
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

private def concept27 : Reading where
  lang := "zh"
  title := "概念与例题 · 有向位移"
  body := "箭头从起点到终点的位移为终点减起点。把一支箭头不改变方向和长度地移到另一支末端，就表示相加。\n\n**例**　从 −2 到 3 位移为 5，再从 3 到 1 位移为 −2，两段合起来前进 3。"

def level04 : Level := withMoves {
    id := "pm-27-4"
    title := "第 163A 关 · 把箭头的起点换房间"
    upstreamTitle := some "27.1｜定义"
    intro := "从 −3 到 2 的箭头平移到从 7 出发。填位移，再填新终点。"
    conclusion := "位移通过终点减起点读出。"
    prelude := classroom
    challenge := challenge%  :
      ∃ step : Int, (-3+step=2) ∧
      ∃ target : Int, 7+step=target := by
        pm_step step : Int where -3+step=2 using 5
        pm_finish target : Int where 7+step=target using 12
    hints := #[hint "平移不改变方向和长度。", correction "平移不改变方向和长度。"]
    readings := #[concept27]
  } #[
    pick "量原箭头" "-5" #[option "-5", option "-1", option "5"],
    pick "接在新起点上" "2" #[option "5", option "12", option "2"]
  ]

def level05 : Level := withMoves {
    id := "pm-27-5"
    title := "第 165A 关 · 负的分数位移"
    upstreamTitle := some "27.3–27.5｜例题"
    intro := "鱼从水面下 1/2 米下潜 3/4 米，再上升 1/4 米。用水面为零写出两个新位置。"
    conclusion := "分数箭头同样按首尾相接相加。"
    prelude := classroom
    challenge := challenge%  :
      ∃ deep : Rat, (deep= -1/2-3/4) ∧
      ∃ last : Rat, last=deep+1/4 := by
        pm_step deep : Rat where deep= -1/2-3/4 using -5/4
        pm_finish last : Rat where last=deep+1/4 using -1
    hints := #[hint "向下记负，单位都用米。", correction "向下记负，单位都用米。"]
    readings := #[concept27]
  } #[
    pick "写下最低点" "1/4" #[option "-1/4", option "-5/4", option "1/4"],
    pick "接上向上的箭头" "-3/2" #[option "-1", option "-3/2", option "0"]
  ]

def level06 : Level := withMoves {
    id := "pm-27-6"
    title := "第 164A 关 · 箭头首尾相接只看两端"
    upstreamTitle := some "27.1–27.3｜定理"
    intro := "从 a 走到 b，再走到 c。用坐标写两支箭的位移，并证明总位移与直接从 a 到 c 相同。"
    conclusion := "相邻位移相加时，中间坐标抵消。"
    prelude := classroom
    context := #["a b c : Int"]
    challenge := challenge% (a b c : Int) :
      (b-a)+(c-b)=c-a := by
        simp only [Int.sub_eq_add_neg]
        omega
    hints := #[hint "中间点在一段里作终点，在下一段作起点。", correction "中间点在一段里作终点，在下一段作起点。"]
    readings := #[concept27]
  } #[
    fact "将去程和后程写成加上相反数",
    fact "把中间点的一正一负消去"
  ] (wrongMoves := #[{id := "other", label := "把中间点两次都加进去", code := "have bad : (4-1:Int)+(9-4)=9+4-1 := by decide"}])

def world : World where
  id := "pm-27"
  title := "第27章　用箭头做加减"
  group := "有理数"
  description := "§27.1–27.5。平移箭头，首尾相接，掉头做减法。"
  prerequisites := #["pm-26"]
  levels := #[
    level01, level04, level02, level06, level03, level05
  ]

end PrimaryMath.C27
