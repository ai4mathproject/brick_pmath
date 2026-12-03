import Game.Support

/-! 第9章　数是什么 · 原书第9章。分辨对象、记号与数轴上的点。 -/

namespace PrimaryMath.C09
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-09-1"
    title := "第 82 关 · 一一配对后数量相同"
    upstreamTitle := some "9"
    intro := "五颗石子换成五根木棒，物品换了，计数结果是多少？再把任意一列石子逐一换上新标签，证明个数不会变化。"
    conclusion := "“五”描述数量，可以由不同物品表示。"
    prelude := classroom
    challenge := challenge% :
      ∃ matched : Nat, (matched=[1,2,3,4,5].length) ∧
      ∃ leftover : Nat, (matched+leftover=5) ∧
      (∀ (items : List Nat) (label : Nat → Nat), (items.map label).length=items.length) := by
        pm_step matched : Nat where matched=[1,2,3,4,5].length using 5
        pm_step leftover : Nat where matched+leftover=5 using 0
        intro items label
        exact List.length_map label
    hints := #[hint "把两堆一一配对。", correction "把两堆一一配对。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "拿四颗不同颜色的珠子与四根木棒逐一配对。两边都数到“四”；换掉颜色或形状并没有改变这个数量。“4”和“2＋2”是表示这个数的不同写法。"}
    ]
  } #[
    pick "每根小棒配一颗石子" "4" #[option "4", option "6", option "5"],
    pick "查还有没有未配对的石子" "1" #[option "5", option "0", option "1"],
    fact "给原物品和换标签的方法命名",
    fact "每件物品产生一个新标签，配对数不变"
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-09-2"
    title := "第 83 关 · 不同名字落在同一点"
    upstreamTitle := some "9"
    intro := "数轴上同一点挂着 3＋4 和另一张单个数字牌，写的是什么？"
    conclusion := "两个记号可以指同一个数。"
    prelude := classroom
    challenge := challenge% :
      ∃ walk : Nat, (3+walk=7) ∧
      ∃ point : Nat, point=3+walk ∧ point=4+3 := by
        pm_step walk : Nat where 3+walk=7 using 4
        pm_finish point : Nat where point=3+walk ∧ point=4+3 using 7
    hints := #[hint "从 3 向右走 4。", correction "从 3 向右走 4。"]
  } #[
    pick "从三走到七需要几步" "3" #[option "7", option "4", option "3"],
    pick "把同一点挂上两种算式" "4" #[option "7", option "4", option "6"]
  ]
  (previous := some "refine ⟨7, ?_⟩\ndecide +kernel")

private def concept9 : Reading where
  lang := "zh"
  title := "概念与例题 · 数量与记号"
  body := "一一配对指每件物品都有唯一搭档，且两边都没有剩余。换次序或名字仍可保留配对。\n\n**例**　三张红卡分别配三张写着甲、乙、丙的卡。把名字卡倒排还能找回原搭档，所以仍是三张。"

def level03 : Level := withMoves {
    id := "pm-09-3"
    title := "第 82A 关 · 排列改变了一一配对吗"
    upstreamTitle := some "9｜例题"
    intro := "七张写着不同名字的卡倒过来排。先数倒排后的张数，再数与原排法配对后剩余的卡。"
    conclusion := "数量可以在物品次序改变时保持不变。"
    prelude := classroom
    challenge := challenge%  :
      ∃ size : Nat, (size=([1,2,3,4,5,6,7]:List Nat).reverse.length) ∧
      ∃ spare : Nat, size+spare=7 := by
        pm_step size : Nat where size=([1,2,3,4,5,6,7]:List Nat).reverse.length using 7
        pm_finish spare : Nat where size+spare=7 using 0
    hints := #[hint "只改变次序，每张仍有同名卡。", correction "只改变次序，每张仍有同名卡。"]
    readings := #[concept9]
  } #[
    pick "数倒排卡片" "6" #[option "7", option "6", option "14"],
    pick "核对剩余" "1" #[option "1", option "7", option "0"]
  ]

def level04 : Level := withMoves {
    id := "pm-09-4"
    title := "第 83A 关 · 加一件物品为何数目加一"
    upstreamTitle := some "9｜性质"
    intro := "已有任意一列卡片 xs，补入一张新卡。接着为每张卡重新编号，证明总数比原来多一。"
    conclusion := "计数和标签内容可以分别处理。"
    prelude := classroom
    context := #["xs : List Nat", "card : Nat", "name : Nat → Nat"]
    challenge := challenge% (xs : List Nat) (card : Nat) (name : Nat → Nat) :
      ((card::xs).map name).length=xs.length+1 := by
        rw [List.length_map]
        rfl
    hints := #[hint "先去掉重新编号的影响，再数新卡。", correction "先去掉重新编号的影响，再数新卡。"]
    readings := #[concept9]
  } #[
    fact "一一换名保持张数",
    fact "读出在列表前补一张的长度"
  ] (wrongMoves := #[{id := "other", label := "换名会使张数翻倍", code := "have bad : ([1,2]:List Nat).length=4 := by decide"}])

def world : World where
  id := "pm-09"
  title := "第9章　数是什么"
  group := "自然数"
  description := "原书第9章。分辨对象、记号与数轴上的点。"
  prerequisites := #["pm-08"]
  levels := #[
    level01, level03, level02, level04
  ]

end PrimaryMath.C09
