import Game.Support

/-! 第28章　用运算律说清加减 · §28.1–28.4。以零和相反数为支点，重排并消去。 -/

namespace PrimaryMath.C28
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-28-1"
    title := "第 166 关 · 怎样抵消向左七步"
    upstreamTitle := some "28.1–28.2"
    intro := "−7＋□＝0。空格填什么？找到相反数后，从 4 出发走这两个位移，检查是否回到出发点。"
    conclusion := "任何数与相反数之和为零。"
    prelude := classroom
    challenge := challenge% :
      ∃ opposite : Int, ((-7)+opposite=0) ∧
      ∃ origin : Int, origin=(4-7)+opposite ∧ origin=4 := by
        pm_step opposite : Int where (-7)+opposite=0 using 7
        pm_finish origin : Int where origin=(4-7)+opposite ∧ origin=4 using 4
    hints := #[hint "找等长反向箭头。", correction "找等长反向箭头。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "任何数和它的相反数相加都为零。把相反数移到一起可以消去；给等式两边同加某个数，则会保持相等。"}
    ]
  } #[
    pick "找长度相同、方向相反的位移" "-7" #[option "-7", option "0", option "7"],
    pick "从四出发先退再返回，核对原位置" "0" #[option "-3", option "4", option "0"]
  ]
  (previous := some "refine ⟨7, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-28-2"
    title := "第 167 关 · 挑出可以先消掉的一对"
    upstreamTitle := some "28.3"
    intro := "−13＋8＋13－5 等于几？"
    conclusion := "加法交换律与结合律在有理数中继续适用。"
    prelude := classroom
    challenge := challenge% :
      ∃ pair : Int, ((pair=8 ∨ pair=13 ∨ pair= -5) ∧ -13+pair=0) ∧
      ∃ total : Int, total=(-13+pair)+(8-5) ∧ total= -13+8+13-5 := by
        pm_step pair : Int where (pair=8 ∨ pair=13 ∨ pair= -5) ∧ -13+pair=0 using 13
        pm_finish total : Int where total=(-13+pair)+(8-5) ∧ total= -13+8+13-5 using 3
    hints := #[hint "将两个相反数放在一起。", correction "将两个相反数放在一起。"]
  } #[
    pick "给负十三找相反数" "8" #[option "-5", option "13", option "8"],
    pick "交换分组后算剩余部分" "-3" #[option "3", option "-3", option "16"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-28-3"
    title := "第 168 关 · 在等式两边同时消掉九"
    upstreamTitle := some "28.4"
    intro := "有一个整数 x，已知 x＋9＝4。选择要加到等式两边的数，消去左边的 9，并求出 x。"
    conclusion := "两边同加 −9 保持等号，左边回到 x，右边得到 −5。"
    prelude := classroom
    context := #["x : Int", "h : x+9=4"]
    challenge := challenge% (x : Int) (h : x+9=4) :
      x= -5 := by
        have shifted := congrArg (fun n : Int => n+(-9)) h
        rw [Int.add_assoc] at shifted
        simpa using shifted
    hints := #[hint "右边也要做同样的操作。先给等式两边加上 −9，再整理相反数。", correction "右边也要做同样的操作。先给等式两边加上 −9，再整理相反数。"]
  } #[
    fact "在等式两边同加负九",
    fact "把九与负九合在一起",
    fact "消去相反数并读出未知数"
  ] (wrongMoves := #[{id := "other", label := "只把左边的九消掉，保留原来的右边", code := "exact h"}])
  (previous := some "refine ⟨-9, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-28-4"
    title := "第 169 关 · 用同一把尺移走同一段"
    upstreamTitle := some "28.1–28.4"
    intro := "两条有向线段相等，在两端结果上各加 k。在整数数轴上说明两个结果仍然相等。"
    conclusion := "在等式两边加同一个数是合法的解方程步骤。"
    prelude := classroom
    context := #["a b k : Int", "h : a=b"]
    challenge := challenge% (a b k : Int) (h : a=b) :
      a+k=b+k := by
        rw [h]
    hints := #[hint "等量替换可以在较大的表达式里做。", correction "两边必须移动相同的距离。"]
  } #[
    fact "在和式中用同长线段替换"
  ] (wrongMoves := #[{id := "other", label := "只让等式左边平移", code := "have moved : a+k=b := by omega"}])

private def concept28 : Reading where
  lang := "zh"
  title := "概念与例题 · 相反数与消去"
  body := "a 和 −a 合起来是零。等式两边同加一个量仍相等，也可以移去共同的加数。\n\n**例**　若 x−4＝−7，两边都加 4。左边只余 x，右边为 −3，代回去也合适。"

def level05 : Level := withMoves {
    id := "pm-28-5"
    title := "第 166A 关 · 从一串位移里配对"
    upstreamTitle := some "28.1–28.3｜性质"
    intro := "在 −2.5、1.25、2.5、−0.25 中先配出和为零的一对，再算总位移。"
    conclusion := "把已知相反数先分组可以缩短计算。"
    prelude := classroom
    challenge := challenge%  :
      ∃ mate : Rat, ((-2.5)+mate=0) ∧
      ∃ net : Rat, net= -2.5+1.25+mate-0.25 := by
        pm_step mate : Rat where (-2.5)+mate=0 using 2.5
        pm_finish net : Rat where net= -2.5+1.25+mate-0.25 using 1
    hints := #[hint "大小相同、方向相反的位移互相抵消。", correction "大小相同、方向相反的位移互相抵消。"]
    readings := #[concept28]
  } #[
    pick "给负二点五配对" "1.25" #[option "-0.25", option "2.5", option "1.25"],
    pick "计算剩下的箭头" "1.5" #[option "1", option "1.5", option "-1"]
  ]

def level06 : Level := withMoves {
    id := "pm-28-6"
    title := "第 168A 关 · 等式能减，两边次序也要保留"
    upstreamTitle := some "28.1–28.4｜性质"
    intro := "若 x 与 y 相等，证明从同一个总量 t 分别扣去它们所得相等，反过来也可以由两个余量还原 x＝y。"
    conclusion := "相等关系可在减号右侧传播。"
    prelude := classroom
    context := #["t x y : Int"]
    challenge := challenge% (t x y : Int) :
      t-x=t-y ↔ x=y := by
        constructor
        intro h; omega
        intro h; rw [h]
    hints := #[hint "两个余量都有同样的起点。", correction "两个余量都有同样的起点。"]
    readings := #[concept28]
  } #[
    fact "分开证明可以替换与可以还原",
    fact "从同一总量的相同余量还原扣除量",
    fact "用相等的扣除量替换"
  ] (wrongMoves := #[{id := "other", label := "把减号两边对调", code := "have bad : (7:Int)-2=2-7 := by decide"}])

def world : World where
  id := "pm-28"
  title := "第28章　用运算律说清加减"
  group := "有理数"
  description := "§28.1–28.4。以零和相反数为支点，重排并消去。"
  prerequisites := #["pm-27"]
  levels := #[
    level01, level05, level02, level03, level06, level04
  ]

end PrimaryMath.C28
