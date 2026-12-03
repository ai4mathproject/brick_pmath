import Game.Support

/-! 第25章　数轴另一半 · 原书第25章。把分数绕零点取对称，认识负数和相反数。 -/

namespace PrimaryMath.C25
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-25-1"
    title := "第 159 关 · 走到零的左边"
    upstreamTitle := some "25"
    intro := "从零向左走 3 个单位，到达哪个数？"
    conclusion := "负号记录零点的另一侧。"
    prelude := classroom
    challenge := challenge% :
      ∃ distance : Nat, (distance=3) ∧
      ∃ point : Int, point+(distance:Int)=0 := by
        pm_step distance : Nat where distance=3 using 3
        pm_finish point : Int where point+(distance:Int)=0 using -3
    hints := #[hint "向右记正，向左记负。", correction "向右记正，向左记负。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "能写成 p/q 的数叫有理数，p、q 是整数且 q 不等于零。整数也算，例如 −3＝−3/1；有限小数 −0.75＝−3/4。把正数在数轴上绕零对折，得到它的负数。正负记录位于零的哪一侧；零与它自己的相反数重合。"}
    ]
  } #[
    pick "先记录步数的大小" "0" #[option "3", option "0", option "6"],
    pick "用方向确定终点的符号" "3" #[option "3", option "0", option "-3"]
  ]
  (previous := some "refine ⟨-3, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-25-2"
    title := "第 160 关 · 折到零的另一边"
    upstreamTitle := some "25"
    intro := "3/4 关于零的对称点是什么数？在数轴上做两次同样的对折会怎样？用任意点来证明。"
    conclusion := "这两个有理数互为相反数。"
    prelude := classroom
    challenge := challenge% :
      ∃ opposite : Rat, (3/4+opposite=0) ∧
      ∃ length : Rat, (length=0-opposite ∧ length=3/4) ∧
      (∀ a : Rat, -(-a)=a) := by
        pm_step opposite : Rat where 3/4+opposite=0 using -3/4
        pm_step length : Rat where length=0-opposite ∧ length=3/4 using 3/4
        intro a
        exact Rat.neg_neg a
    hints := #[hint "保持距离，改变方向。", correction "保持距离，改变方向。"]
  } #[
    pick "写下关于零的对称点" "4/3" #[option "4/3", option "3/4", option "-3/4"],
    pick "核对离零距离保持不变" "-3/4" #[option "4/3", option "3/4", option "-3/4"],
    fact "让起点位于数轴上的任意位置",
    fact "两次关于零对称回到原点位"
  ]
  (previous := some "refine ⟨-3/4, ?_⟩\ndecide +kernel")

private def concept25 : Reading where
  lang := "zh"
  title := "概念与例题 · 有理数和数轴的两侧"
  body := "能写成整数之比 p/q（q≠0）的实数称为有理数。正负号标方向，绝对值标距零的距离。\n\n**例**　−1.5＝−3/2。把它关于零对折到 3/2，两点和为零，距离相同。"

def level03 : Level := withMoves {
    id := "pm-25-3"
    title := "第 159A 关 · 把温度和温差分开"
    upstreamTitle := some "25｜定义"
    intro := "早晨 −4 度，中午 3 度。先算升了几度，再从中午降同样多，核对回到哪里。"
    conclusion := "同一个负号可以描述点的位置，也可以描述移动方向。"
    prelude := classroom
    challenge := challenge%  :
      ∃ rise : Int, (-4+rise=3) ∧
      ∃ back : Int, back=3-rise := by
        pm_step rise : Int where -4+rise=3 using 7
        pm_finish back : Int where back=3-rise using -4
    hints := #[hint "温度是点，温差是有方向的移动。", correction "温度是点，温差是有方向的移动。"]
    readings := #[concept25]
  } #[
    pick "记录向上的变化" "-7" #[option "7", option "-7", option "1"],
    pick "反向回到早晨" "4" #[option "4", option "-1", option "-4" "负四"]
  ]

def level04 : Level := withMoves {
    id := "pm-25-4"
    title := "第 160A 关 · 相反数与倒数"
    upstreamTitle := some "25、30；比较｜性质"
    intro := "给 −2/3 选一张加起来为零的牌，再选一张乘起来为一的牌。"
    conclusion := "非零数的倒数保留符号，相反数改变方向。"
    prelude := classroom
    challenge := challenge%  :
      ∃ opposite : Rat, ((-2/3)+opposite=0) ∧
      ∃ inverse : Rat, (-2/3)*inverse=1 := by
        pm_step opposite : Rat where (-2/3)+opposite=0 using 2/3
        pm_finish inverse : Rat where (-2/3)*inverse=1 using -3/2
    hints := #[hint "先看本次用的运算符号。", correction "先看本次用的运算符号。"]
    readings := #[concept25]
  } #[
    pick "选相反数" "-3/2" #[option "-3/2", option "3/2", option "2/3"],
    pick "选倒数" "2/3" #[option "3/2", option "-3/2", option "2/3"]
  ]

def level05 : Level := withMoves {
    id := "pm-25-5"
    title := "第 160B 关 · 有理数的证据是分数"
    upstreamTitle := some "25、36.3；数系拓展｜定义"
    intro := "小禾说“有负号的小数都是无理数”。先把 −0.125 写成分母 1000 的数，再把它约成最简的整数比。"
    conclusion := "找到一个合法整数比，就已经证明它有理。"
    prelude := classroom
    challenge := challenge%  :
      ∃ num : Int, ((num:Rat)/1000= -0.125) ∧
      ∃ den : Nat, den>0 ∧ (-1:Rat)/den=(num:Rat)/1000 := by
        pm_step num : Int where (num:Rat)/1000= -0.125 using -125
        pm_finish den : Nat where den>0 ∧ (-1:Rat)/den=(num:Rat)/1000 using 8
    hints := #[hint "负号可以放在分子上。", correction "负号可以放在分子上。"]
    readings := #[concept25]
  } #[
    pick "读千分位并保留符号" "125" #[option "-12", option "-125", option "125"],
    pick "给分子负一配上分母" "80" #[option "8", option "80", option "125"]
  ]

def level06 : Level := withMoves {
    id := "pm-25-6"
    title := "第 160C 关 · 相反数的唯一性"
    upstreamTitle := some "25、28｜定理"
    intro := "若 a 加 b 等于零，而且 a 加 c 也等于零，证明 b 与 c 相等。"
    conclusion := "指定一个数后，抵消它的数只有一个。"
    prelude := classroom
    context := #["a b c : Rat", "hb : a+b=0", "hc : a+c=0"]
    challenge := challenge% (a b c : Rat) (hb : a+b=0) (hc : a+c=0) :
      b=c := by
        have same := hb.trans hc.symm
        exact Rat.add_left_cancel a same
    hints := #[hint "两条记录的右边是同一个零。", correction "两条记录的右边是同一个零。"]
    readings := #[concept25]
  } #[
    fact "把两次回到零点的记录连接起来",
    fact "撤去相同的初始位移"
  ] (wrongMoves := #[{id := "other", label := "只看符号相反就保证长度也相等", code := "have bad : (-2:Rat)+1=0 := by decide +kernel"}])

def world : World where
  id := "pm-25"
  title := "第25章　数轴另一半"
  group := "有理数"
  description := "原书第25章。把分数绕零点取对称，认识负数和相反数。"
  prerequisites := #["pm-24"]
  levels := #[
    level01, level03, level02, level04, level05, level06
  ]

end PrimaryMath.C25
