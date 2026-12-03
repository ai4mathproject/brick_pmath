import Game.Support

/-! 第30章　有理数的除法 · §30.1–30.2。用乘法检验商，把符号移出分数线。 -/

namespace PrimaryMath.C30
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-30-1"
    title := "第 174 关 · 用乘法反查负数的商"
    upstreamTitle := some "30.1"
    intro := "−24÷6＝几？"
    conclusion := "正数乘负数得到负数。"
    prelude := classroom
    challenge := challenge% :
      ∃ size : Nat, (6*size=24) ∧
      ∃ quot : Int, 6*quot= -24 ∧ quot= -(size:Int) := by
        pm_step size : Nat where 6*size=24 using 4
        pm_finish quot : Int where 6*quot= -24 ∧ quot= -(size:Int) using -4
    hints := #[hint "用 6 乘答案要回到 −24。", correction "用 6 乘答案要回到 −24。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "仍然用“商乘除数等于被除数”定义除法。先用符号判断商在哪一侧，再用绝对大小计算；最后乘回去。"}
    ]
  } #[
    pick "不看方向先求绝对大小" "6" #[option "4", option "6", option "18"],
    pick "挑符号并乘六验算" "4" #[option "4", option "-6", option "-4"]
  ]
  (previous := some "refine ⟨-4, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-30-2"
    title := "第 175 关 · 带符号的倒数"
    upstreamTitle := some "30.1"
    intro := "(−3/5)÷(−9/10) 等于几？"
    conclusion := "两个负号相消。"
    prelude := classroom
    challenge := challenge% :
      ∃ undo : Rat, ((-9/10)*undo=1) ∧
      ∃ quot : Rat, quot=(-3/5)*undo ∧ (-9/10)*quot= -3/5 := by
        pm_step undo : Rat where (-9/10)*undo=1 using -10/9
        pm_finish quot : Rat where quot=(-3/5)*undo ∧ (-9/10)*quot= -3/5 using 2/3
    hints := #[hint "除数非零，乘上它的倒数。", correction "除数非零，乘上它的倒数。"]
  } #[
    pick "找负十分之九的倒数" "10/9" #[option "10/9", option "-9/10", option "-10/9"],
    pick "乘倒数，再用除数验算" "-2/3" #[option "3/2", option "2/3", option "-2/3"]
  ]
  (previous := some "refine ⟨2/3, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-30-3"
    title := "第 176 关 · 把负号移出分数线"
    upstreamTitle := some "30.2"
    intro := "5/(−2)＋1/2 等于几？"
    conclusion := "−5/2＋1/2＝−4/2。"
    prelude := classroom
    challenge := challenge% :
      ∃ top : Int, ((top:Rat)/2=5/(-2)) ∧
      ∃ newTop : Int, (newTop=top+1) ∧
      ∃ value : Rat, value=(newTop:Rat)/2 := by
        pm_step top : Int where (top:Rat)/2=5/(-2) using -5
        pm_step newTop : Int where newTop=top+1 using -4
        pm_finish value : Rat where value=(newTop:Rat)/2 using -2
    hints := #[hint "先把第一个负号放到整条分数线前。", correction "先把第一个负号放到整条分数线前。"]
  } #[
    pick "用正分母重写第一个数" "5" #[option "-2", option "-5", option "5"],
    pick "同单位下合并分子" "-6" #[option "-4", option "-6", option "4"],
    pick "把和写成整数" "2" #[option "2", option "-3", option "-2"]
  ]
  (previous := some "refine ⟨-2, ?_⟩\ndecide +kernel")

private def concept30 : Reading where
  lang := "zh"
  title := "概念与例题 · 带符号的商"
  body := "除数先查非零，再用“商乘除数”核对符号和大小。\n\n**例**　−12÷(−3) 的商取正四，因为 4×(−3)＝−12。若取负四则乘回正十二。"

def level04 : Level := withMoves {
    id := "pm-30-4"
    title := "第 174A 关 · 零能放在哪一侧"
    upstreamTitle := some "30.1｜定义"
    intro := "找出 0÷(−4) 的商，再用两个不同的整数检验“0÷0 有唯一商”的说法。"
    conclusion := "被除数为零允许有唯一商，零除数会破坏唯一性。"
    prelude := classroom
    challenge := challenge%  :
      ∃ q : Int, (q*(-4)=0) ∧
      ∃ other : Int, other≠q ∧ other*0=q*0 := by
        pm_step q : Int where q*(-4)=0 using 0
        pm_finish other : Int where other≠q ∧ other*0=q*0 using 1
    hints := #[hint "检查乘回去能否确定一个数。", correction "检查乘回去能否确定一个数。"]
    readings := #[concept30]
  } #[
    pick "核验合法除法" "-4" #[option "-4", option "1", option "0"],
    pick "给另一个也能乘回零的数" "0" #[option "-1", option "1", option "0"]
  ]

def level05 : Level := withMoves {
    id := "pm-30-5"
    title := "第 175A 关 · 有向单价的等式"
    upstreamTitle := some "30.1–30.2｜应用"
    intro := "四次相同的扣分合计 −6 分。求每次的分数，再求撤销两次扣分的变化。"
    conclusion := "有理数除法保留精确的分数与符号。"
    prelude := classroom
    challenge := challenge%  :
      ∃ each : Rat, (4*each= -6) ∧
      ∃ restore : Rat, restore+2*each=0 := by
        pm_step each : Rat where 4*each= -6 using -3/2
        pm_finish restore : Rat where restore+2*each=0 using 3
    hints := #[hint "先用乘法求缺因数，再掉头。", correction "先用乘法求缺因数，再掉头。"]
    readings := #[concept30]
  } #[
    pick "求一次变化" "3/2" #[option "-2/3", option "-3/2", option "3/2"],
    pick "撤销两次" "-3" #[option "3", option "-3", option "6"]
  ]

def level06 : Level := withMoves {
    id := "pm-30-6"
    title := "第 176A 关 · 相同非零因数的商只能有一个"
    upstreamTitle := some "30.1｜性质"
    intro := "两张商卡 a、b 乘同一个非零的负数或正数 d 后相等。把乘法记录除回去，证明商卡等值。"
    conclusion := "相同的非零伸缩保持数的可区分性。"
    prelude := classroom
    context := #["a b d : Rat", "nz : d≠0", "eq : a*d=b*d"]
    challenge := challenge% (a b d : Rat) (nz : d≠0) (eq : a*d=b*d) :
      a=b := by
        have unscaled := congrArg (fun z : Rat => z/d) eq
        simpa only [Rat.mul_div_cancel nz] using unscaled
    hints := #[hint "对共同乘数是否为零先作检查。", correction "对共同乘数是否为零先作检查。"]
    readings := #[concept30]
  } #[
    fact "在乘法记录两边同时除以 d",
    fact "取消两端的非零因数"
  ] (wrongMoves := #[{id := "other", label := "把共同因数零也消掉", code := "have bad : (1:Rat)=2 := by decide +kernel"}])

def world : World where
  id := "pm-30"
  title := "第30章　有理数的除法"
  group := "有理数"
  description := "§30.1–30.2。用乘法检验商，把符号移出分数线。"
  prerequisites := #["pm-29"]
  levels := #[
    level01, level04, level02, level05, level03, level06
  ]

end PrimaryMath.C30
