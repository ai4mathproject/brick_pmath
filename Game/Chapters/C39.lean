import Game.Support

/-! 第39章　有限小数复习 · 原书第39章。读位值、换单位，再把四则运算还原成整数或分数。 -/

namespace PrimaryMath.C39
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-39-1"
    title := "第 239 关 · 小数点右边第三栏"
    upstreamTitle := some "39"
    intro := "3.042 的千分位数字是几？"
    conclusion := "它表示两个千分之一。"
    prelude := classroom
    challenge := challenge% :
      ∃ thousandths : Nat, ((thousandths:Rat)/1000=3.042) ∧
      ∃ digit : Nat, digit=thousandths%10 := by
        pm_step thousandths : Nat where (thousandths:Rat)/1000=3.042 using 3042
        pm_finish digit : Nat where digit=thousandths%10 using 2
    hints := #[hint "从小数点向右数三位。", correction "从小数点向右数三位。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "从个位向右，每走一位单位就缩成前一位的十分之一。十个百分之一又换成一个十分之一。这正是整数部分的换位规则。"}
    ]
  } #[
    pick "换成整数个千分之一" "342" #[option "304", option "3042", option "342"],
    pick "取最后一个千分位数字" "4" #[option "2", option "4", option "0"]
  ]
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-39-2"
    title := "第 240 关 · 小数除法先换共同单位"
    upstreamTitle := some "39"
    intro := "0.24÷0.06＋0.5 等于几？"
    conclusion := "24÷6＋0.5＝4.5。"
    prelude := classroom
    challenge := challenge% :
      ∃ groups : Nat, (6*groups=24 ∧ (groups:Rat)*0.06=0.24) ∧
      ∃ result : Rat, result=groups+0.5 := by
        pm_step groups : Nat where 6*groups=24 ∧ (groups:Rat)*0.06=0.24 using 4
        pm_finish result : Rat where result=groups+0.5 using groups+0.5
    hints := #[hint "把除式两项同时乘 100。", correction "把除式两项同时乘 100。"]
  } #[
    pick "在百分位单位上求商" "0" #[option "4", option "0", option "40"],
    pick "在商上加回另一段" "(24:Rat)/(6+0.5)" #[option "(24:Rat)/(6+0.5)" "把小数加进除数", option "groups*0.5" "改作相乘", option "groups+0.5" "先除后加"]
  ]
  (previous := some "refine ⟨4.5, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-39-3"
    title := "第 241 关 · 把有限小数约到最简"
    upstreamTitle := some "39"
    intro := "0.125 化成最简分数是多少？"
    conclusion := "有限小数是分母可写为十的幂的一类分数。"
    prelude := classroom
    challenge := challenge% :
      ∃ top : Nat, ((top:Rat)/1000=0.125) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((top:Rat)/1000) := by
        pm_step top : Nat where (top:Rat)/1000=0.125 using 125
        pm_finish answer : Nat × Nat where PMath.lowest answer ((top:Rat)/1000) using (1,8)
    hints := #[hint "125/1000 的上下都除 125。", correction "125/1000 的上下都除 125。"]
  } #[
    pick "把小数放到千分位刻度上" "12" #[option "12", option "5", option "125"],
    pick "合并相同大小的小格并约分" "(125,1000)" #[option "(1,80)" "1/80", option "(1,8)" "1/8", option "(125,1000)" "125/1000"]
  ]
  (previous := some "refine ⟨1/8, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-39-4"
    title := "第 242 关 · 百分位也能满十进一"
    upstreamTitle := some "39"
    intro := "0.09＋0.01 的答案写成几个十分之一？"
    conclusion := "整数位与小数位共享十换一的规则。"
    prelude := classroom
    challenge := challenge% :
      ∃ hundredths : Nat, ((hundredths:Rat)/100=0.09+0.01) ∧
      ∃ tenths : Nat, 10*tenths=hundredths := by
        pm_step hundredths : Nat where (hundredths:Rat)/100=0.09+0.01 using 10
        pm_finish tenths : Nat where 10*tenths=hundredths using 1
    hints := #[hint "先合并 10 个百分之一，再换栏。", correction "先合并 10 个百分之一，再换栏。"]
  } #[
    pick "先合并百分位上的格数" "1" #[option "9", option "10", option "1"],
    pick "将满十的小格换到十分位" "10" #[option "1", option "10", option "0"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-39-5"
    title := "第 243 关 · 中间一个零会改变什么"
    upstreamTitle := some "39"
    intro := "0.5 和 0.05 中间差几个百分之一？"
    conclusion := "小数末尾的零可去掉，两数之间的占位零有作用。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, ((first:Rat)/100=0.5) ∧
      ∃ second : Nat, ((second:Rat)/100=0.05) ∧
      ∃ gap : Nat, second+gap=first := by
        pm_step first : Nat where (first:Rat)/100=0.5 using 50
        pm_step second : Nat where (second:Rat)/100=0.05 using 5
        pm_finish gap : Nat where second+gap=first using 45
    hints := #[hint "前者有 50 个百分之一。", correction "前者有 50 个百分之一。"]
  } #[
    pick "把较大的数改写成百分之几" "5" #[option "50", option "5", option "500"],
    pick "用同一单位读较小的数" "50" #[option "50", option "0", option "5"],
    pick "求两个点之间相隔的小格数" "0" #[option "55", option "45", option "0"]
  ]
  (previous := some "refine ⟨45, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-39-6"
    title := "第 244 关 · 小数点右边也能十换一"
    upstreamTitle := some "12.3、39"
    intro := "一格百分位记作 u，一格十分位是 10u。右栏多出来的十小格移进左栏以后，证明总量没有改变。"
    conclusion := "规则来自相邻单位的十倍关系。所以十换一跨过小数点也成立。"
    prelude := classroom
    context := #["a b u : Rat"]
    challenge := challenge% (a b u : Rat) :
      (a+1)*(10*u)+b*u=a*(10*u)+(10+b)*u := by
        rw [Rat.add_mul a 1, Rat.one_mul]
        rw [Rat.add_mul 10 b]
        exact Rat.add_assoc _ _ _
    hints := #[hint "先打开左边多出的一大格，再把右边的 (10＋b) 小格展开。最后只需重排加法括号。", correction "先打开左边多出的一大格，再把右边的 (10＋b) 小格展开。最后只需重排加法括号。"]
  } #[
    fact "打开新添的一大格",
    fact "把十小格和其余小格放到同一侧",
    fact "按同一组份量重新分组"
  ] (wrongMoves := #[{id := "other", label := "把十分之一和百分之一直接当成同一种单位", code := "exact Rat.add_comm _ _"}])
  (previous := some "rw [h]")

def level07 : Level := withMoves {
    id := "pm-39-7"
    title := "第 245 关 · 小数末尾添零为什么不改变值"
    upstreamTitle := some "13.2、39"
    intro := "若有 a 个十分之一，把每份都切成十个百分之一。证明这两种记录在有理数轴上是同一长度。"
    conclusion := "0.4 和 0.40 的分数写法不同，精确数值相同。中间插零通常会移动原来的位值。"
    prelude := classroom
    context := #["a : Rat"]
    challenge := challenge% (a : Rat) :
      a*(1/10)=(a*10)*(1/100) := by
        have unit : (1/10 : Rat)=10*(1/100) := by decide +kernel
        rw [unit]
        exact (Rat.mul_assoc _ _ _).symm
    hints := #[hint "给一个十分之一换单位，然后整理乘法的括号。", correction "给一个十分之一换单位，然后整理乘法的括号。"]
  } #[
    fact "先给一份十分之一换单位",
    fact "在整段长度里用这条换算式",
    fact "把十个小份归给每一份"
  ] (wrongMoves := #[{id := "other", label := "小数不变所以格数也不变", code := "exact Rat.mul_comm _ _"}])
  (previous := some "rw [Nat.mul_assoc]")

private def concept39 : Reading where
  lang := "zh"
  title := "概念与例题 · 有限小数的单位"
  body := "十分位、百分位、千分位把同一单位依次细分十倍。有限小数可精确写成整数除以十的幂。\n\n**例**　0.036 是 36 个千分之一，约分后恰为 9/250；把它写成 0.0360 数值相同。"

def level08 : Level := withMoves {
    id := "pm-39-8"
    title := "第 239A 关 · 数位的零要放到哪里"
    upstreamTitle := some "39｜定义"
    intro := "把 6＋2/100＋5/1000 写成小数，再求十分位上有几个十分之一。"
    conclusion := "中间空栏也要占位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ value : Rat, (value=6+2/100+5/1000) ∧
      ∃ tenth : Nat, tenth=(6025/100)%10 := by
        pm_step value : Rat where value=6+2/100+5/1000 using 6.025
        pm_finish tenth : Nat where tenth=(6025/100)%10 using 0
    hints := #[hint "先逐栏填个位、十分位、百分位、千分位。", correction "先逐栏填个位、十分位、百分位、千分位。"]
    readings := #[concept39]
  } #[
    pick "读出这个点" "6.25" #[option "6.205", option "6.025", option "6.25"],
    pick "检查十分位数字" "2" #[option "0", option "2", option "6"]
  ]

def level09 : Level := withMoves {
    id := "pm-39-9"
    title := "第 240A 关 · 移动小数点后商为何不变"
    upstreamTitle := some "39｜例题"
    intro := "算 1.44÷0.12。让除数变成整数 12，需要移几位？再求商。"
    conclusion := "被除数和除数同乘非零数，商保持。"
    prelude := classroom
    challenge := challenge%  :
      ∃ places : Nat, ((0.12:Rat)*10^places=12) ∧
      ∃ answer : Rat, answer*12=1.44*10^places ∧ answer*0.12=1.44 := by
        pm_step places : Nat where (0.12:Rat)*10^places=12 using 2
        pm_finish answer : Rat where answer*12=1.44*10^places ∧ answer*0.12=1.44 using 12
    hints := #[hint "两个量必须用相同的单位。", correction "两个量必须用相同的单位。"]
    readings := #[concept39]
  } #[
    pick "确定共同移动位数" "1" #[option "2", option "1", option "3"],
    pick "在新旧单位上验商" "1.2" #[option "1.2", option "120", option "12"]
  ]

def level10 : Level := withMoves {
    id := "pm-39-10"
    title := "第 241A 关 · 终止与分母中多出的因子"
    upstreamTitle := some "36.2、39｜性质"
    intro := "3/30 和 7/30 的分母同为三十。两数分别约分，比较最简分母。"
    conclusion := "判定有限小数必须先看最简分母。"
    prelude := classroom
    challenge := challenge%  :
      ∃ d : Nat, (d*3=30 ∧ PMath.lowest (1,d) (3/30)) ∧
      ∃ e : Nat, PMath.lowest (7,e) (7/30) ∧ e%3=0 := by
        pm_step d : Nat where d*3=30 ∧ PMath.lowest (1,d) (3/30) using 10
        pm_finish e : Nat where PMath.lowest (7,e) (7/30) ∧ e%3=0 using 30
    hints := #[hint "先检查分子能不能消去因子三。", correction "先检查分子能不能消去因子三。"]
    readings := #[concept39]
  } #[
    pick "化简第一个分母" "30" #[option "30", option "3", option "10"],
    pick "核对第二个分母" "10" #[option "21", option "30", option "10"]
  ]

def level11 : Level := withMoves {
    id := "pm-39-11"
    title := "第 243A 关 · 共同的小数尾能否消去"
    upstreamTitle := some "39、42.3｜性质"
    intro := "给两数分别加上相同的有限或循环尾部 t，两个和相等。证明原数相等，并指出尾部必须对齐。"
    conclusion := "错位相减能消掉的是同一个数。"
    prelude := classroom
    context := #["a b t : Rat", "h : a+t=b+t"]
    challenge := challenge% (a b t : Rat) (h : a+t=b+t) :
      a=b := by
        have remove := congrArg (fun n : Rat => n-t) h
        simpa only [Rat.add_sub_cancel] using remove
    hints := #[hint "从两端减去同一个 t。", correction "从两端减去同一个 t。"]
    readings := #[concept39]
  } #[
    fact "同时从两个和里去掉尾部",
    fact "用加减相消读回原数"
  ] (wrongMoves := #[{id := "other", label := "两条不同尾巴也能直接消去", code := "have bad : (1/3:Rat)=1/6 := by decide +kernel"}])

def world : World where
  id := "pm-39"
  title := "第39章　有限小数复习"
  group := "小数"
  description := "原书第39章。读位值、换单位，再把四则运算还原成整数或分数。"
  prerequisites := #["pm-38"]
  levels := #[
    level01, level08, level02, level09, level03, level10, level04,
    level05, level11, level06, level07
  ]

end PrimaryMath.C39
