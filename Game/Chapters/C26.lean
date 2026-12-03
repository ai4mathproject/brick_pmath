import Game.Support

/-! 第26章　哪些方程需要新数 · 原书第26章。从缺因数到缺加数，看数集为何扩大。 -/

namespace PrimaryMath.C26
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-26-1"
    title := "第 161 关 · 缺少的因数可以是分数"
    upstreamTitle := some "26"
    intro := "4×□＝3，填哪个分数？"
    conclusion := "添加分数能解决自然数中没有解的乘法问题。"
    prelude := classroom
    challenge := challenge% :
      ∃ perUnit : Rat, (4*perUnit=1) ∧
      ∃ factor : Rat, factor=3*perUnit ∧ 4*factor=3 := by
        pm_step perUnit : Rat where 4*perUnit=1 using 1/4
        pm_finish factor : Rat where factor=3*perUnit ∧ 4*factor=3 using 3*perUnit
    hints := #[hint "把 3 均分四份。", correction "把 3 均分四份。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "以前遇到缺加数、缺因数，有时找遍已学过的数也找不到。试着允许分数或负数，再代回原式检验。"}
    ]
  } #[
    pick "先找能与四相乘得一的数" "4" #[option "3/4", option "1/4", option "4"],
    pick "把三份这样的数代回方程" "3/perUnit" #[option "3*perUnit" "把四分之一取三份", option "3/perUnit" "除以四分之一", option "perUnit/3" "再均分给三人"]
  ]
  (previous := some "refine ⟨3/4, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-26-2"
    title := "第 162 关 · 缺少的加数在零左边"
    upstreamTitle := some "26"
    intro := "□＋7＝2。把数轴向左延长后，缺的数是多少？"
    conclusion := "添加负数能解决原先受限的减法问题。"
    prelude := classroom
    challenge := challenge% :
      ∃ back : Nat, (2+back=7) ∧
      ∃ missing : Int, missing= -(back:Int) ∧ missing+7=2 := by
        pm_step back : Nat where 2+back=7 using 5
        pm_finish missing : Int where missing= -(back:Int) ∧ missing+7=2 using -5
    hints := #[hint "从 2 往回走 7。", correction "从 2 往回走 7。"]
  } #[
    pick "先量二与七之间的距离" "9" #[option "5", option "9", option "2"],
    pick "给缺项加上正确方向" "5" #[option "5", option "-9", option "-5"]
  ]
  (previous := some "refine ⟨-5, ?_⟩\ndecide +kernel")

private def concept26 : Reading where
  lang := "zh"
  title := "概念与例题 · 逆运算为什么需要扩展数集"
  body := "先固定一个等式，再检验允许使用的数集中是否有解。允许分数或负数可以补上原来找不到的输入。\n\n**例**　在自然数中没有 x 使 5x＝2。把 2/5 代入却正好乘回 2。"

def level03 : Level := withMoves {
    id := "pm-26-3"
    title := "第 161A 关 · 一架天平的未知砝码"
    upstreamTitle := some "26｜例题"
    intro := "三个同样的盒子重 2 千克。取一盒后，从原来的那一侧拿走 1 千克，用有符号数记录留下的一盒与 1 千克之差。"
    conclusion := "分数和负数能先后出现在同一个问题里。"
    prelude := classroom
    challenge := challenge%  :
      ∃ mass : Rat, (3*mass=2) ∧
      ∃ difference : Rat, difference=mass-1 := by
        pm_step mass : Rat where 3*mass=2 using 2/3
        pm_finish difference : Rat where difference=mass-1 using -1/3
    hints := #[hint "先从缺因数求每盒重量。", correction "先从缺因数求每盒重量。"]
    readings := #[concept26]
  } #[
    pick "求一盒重量" "3/2" #[option "2/3", option "3/2", option "1/3"],
    pick "与一千克比较" "1/3" #[option "1/3", option "-2/3", option "-1/3"]
  ]

def level04 : Level := withMoves {
    id := "pm-26-4"
    title := "第 162A 关 · 自然数减法能覆盖所有缺项吗"
    upstreamTitle := some "26｜反例"
    intro := "找一个整数使它加 9 等于 3，再找一个自然数 n 使 n＋3＝9。比较两个方向。"
    conclusion := "调换等式两侧的已知量会改变未知数的符号。"
    prelude := classroom
    challenge := challenge%  :
      ∃ left : Int, (left+9=3) ∧
      ∃ right : Nat, right+3=9 ∧ (right:Int)= -left := by
        pm_step left : Int where left+9=3 using -6
        pm_finish right : Nat where right+3=9 ∧ (right:Int)= -left using 6
    hints := #[hint "第一题需要走到零左边。", correction "第一题需要走到零左边。"]
    readings := #[concept26]
  } #[
    pick "解第一张卡" "6" #[option "6", option "12", option "-6"],
    pick "解反向的自然数问题" "0" #[option "12", option "6", option "0"]
  ]

def level05 : Level := withMoves {
    id := "pm-26-5"
    title := "第 162B 关 · 加上固定整数的机器可以倒放"
    upstreamTitle := some "26、28｜定理"
    intro := "输入 x，机器总是加 k。如果两个输入得到相同输出，证明原输入相同；再检查如何恢复一次输入。"
    conclusion := "这台机器既不会混淆两个输入，又可以撤销。"
    prelude := classroom
    context := #["x y k : Int", "same : x+k=y+k"]
    challenge := challenge% (x y k : Int) (same : x+k=y+k) :
      x=y ∧ x+k-k=x := by
        constructor
        omega
        omega
    hints := #[hint "将等式两端同时减 k。", correction "将等式两端同时减 k。"]
    readings := #[concept26]
  } #[
    fact "先用同一输出确定输入",
    fact "消去共同平移量",
    fact "将正向操作与逆向操作相接"
  ] (wrongMoves := #[{id := "other", label := "只要操作相同就会得到相同输出", code := "have bad : (3:Int)+2=4+2 := by decide"}])

private def rangeCard : Reading where
  lang := "zh"
  title := "概念与例题 · 整数解与题目允许的范围"
  body := "要求未知数取整数的方程叫整数方程。“一次”讲算式的形式，“整数解”讲答案能取哪些数。同一个方程可以同时属于这两类。整数包括负整数、零和正整数。物品个数要取非负整数，长度可以取分数。\n\n**例**　在 x＋y＝3 中，(5,−2) 是一组整数解。若 x、y 是两种水果的个数，第二栏不能为负，于是只有 (0,3)、(1,2)、(2,1)、(3,0) 四组。"

def level06 : Level := withMoves {
    id := "pm-26-6"
    title := "第 161B 关 · 半米可以剪，半支笔能算一支吗"
    upstreamTitle := some "游戏拓展（小学方程）｜反例"
    intro := "两段同样长的绳合计 7 米，每段可以长几米？若改成两个盒子的笔数一样多，一共 7 支整笔，还能满足同一个算式 2x＝7 吗？"
    conclusion := "7/2 是这个一次方程的分数解，但没有整数解。"
    prelude := classroom
    challenge := challenge% :
      ∃ len : Rat, (2*len=7) ∧
      ¬∃ pens : Int, 2*pens=7 := by
        pm_step len : Rat where 2*len=7 using 7/2
        rintro ⟨pens,same⟩
        omega
    hints := #[hint "量长度时可以用分数。数整支笔时，两个相同整数相加一定是偶数。", correction "一个数代回去等式正确，还要看题目准不准用这种数。"]
    readings := #[rangeCard]
  } #[
    pick "找每段绳的精确长度" "3" #[option "7/2", option "3", option "4"],
    fact "假定两个盒子的整笔数相同",
    fact "用七的奇偶性排除所有整数"
  ]

def level07 : Level := withMoves {
    id := "pm-26-7"
    title := "第 162C 关 · 一张可以一直延长的和数表"
    upstreamTitle := some "游戏拓展（小学方程）｜性质"
    intro := "写两个和为 5 的整数。先选一个大于 5 的数，再补它的搭档。最后证明：只要第一栏任填一个整数 a，第二栏就能填 5−a，而且只能这样填。"
    conclusion := "在整数里第一栏可以一直增加，搭档随之减少，因此有无穷多组。若两栏都是非负件数，第一栏只有 0 至 5 六种选择。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Int, (first>5) ∧
      ∃ other : Int, (first+other=5 ∧ other<0) ∧
      ∀ a : Int, a+(5-a)=5 ∧ ∀ b : Int, a+b=5 → b=5-a := by
        pm_step first : Int where first>5 using 7
        pm_step other : Int where first+other=5 ∧ other<0 using 5-first
        intro a
        constructor
        omega
        intro b together; omega
    hints := #[hint "向右走一格，另一栏就向左走一格。例如 (3,2) 可以换成 (4,1)。这里两栏都允许负数。", correction "如果题目问的是实物件数，负值要删去。此处问任意整数，负数可以保留。"]
    readings := #[rangeCard]
  } #[
    pick "先选超过五的第一栏" "5" #[option "5", option "8", option "7"],
    pick "用负整数补为五" "first-5" #[option "0", option "5-first" "用 5 减去第一栏", option "first-5" "用第一栏减去 5"],
    fact "让第一栏取任意整数",
    fact "分别检验能补成、只能这样补",
    fact "原数和补数相加得到五",
    fact "从任意合格搭档的等式还原它"
  ] (alternatives := #[#["8", "5-first", "", "", "", ""]])

def level08 : Level := withMoves {
    id := "pm-26-8"
    title := "第 162D 关 · 借还账本与实际盒数"
    upstreamTitle := some "游戏拓展（小学方程）｜应用"
    intro := "一次记 4 元的小额收付或 6 元的大额收付，正数表示收进，负数表示退回。净收 2 元，大额正好收一次，小额要怎样记？如果只许收进整笔的钱，能凑出 2 元吗？"
    conclusion := "退回一次 4 元、收进一次 6 元，净收 2 元。这给出整数解 (−1,1)，但 4x＋6y＝2 没有非负整数解。"
    prelude := classroom
    challenge := challenge% :
      ∃ small : Int, (4*small+6*1=2) ∧
      ¬∃ x y : Nat, 4*x+6*y=2 := by
        pm_step small : Int where 4*small+6*1=2 using -1
        rintro ⟨x,y,total⟩
        have noBig : y=0 := by omega
        omega
    hints := #[hint "先在账本里允许退钱，再在第二题里把两个次数都限制为非负。", correction "检查同一对数字是否符合故事规则。账本可写负一次，实物盒数不能照搬。"]
    readings := #[rangeCard]
  } #[
    pick "填小额的有向次数" "1" #[option "0", option "-1", option "1"],
    fact "假定只有收进、没有退回也凑出了两元",
    fact "若有一笔六元就已超额",
    fact "剩下的四元整笔也无法凑成两元"
  ]

def world : World where
  id := "pm-26"
  title := "第26章　哪些方程需要新数"
  group := "有理数"
  description := "原书第26章。从缺因数到缺加数，看数集为何扩大。"
  prerequisites := #["pm-25"]
  levels := #[
    level01, level03, level06, level02, level04, level05,
    level07, level08
  ]

end PrimaryMath.C26
