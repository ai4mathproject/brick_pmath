import Game.Support

/-! 第31章　排序、幂和绝对值 · §31.1–31.3。比较有理数的次序和距离，从重复乘法推出同底数幂的指数律。 -/

namespace PrimaryMath.C31
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-31-1"
    title := "第 177 关 · 在负半轴上比较"
    upstreamTitle := some "31.1"
    intro := "−7 和 −2 中，哪个数更大？"
    conclusion := "负数离零越远，数值越小。"
    prelude := classroom
    challenge := challenge% :
      ∃ distance : Int, ((-7)+distance= -2 ∧ distance>0) ∧
      ∃ larger : Int, larger=max (-7) (-2) ∧ larger= -7+distance := by
        pm_step distance : Int where (-7)+distance= -2 ∧ distance>0 using 5
        pm_finish larger : Int where larger=max (-7) (-2) ∧ larger= -7+distance using -2
    hints := #[hint "找在右边的点。", correction "找在右边的点。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "数轴右边的数较大。乘同一个负数相当于先缩放再翻转，顺序会倒过来。绝对值量一个点到零的距离。"}
    ]
  } #[
    pick "从负七向右走到负二" "-5" #[option "5", option "-5", option "9"],
    pick "选更靠右的数" "-7" #[option "-7", option "2", option "-2"]
  ]
  (previous := some "refine ⟨-2, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-31-2"
    title := "第 178 关 · 乘负数时谁到右边"
    upstreamTitle := some "31.1"
    intro := "2＜5。两数同乘 −3，所得两数中较大的是多少？把 −3 改成任意负倍率，给出大小次序翻转的条件。"
    conclusion := "乘负数会反转大小顺序。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Int, (a=2*(-3)) ∧
      ∃ b : Int, (b=5*(-3)) ∧
      ∃ larger : Int, (larger=max a b) ∧
      (∀ a b k : Int, a<b → k<0 → b*k<a*k) := by
        pm_step a : Int where a=2*(-3) using -6
        pm_step b : Int where b=5*(-3) using -15
        pm_step larger : Int where larger=max a b using -6
        intro a b k order negative
        exact Int.mul_lt_mul_of_neg_right order negative
    hints := #[hint "数轴先拉长，再绕零翻转。", correction "数轴先拉长，再绕零翻转。"]
  } #[
    pick "先标出二乘负三" "6" #[option "6", option "-1", option "-6"],
    pick "在同一数轴标出五乘负三" "15" #[option "-6", option "-15", option "15"],
    pick "翻转后重新比较" "-15" #[option "-6", option "-15", option "15"],
    fact "分别取原来的顺序与负倍率的条件",
    fact "用负倍率翻转数轴次序"
  ]
  (previous := some "refine ⟨-6, ?_⟩\ndecide +kernel")

private def expandedPowers : Level := withMoves {
    id := "pm-31-3"
    title := "第 179 关 · 三个负因数的积"
    upstreamTitle := some "31.2；拓展指数律"
    intro := "先分两步算 (−2)³，检查奇数个负因数的符号。再从一颗珠子开始，每轮把珠子数翻倍。再给两种做法写指数：先翻两轮再翻三轮；把「翻两轮」这一整段重复三遍。最后用字母解释两张指数牌。"
    readings := #[{lang := "zh", title := "底数是每轮的倍率，指数数轮数", body := "2³＝2×2×2。底数 2 表示每轮乘二，指数 3 表示做三轮。零轮时还在起点 1。\n\n```\n轮数     0   1   2   3\n珠子数   1   2   4   □\n```"}]
    conclusion := "两段连起来共有 m＋n 轮，所以同底数幂相乘，指数相加。每段有 m 轮、重复 n 段，共有 m×n 轮，所以幂的乘方把指数相乘。"
    prelude := classroom
    challenge := challenge% :
      ∃ pair : Int, (pair=(-2)*(-2)) ∧
      ∃ cube : Int, (cube=pair*(-2) ∧ cube=(-2)^3) ∧
      ∃ joined : Nat, (2^joined = 2^2 * 2^3) ∧
      ∃ repeated : Nat, (2^repeated = (2^2)^3) ∧
      ∀ (b : Rat) (m n : Nat), b^(m+n) = b^m * b^n ∧ b^(m*n) = (b^m)^n := by
        pm_step pair : Int where pair=(-2)*(-2) using 4
        pm_step cube : Int where cube=pair*(-2) ∧ cube=(-2)^3 using -8
        pm_step joined : Nat where 2^joined = 2^2 * 2^3 using 2+3
        pm_step repeated : Nat where 2^repeated = (2^2)^3 using 2*3
        intro b m n
        constructor
        induction n
        simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
        rename_i n shorter
        rw [Nat.add_succ, Rat.pow_succ, shorter, Rat.pow_succ b n, Rat.mul_assoc]
        exact PMath.repeatBlock b m n
    hints := #[hint "先数每种摆法中共有几个因数 2。证明连乘规律时，看看在第二段末尾再添一轮会怎样。",
      correction "2 的三次幂有三个因数 2。接上两段与重复整段是两种数轮数的方式。"]
  } #[
    pick "先合并两个负因数" "-4" #[option "-2", option "4", option "-4"],
    pick "再乘第三个负因数" "8" #[option "-8", option "8", option "-6"],
    pick "把前后两段的轮数合起来" "2*3" #[option "2*3" "两轮乘三轮", option "2+3" "两轮再加三轮"],
    pick "每段两轮，重复三段" "2+3" #[option "2*3" "三段各两轮", option "2+3" "只接两段"],
    fact "让底数和两段的轮数可以改变",
    fact "分别解释连乘与整段重复",
    fact "从第二段有零轮开始逐轮验证",
    fact "零轮留下倍率一",
    fact "保存少一轮时已经成立的等式",
    fact "在两种记法的末尾各添一个因数",
    fact "把 m 个因数看作一段，重复 n 段"
  ] (previous := some "pm_step pair : Int where pair=(-2)*(-2) using 4\npm_finish cube : Int where cube=pair*(-2) ∧ cube=(-2)^3 using -8")

def level03 : Level :=
  {expandedPowers with completedDraftUpdates :=
    ("refine ⟨-8, ?_⟩\ndecide +kernel", expandedPowers.challenge.proof) :: expandedPowers.completedDraftUpdates}

def level04 : Level := withMoves {
    id := "pm-31-4"
    title := "第 180 关 · 过零点量距离"
    upstreamTitle := some "31.3"
    intro := "数轴上 −5 与 2 相距几个单位？"
    conclusion := "距离与测量方向无关。"
    prelude := classroom
    challenge := challenge% :
      ∃ toZero : Nat, ((-5:Int)+toZero=0) ∧
      ∃ distance : Nat, distance=toZero+2 ∧ distance=Int.natAbs ((2:Int)-(-5)) := by
        pm_step toZero : Nat where (-5:Int)+toZero=0 using 5
        pm_finish distance : Nat where distance=toZero+2 ∧ distance=Int.natAbs ((2:Int)-(-5)) using 7
    hints := #[hint "求两数之差的绝对值。", correction "求两数之差的绝对值。"]
  } #[
    pick "量从负五走到零的步数" "3" #[option "5", option "3", option "0"],
    pick "接上零到二，核对距离" "3" #[option "3", option "2", option "7"]
  ]
  (previous := some "refine ⟨7, ?_⟩\ndecide +kernel")

private def concept31 : Reading where
  lang := "zh"
  title := "概念与例题 · 排序与距离"
  body := "数轴上越靠右的数越大，两点间距离取差的绝对值。负数的绝对值更大时，它本身反而更靠左。\n\n**例**　−10 比 −3 离零远，但 −10 在左，故 −10＜−3。两点相距 7。"

private def concept31P : Reading where
  lang := "zh"
  title := "概念与例题 · 幂、底数与指数"
  body := "bⁿ（n 为正整数）由 n 个相同因数 b 相乘得到。指数还可沿同底的幂表向左延伸。\n\n**例**　3²×3³ 是两串因数首尾相接，合成 3⁵。(3²)³ 则有三段各两个因数，是 3⁶。用不同底数时不能照搬。"

def level05 : Level := withMoves {
    id := "pm-31-5"
    title := "第 177A 关 · 绝对值相等的位置"
    upstreamTitle := some "31.1、31.3｜定义"
    intro := "距零 6 格的两个点，一个在左一个在右。找两点，再比较它们的顺序。"
    conclusion := "相同绝对值对应一对关于零对称的点，零是特殊位置。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Int, (a<0 ∧ a.natAbs=6) ∧
      ∃ b : Int, a<b ∧ b.natAbs=6 ∧ b≠a := by
        pm_step a : Int where a<0 ∧ a.natAbs=6 using -6
        pm_finish b : Int where a<b ∧ b.natAbs=6 ∧ b≠a using 6
    hints := #[hint "距离不带方向，点带方向。", correction "距离不带方向，点带方向。"]
    readings := #[concept31]
  } #[
    pick "标左点" "6" #[option "0", option "-6", option "6"],
    pick "标另一个点" "-6" #[option "6", option "-6", option "0"]
  ]

def level06 : Level := withMoves {
    id := "pm-31-6"
    title := "第 178A 关 · 底数、指数与幂值"
    upstreamTitle := some "31.2｜定义"
    intro := "在 3⁴ 中先写出相同因数的个数，再求四个因数的积。"
    conclusion := "幂值来自重复乘法。"
    prelude := classroom
    challenge := challenge%  :
      ∃ copies : Nat, (copies=[3,3,3,3].length) ∧
      ∃ value : Nat, value=3^copies ∧ value=3*3*3*3 := by
        pm_step copies : Nat where copies=[3,3,3,3].length using 4
        pm_finish value : Nat where value=3^copies ∧ value=3*3*3*3 using 81
    hints := #[hint "指数写在右上方，底数是反复出现的数。", correction "指数写在右上方，底数是反复出现的数。"]
    readings := #[concept31P]
  } #[
    pick "数因数" "3" #[option "4", option "3", option "12"],
    pick "还原幂值" "12" #[option "12", option "64", option "81"]
  ]

def level07 : Level := withMoves {
    id := "pm-31-7"
    title := "第 178B 关 · 平方括号到底圈住谁"
    upstreamTitle := some "31.2｜反例"
    intro := "分别把 (−4)² 和 −(4²) 展开。先决定负号是否在重复因数中。"
    conclusion := "偶数次幂能配掉因数里的负号，外面的负号留到最后。"
    prelude := classroom
    challenge := challenge%  :
      ∃ inside : Int, (inside=(-4)^2) ∧
      ∃ outside : Int, outside= -(4^2) ∧ outside≠inside := by
        pm_step inside : Int where inside=(-4)^2 using 16
        pm_finish outside : Int where outside= -(4^2) ∧ outside≠inside using -16
    hints := #[hint "先看括号，再做乘方。", correction "先看括号，再做乘方。"]
    readings := #[concept31P]
  } #[
    pick "负号在底数中" "-16" #[option "-16", option "-8", option "16"],
    pick "在幂值外取相反数" "16" #[option "8", option "-16", option "16"]
  ]

def level08 : Level := withMoves {
    id := "pm-31-8"
    title := "第 178C 关 · 零轮和一轮的起点"
    upstreamTitle := some "31.2；拓展指数｜例题"
    intro := "从 1 开始，每轮乘 5。倒推到第一轮和第零轮，再核对 5⁰。"
    conclusion := "零次幂与反复乘法的单位一相配。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Nat, (first*5=25) ∧
      ∃ start : Nat, start*5=first ∧ start=5^0 := by
        pm_step first : Nat where first*5=25 using 5
        pm_finish start : Nat where start*5=first ∧ start=5^0 using 1
    hints := #[hint "从下一轮倒退要除以五。", correction "从下一轮倒退要除以五。"]
    readings := #[concept31P]
  } #[
    pick "从第二轮退回一轮" "20" #[option "1", option "5", option "20"],
    pick "再退一轮" "0" #[option "1", option "0", option "5"]
  ]

def level09 : Level := withMoves {
    id := "pm-31-9"
    title := "第 179A 关 · 同底数相除撤销几轮"
    upstreamTitle := some "31.2；拓展指数｜性质"
    intro := "把 3⁵ 个小格按 3² 个一组重新打包，组数是 3 的几次幂？用乘回去校验。"
    conclusion := "同底非零的幂相除，指数相减。"
    prelude := classroom
    challenge := challenge%  :
      ∃ remaining : Nat, (remaining+2=5) ∧
      ∃ groups : Nat, groups=3^remaining ∧ groups*3^2=3^5 := by
        pm_step remaining : Nat where remaining+2=5 using 3
        pm_finish groups : Nat where groups=3^remaining ∧ groups*3^2=3^5 using 27
    hints := #[hint "相同的底数才可直接比较指数。", correction "相同的底数才可直接比较指数。"]
    readings := #[concept31P]
  } #[
    pick "保留未撤销轮数" "7" #[option "3", option "7", option "2"],
    pick "验证商的幂值" "9" #[option "9", option "81", option "27"]
  ]

def level10 : Level := withMoves {
    id := "pm-31-10"
    title := "第 179B 关 · 底数不同可以直接加指数吗"
    upstreamTitle := some "31.2；拓展指数｜反例"
    intro := "对 2³×3²，先直接计算，再检查把它误写为 6⁵ 会大出多少。"
    conclusion := "底数、指数都不同的两个幂一般不能这样合并。"
    prelude := classroom
    challenge := challenge%  :
      ∃ value : Nat, (value=2^3*3^2) ∧
      ∃ gap : Nat, value+gap=6^5 := by
        pm_step value : Nat where value=2^3*3^2 using 72
        pm_finish gap : Nat where value+gap=6^5 using 7704
    hints := #[hint "底数相同才能把因数连成同一串。", correction "底数相同才能把因数连成同一串。"]
    readings := #[concept31P]
  } #[
    pick "分别乘方再相乘" "30" #[option "30", option "36", option "72"],
    pick "核验错写后的差" "0" #[option "7776", option "7704", option "0"]
  ]

def level11 : Level := withMoves {
    id := "pm-31-11"
    title := "第 179C 关 · 每轮三倍的棋盘"
    upstreamTitle := some "31.2；拓展指数｜应用"
    intro := "第一格一枚棋子，后一格是前一格的三倍。第六格经过几轮，里面是多少枚？"
    conclusion := "数阶段时要区分起始编号与增长轮数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ rounds : Nat, (1+rounds=6) ∧
      ∃ tokens : Nat, tokens=3^rounds := by
        pm_step rounds : Nat where 1+rounds=6 using 5
        pm_finish tokens : Nat where tokens=3^rounds using 243
    hints := #[hint "格号从一开始，第一格还没有经过增长。", correction "格号从一开始，第一格还没有经过增长。"]
    readings := #[concept31P]
  } #[
    pick "从首格数轮数" "6" #[option "7", option "5", option "6"],
    pick "根据倍率求棋子数" "729" #[option "243", option "729", option "15"]
  ]

def level12 : Level := withMoves {
    id := "pm-31-12"
    title := "第 180A 关 · 数轴上的中点"
    upstreamTitle := some "31.3｜例题"
    intro := "两点 −8、2 的中点是什么？先算全程，再从左端前进一半。"
    conclusion := "坐标可以为负，而长度总是非负。"
    prelude := classroom
    challenge := challenge%  :
      ∃ length : Int, ((-8)+length=2) ∧
      ∃ middle : Int, 2*(middle+8)=length ∧ middle+8=2-middle := by
        pm_step length : Int where (-8)+length=2 using 10
        pm_finish middle : Int where 2*(middle+8)=length ∧ middle+8=2-middle using -3
    hints := #[hint "中点到两端的距离相同。", correction "中点到两端的距离相同。"]
    readings := #[concept31]
  } #[
    pick "量两端距离" "-10" #[option "10", option "-10", option "6"],
    pick "让两边等长" "3" #[option "3", option "-5", option "-3"]
  ]

def level13 : Level := withMoves {
    id := "pm-31-13"
    title := "第 178D 关 · 增长率相同，起点不同"
    upstreamTitle := some "31.2；指数拓展｜例题"
    intro := "甲从 2 张、乙从 5 张开始，每轮都翻倍。三轮后分别有多少，差还是原来的 3 吗？"
    conclusion := "同一倍率也会放大初始差。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, (a=2*2^3) ∧
      ∃ b : Nat, b=5*2^3 ∧ b-a=3*2^3 := by
        pm_step a : Nat where a=2*2^3 using 16
        pm_finish b : Nat where b=5*2^3 ∧ b-a=3*2^3 using 40
    hints := #[hint "先保持两边同一个轮数。", correction "先保持两边同一个轮数。"]
    readings := #[concept31P]
  } #[
    pick "求甲的数量" "8" #[option "8", option "6", option "16"],
    pick "求乙并核对差" "19" #[option "15", option "40", option "19"]
  ]

def level14 : Level := withMoves {
    id := "pm-31-14"
    title := "第 179D 关 · 指数是一还是底数是一"
    upstreamTitle := some "31.2；指数拓展｜性质"
    intro := "给 7¹ 与 1⁷ 分别求值，再判断互换底数与指数是否总可行。"
    conclusion := "指数和底数承担不同角色。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Nat, (first=7^1) ∧
      ∃ other : Nat, other=1^7 ∧ other≠first := by
        pm_step first : Nat where first=7^1 using 7
        pm_finish other : Nat where other=1^7 ∧ other≠first using 1
    hints := #[hint "底数一重复多少次仍然是一。", correction "底数一重复多少次仍然是一。"]
    readings := #[concept31P]
  } #[
    pick "七作底，一轮" "1" #[option "8", option "7", option "1"],
    pick "一作底，七轮" "7" #[option "1", option "7", option "0"]
  ]

def level15 : Level := withMoves {
    id := "pm-31-15"
    title := "第 178E 关 · 同一个正底数何时变大"
    upstreamTitle := some "31.2；指数拓展｜定理"
    intro := "底数 b 大于一，从第 n 轮再作一次乘法。证明新幂严格比旧幂大。"
    conclusion := "正向读这样一张幂表，每一格都向上增长。"
    prelude := classroom
    context := #["b : Rat", "n : Nat", "large : 1<b"]
    challenge := challenge% (b : Rat) (n : Nat) (large : 1<b) :
      b^n<b^(n+1) := by
        have pos : 0<b^n := Rat.pow_pos (by grind)
        have next := Rat.mul_lt_mul_of_pos_left large pos
        simpa only [Rat.mul_one, Rat.pow_succ] using next
    hints := #[hint "旧幂为正，两边乘它可以保留 1<b。", correction "旧幂为正，两边乘它可以保留 1<b。"]
    readings := #[concept31P]
  } #[
    fact "先确认旧幂可以作正倍率",
    fact "将一与底数同时乘已有幂",
    fact "将新的一项读作下一次幂"
  ] (wrongMoves := #[{id := "other", label := "所有正底数向右一格都变大", code := "have bad : (1/2:Rat)<(1/2)^2 := by decide +kernel"}])

def level16 : Level := withMoves {
    id := "pm-31-16"
    title := "第 179E 关 · 负指数的乘回检验"
    upstreamTitle := some "31.2、40.2；拓展｜定理"
    intro := "给定非零 b 和整数 n，证明 b 的 n 次幂与其负 n 次幂相乘得到 1。"
    conclusion := "指数取相反数会使幂值互为倒数。"
    prelude := classroom
    context := #["b : Rat", "n : Int", "nz : b≠0"]
    challenge := challenge% (b : Rat) (n : Int) (nz : b≠0) :
      b^n*b^(-n)=1 := by
        rw [← Rat.zpow_add nz]
        simp only [Int.add_right_neg,Rat.zpow_zero]
    hints := #[hint "把两个幂合成指数之和，再求零次幂。", correction "把两个幂合成指数之和，再求零次幂。"]
    readings := #[concept31P]
  } #[
    fact "把同底幂合为一张指数卡",
    fact "消去相反的指数并返回起点"
  ] (wrongMoves := #[{id := "other", label := "把负指数看成幂值的相反数", code := "have bad : (2:Rat)^(-2:Int)= -4 := by decide +kernel"}])

def level17 : Level := withMoves {
    id := "pm-31-17"
    title := "第 179F 关 · 乘积的每个因数都要乘方"
    upstreamTitle := some "31.2；拓展指数｜定理"
    intro := "把矩形的两边同时反复放大。证明对任意自然数 n，(ab)ⁿ＝aⁿbⁿ。"
    conclusion := "这条性质跨过的是乘号，换成加号一般失效。"
    prelude := classroom
    context := #["a b : Rat", "n : Nat"]
    challenge := challenge% (a b : Rat) (n : Nat) :
      (a*b)^n=a^n*b^n := by
        induction n
        simp [Rat.pow_zero]
        rename_i k previous
        rw [Rat.pow_succ,previous,Rat.pow_succ a,Rat.pow_succ b]
        grind
    hints := #[hint "从下一轮比上一轮多乘一个 ab 开始。", correction "从下一轮比上一轮多乘一个 ab 开始。"]
    readings := #[concept31P]
  } #[
    fact "按重复轮数处理",
    fact "零轮两边都回到一",
    fact "记录少一轮的等式",
    fact "两边拆出新增的两个因数",
    fact "把同一底数的因数分别分组"
  ] (wrongMoves := #[{id := "other", label := "给和的两项分别乘方就够了", code := "have bad : ((2+3)^2:Rat)=2^2+3^2 := by decide +kernel"}])

def world : World where
  id := "pm-31"
  title := "第31章　排序、幂和绝对值"
  group := "有理数"
  description := "§31.1–31.3。比较有理数的次序和距离，从重复乘法推出同底数幂的指数律。"
  prerequisites := #["pm-30"]
  levels := #[
    level01, level05, level02, level06, level07, level08, level13,
    level15, level03, level09, level10, level11, level14, level16,
    level17, level04, level12
  ]

end PrimaryMath.C31
