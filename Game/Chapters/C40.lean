import Game.Support

/-! 第40章　科学记数法 · §40.1–40.2。用十的幂记录数量级，再沿幂表反读指数，验证对数的乘积、商和幂法则。 -/

namespace PrimaryMath.C40
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-40-1"
    title := "第 246 关 · 逐位比较两个小数"
    upstreamTitle := some "40.1"
    intro := "0.099 与 0.101 中较大的是哪个？"
    conclusion := "小数位数相同，可以从高位逐位比较。"
    prelude := classroom
    challenge := challenge% :
      ∃ leftMark : Nat, ((leftMark:Rat)/1000=0.099) ∧
      ∃ rightMark : Nat, ((rightMark:Rat)/1000=0.101) ∧
      ∃ larger : Rat, larger=(max leftMark rightMark:Nat)/(1000:Rat) := by
        pm_step leftMark : Nat where (leftMark:Rat)/1000=0.099 using 99
        pm_step rightMark : Nat where (rightMark:Rat)/1000=0.101 using 101
        pm_finish larger : Rat where larger=(max leftMark rightMark:Nat)/(1000:Rat) using (max leftMark rightMark:Nat)/(1000:Rat)
    hints := #[hint "先比较十分位。", correction "先比较十分位。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "科学记数法把数写成一个至少为 1、小于 10 的数乘十的整数次幂。幂记录数位移过多少格，也帮助比较相差很大的数。"}
    ]
  } #[
    pick "把第一个数换成千分位整数" "990" #[option "99", option "990", option "9"],
    pick "在同一数轴上标第二个数" "11" #[option "11", option "1001", option "101"],
    pick "读靠右的点" "(min leftMark rightMark:Nat)/(1000:Rat)" #[option "(max leftMark rightMark:Nat)/(100:Rat)" "把单位错作百分之一", option "(max leftMark rightMark:Nat)/(1000:Rat)" "用较大的刻度还原小数", option "(min leftMark rightMark:Nat)/(1000:Rat)" "读出靠左的刻度"]
  ]
  (previous := some "refine ⟨0.101, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-40-2"
    title := "第 247 关 · 用十的幂记录大数"
    upstreamTitle := some "40.2"
    intro := "450000＝4.5×10 的几次方？"
    conclusion := "标准写法中首因数至少为 1、小于 10。"
    prelude := classroom
    challenge := challenge% :
      ∃ mantissa : Rat, (1≤mantissa ∧ mantissa<10 ∧ mantissa*10=45) ∧
      ∃ power : Nat, mantissa*(10:Rat)^power=450000 := by
        pm_step mantissa : Rat where 1≤mantissa ∧ mantissa<10 ∧ mantissa*10=45 using 4.5
        pm_finish power : Nat where mantissa*(10:Rat)^power=450000 using 5
    hints := #[hint "4.5 乘多少个 10 才得到原数？", correction "4.5 乘多少个 10 才得到原数？"]
  } #[
    pick "把有效数字放进一到十之间" "45" #[option "45", option "0.45", option "4.5"],
    pick "找移回原数需要的位数" "4" #[option "6", option "5", option "4"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-40-3"
    title := "第 248 关 · 用负指数记录小数"
    upstreamTitle := some "40.2"
    intro := "0.00072＝7.2×10 的几次方？"
    conclusion := "7.2 缩小一万倍。"
    prelude := classroom
    challenge := challenge% :
      ∃ places : Nat, (7.2=(0.00072:Rat)*10^places) ∧
      ∃ power : Int, power= -(places:Int) ∧ (7.2:Rat)*(10:Rat)^power=0.00072 := by
        pm_step places : Nat where 7.2=(0.00072:Rat)*10^places using 4
        pm_finish power : Int where power= -(places:Int) ∧ (7.2:Rat)*(10:Rat)^power=0.00072 using -4
    hints := #[hint "每除一次 10，指数减少 1。", correction "每除一次 10，指数减少 1。"]
  } #[
    pick "从小数向大数数位数" "3" #[option "5", option "4", option "3"],
    pick "按缩小的方向给指数加符号" "4" #[option "-4", option "4", option "-3"]
  ]
  (previous := some "refine ⟨-4, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-40-4"
    title := "第 248A 关 · 遮住指数，这一格叫对数"
    upstreamTitle := some "游戏拓展（衔接 §40.2 与负指数）"
    intro := "在幂表上从 1 出发，沿底数 2 每次乘二，向左则每次除二。给 1、8 和 1/8 读出指数。随后换底数，试读一个分数指数，并为 log₂3 找到相邻的两个整数。"
    readings := #[
      {lang := "zh", title := "同一张乘方卡可以倒着读", body := "b 的 e 次方等于 x，就把 e 叫作 x 以 b 为底的对数，写作 log_b(x)。例如 2³＝8：遮住 2，问的是 8 的立方根；遮住 3，问的是 log₂8。\n\n```\n指数    −3    −2    −1    0    1    2    3\n幂值    1/8   1/4   1/2   1    2    4    8\n```"},
      {lang := "zh", title := "哪些数能上表", body := "实数对数要求底数 b>0 且 b≠1，真数 x>0。底数为 1 时每一列的值都是 1，读不出唯一指数。底数大于 1 时表值向右增大；底数在 0 和 1 之间时向右减小。log_b(1)＝0，log_b(b)＝1。\n\n对数也可能落在两列中间。若猜指数是 m/d（d>0），可在正数范围用 xᵈ＝bᵐ 验证它。例如 log₄8 要找使 4 的这个次方等于 8 的指数。"}
    ]
    conclusion := "对数回答“底数要取几次方才得到真数”。log₂8＝3，log₂(1/8)＝−3，log₄8＝3/2。由 2¹＜3＜2² 可知 1＜log₂3＜2。合法底数的幂表严格单调，所以同一格的两张正确分数牌一定等值。"
    prelude := classroom
    challenge := challenge% :
      ∃ start : Int, (PMath.LogCard 2 1 start 1 ∧ ¬ PMath.LogCard 1 1 start 1) ∧
      ∃ climb : Int, (PMath.LogCard 2 8 climb 1 ∧ PMath.LogCard 2 (1/8) (-climb) 1) ∧
      ∃ base : Rat, (PMath.LogCard base 8 (-climb) 1 ∧ PMath.LogCard base base 1 1) ∧
      ∃ card : Rat × Rat, (card.1^2=64 ∧ PMath.LogCard 4 card.1 card.2.num card.2.den) ∧
      ∃ lower : Nat, (2^lower < 3 ∧ 3 < 2^(lower+1)) ∧
      ∀ (b x : Rat) (p n : Int) (d t : Nat), PMath.LogCard b x p d → PMath.LogCard b x n t →
        p*(t:Int) = n*(d:Int) := by
        pm_step start : Int where PMath.LogCard 2 1 start 1 ∧ ¬ PMath.LogCard 1 1 start 1 using 0
        pm_step climb : Int where PMath.LogCard 2 8 climb 1 ∧ PMath.LogCard 2 (1/8) (-climb) 1 using 3
        pm_step base : Rat where PMath.LogCard base 8 (-climb) 1 ∧ PMath.LogCard base base 1 1 using 1/2
        pm_step card : Rat × Rat where card.1^2=64 ∧ PMath.LogCard 4 card.1 card.2.num card.2.den using (8,3/2)
        pm_step lower : Nat where 2^lower < 3 ∧ 3 < 2^(lower+1) using 1
        intro b x p n d t first second
        have left := first.refineScale t second.denPos
        have right := second.refineScale d first.denPos
        apply PMath.exponentUnique first.basePos first.baseNotOne
        rw [← left.power, ← right.power, Nat.mul_comm d t]
    hints := #[hint "读对数要固定底数和真数。读 3/2 这张指数牌时，分别检查真数的平方和底数的立方。",
      correction "底数必须为正且不能等于 1。换用小于一的底数时，向左读负指数会使幂值变大。"]
  } #[
    pick "从一出发，读出起点的指数" "1" #[option "1", option "0", option "-1"],
    pick "为八和八分之一配上互为相反数的指数" "8" #[option "8", option "3", option "-3"],
    pick "挑一个底数，使负三次幂得到八" "1" #[option "1", option "0", option "-2", option "1/2"],
    pick "挑可以代回验算的真数和分数指数" "(-8,3/2)" #[option "(-8,3/2)" "log₄(−8)＝3/2", option "(8,2/3)" "log₄8＝2/3", option "(8,3/2)" "log₄8＝3/2", option "(0,0)" "log₄0＝0"],
    pick "找出夹住 log₂3 的相邻两列" "2" #[option "0" "0 与 1", option "2" "2 与 3", option "1" "1 与 2"],
    fact "比较同一底数、同一真数的两份分数读数",
    fact "将第一份读数细分到共同分母",
    fact "将第二份读数也写到同一尺度",
    fact "合法底数的幂不会在不同整数列重合",
    fact "两张卡乘方都验回同一值，所以交叉乘积相等"
  ]

def level05 : Level := withMoves {
    id := "pm-40-5"
    title := "第 248B 关 · 用指数卡算乘积、商和幂的对数"
    upstreamTitle := some "游戏拓展（对数运算律）"
    intro := "已知 8＝2³，4＝2²，先读出 8×4 和 8÷4 在幂表的哪一列。再试 4＋4，检查“对数相加”能用在哪里。最后把这个理由推广到分数指数。"
    readings := #[{lang := "zh", title := "把指数写到共同的刻度", body := "同底数的两个幂相乘，把指数相加；相除，把指数相减。一个幂再取 k 次方，把指数乘 k。例如 8²＝(2³)²＝2⁶，所以 log₂(8²)＝6。\n\n证明积木中，两张卡分别记 log_b(x)＝m/d 和 log_b(y)＝n/e。把它们通分到 de，分子变成 me 和 nd，就可以在同一尺度上加减。幂的那张卡也接受负整数 k。"}]
    conclusion := "对同一合法底数，乘积的对数等于对数之和，商的对数等于对数之差，整数次幂的对数等于指数乘原对数。4＋4＝8 给出反例：log₂(4＋4)＝3，而 log₂4＋log₂4＝4。"
    prelude := classroom
    challenge := challenge% :
      ∃ joined : Int, PMath.LogCard 2 (8*4) joined 1 ∧
      ∃ removed : Int, PMath.LogCard 2 (8/4) removed 1 ∧
      ∃ sumColumn : Int, (PMath.LogCard 2 (4+4) sumColumn 1 ∧ sumColumn ≠ 2+2) ∧
      ∀ (b x y : Rat) (m n k : Int) (d e : Nat), PMath.LogCard b x m d → PMath.LogCard b y n e →
        PMath.LogCard b (x*y) (m*e+n*d) (d*e) ∧
        PMath.LogCard b (x/y) (m*e-n*d) (d*e) ∧ PMath.LogCard b (x^k) (m*k) d := by
        pm_step joined : Int where PMath.LogCard 2 (8*4) joined 1 using 3+2
        pm_step removed : Int where PMath.LogCard 2 (8/4) removed 1 using 3-2
        pm_step sumColumn : Int where PMath.LogCard 2 (4+4) sumColumn 1 ∧ sumColumn ≠ 2+2 using 3
        intro b x y m n k d e first second
        have left := first.refineScale e second.denPos
        have right : PMath.LogCard b y (n*d) (d*e) := Nat.mul_comm e d ▸ second.refineScale d first.denPos
        have nz := Rat.ne_of_gt first.basePos
        constructor
        apply left.withValue (Rat.mul_pos first.valuePos second.valuePos)
        rw [PMath.productPower, left.power, right.power, Rat.zpow_add nz]
        constructor
        apply left.withValue (y:=x/y) (Rat.mul_pos first.valuePos (Rat.inv_pos.mpr second.valuePos))
        rw [PMath.quotientPower _ _ second.valuePos, left.power, right.power, Int.sub_eq_add_neg, Rat.zpow_add nz, Rat.zpow_neg, Rat.div_def]
        apply first.withValue (Rat.zpow_pos first.valuePos)
        rw [PMath.swapPowers first.valuePos, first.power, PMath.integerPowerOfPower nz]
    hints := #[hint "先把算出的每张指数牌代回底数验证。推一般规律时，两张卡必须有同一个底数。先通分，再处理乘积和商。",
      correction "对数之和对应真数相乘。若真数相加，先算出和，再去幂表里查它的位置。"]
  } #[
    pick "把乘积放到幂表上" "3*2" #[option "3*2" "指数相乘", option "3+2" "指数相加", option "32" "直接用幂值"],
    pick "撤销除数的轮数，给商配指数" "3+2" #[option "3-2" "从三轮退两轮", option "3+2" "再前进两轮", option "4" "用两幂值的差"],
    pick "给四加四重新读指数，核对错法" "4" #[option "4", option "3", option "8"],
    fact "给同一底数的两张对数卡命名",
    fact "第一张卡改用共同指数刻度",
    fact "第二张卡也改用共同指数刻度",
    fact "正底数允许使用负指数",
    fact "先证明乘积的读数",
    fact "正数的乘积可以作为真数",
    fact "乘回去验算，把同底数的指数相加",
    fact "再分别证明商和整数次幂的读数",
    fact "正数除以正数仍是合法真数",
    fact "用除数的倒数把第二个指数变为相反数",
    fact "正数的整数次幂仍然为正",
    fact "交换验算次序，将整段的指数乘 k"
  ]

private def concept40 : Reading where
  lang := "zh"
  title := "概念与例题 · 科学记数法"
  body := "正数的规范科学记数法为 a×10ᵏ，其中 1≤a<10、k 是整数。k 记录相对于有效数字需要几次十倍伸缩。\n\n**例**　0.0048＝4.8×10⁻³。将它扩大十倍得到 0.048＝4.8×10⁻²。"

private def concept40L : Reading where
  lang := "zh"
  title := "概念与例题 · 对数是幂表的反向读数"
  body := "对正底数 b≠1 和真数 x>0，log_b(x) 表示使 b 的那次方等于 x 的唯一指数。用 m/n 作读数时，可查 xⁿ＝bᵐ。\n\n**例**　log₉3＝1/2，因为 3²＝9。log₂(1/16)＝−4，因为 2⁻⁴＝1/16。真数可以很小，但必须为正。"

private def concept40P : Reading where
  lang := "zh"
  title := "概念与例题 · 有理指数"
  body := "对正底数 b，b 的 m/n 次方是正数 x，它满足 xⁿ＝bᵐ，且 n>0。负指数表示倒数。\n\n**例**　16 的 3/4 次方为 8，因为 16 的四次根为 2，2³＝8，也可用 8⁴＝16³ 检查。"

private def concept40R : Reading where
  lang := "zh"
  title := "概念与例题 · 对数运算律与同底条件"
  body := "在同一个合法底数下，真数相乘时对数读数相加，真数相除时读数相减。真数取整数次幂时，读数乘这个指数。\n\n**例**　4×8＝32，对应二的指数 2＋3＝5。若给的是 log₄8，则底数改变，要先把不同刻度换到同一幂表。"

def level06 : Level := withMoves {
    id := "pm-40-6"
    title := "第 246A 关 · 数量级由谁记录"
    upstreamTitle := some "40.2｜定义"
    intro := "把 720000 写成有效数字乘十的整数次幂。再用同样规则把 72000 写成科学记数法，比较指数差。"
    conclusion := "数扩大十倍时，规范表示的指数增加一。"
    prelude := classroom
    challenge := challenge%  :
      ∃ big : Nat, ((7.2:Rat)*10^big=720000) ∧
      ∃ small : Nat, (7.2:Rat)*10^small=72000 ∧ small+1=big := by
        pm_step big : Nat where (7.2:Rat)*10^big=720000 using 5
        pm_finish small : Nat where (7.2:Rat)*10^small=72000 ∧ small+1=big using 4
    hints := #[hint "首因数应至少一而小于十。", correction "首因数应至少一而小于十。"]
    readings := #[concept40]
  } #[
    pick "找第一个指数" "6" #[option "5", option "6", option "4"],
    pick "用相同有效数字检查第二个数" "5" #[option "5", option "3", option "4"]
  ]

def level07 : Level := withMoves {
    id := "pm-40-7"
    title := "第 246B 关 · 两种单位下的指数"
    upstreamTitle := some "40.2｜例题"
    intro := "显微镜记录 0.000003 米，改成微米后是多少？选指数，再用一百万倍换算。"
    conclusion := "单位变化会改变数值的指数，实物长度保持。"
    prelude := classroom
    challenge := challenge%  :
      ∃ power : Int, ((3:Rat)*(10:Rat)^power=0.000003) ∧
      ∃ micro : Rat, micro=0.000003*1000000 := by
        pm_step power : Int where (3:Rat)*(10:Rat)^power=0.000003 using -6
        pm_finish micro : Rat where micro=0.000003*1000000 using 3
    hints := #[hint "一微米等于百万分之一米。", correction "一微米等于百万分之一米。"]
    readings := #[concept40]
  } #[
    pick "给米数写十的幂" "-5" #[option "-5", option "6", option "-6"],
    pick "换成微米" "30" #[option "0.3", option "3", option "30"]
  ]

def level08 : Level := withMoves {
    id := "pm-40-8"
    title := "第 247A 关 · 零指数是从哪一格来的"
    upstreamTitle := some "40.2；指数拓展｜定义"
    intro := "从 3²＝9 向左退，每退一格除以三。给 3⁰ 和 3 的负一次幂分别挂牌。"
    conclusion := "对正底数，向左延长幂表自然产生倒数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ origin : Rat, (origin=(3:Rat)^(0:Int) ∧ 3*origin=3) ∧
      ∃ back : Rat, back=(3:Rat)^(-1:Int) ∧ 3*back=origin := by
        pm_step origin : Rat where origin=(3:Rat)^(0:Int) ∧ 3*origin=3 using 1
        pm_finish back : Rat where back=(3:Rat)^(-1:Int) ∧ 3*back=origin using 1/3
    hints := #[hint "第一步退到三，第二步才退到一。", correction "第一步退到三，第二步才退到一。"]
    readings := #[concept40P]
  } #[
    pick "标零指数格" "0" #[option "3", option "1", option "0"],
    pick "再左退一格" "-3" #[option "1/3", option "-3", option "0"]
  ]

def level09 : Level := withMoves {
    id := "pm-40-9"
    title := "第 247B 关 · 负指数与负数的区别"
    upstreamTitle := some "40.2；指数拓展｜性质"
    intro := "计算 2 的负四次方，并与 −(2⁴) 对照。"
    conclusion := "对正底数，即使指数为负，幂值仍为正。"
    prelude := classroom
    challenge := challenge%  :
      ∃ reciprocal : Rat, (reciprocal=(2:Rat)^(-4:Int) ∧ reciprocal*16=1) ∧
      ∃ opposite : Int, opposite= -(2^4) ∧ opposite<0 := by
        pm_step reciprocal : Rat where reciprocal=(2:Rat)^(-4:Int) ∧ reciprocal*16=1 using 1/16
        pm_finish opposite : Int where opposite= -(2^4) ∧ opposite<0 using -16
    hints := #[hint "负指数表示取幂的倒数。位于幂外的负号才改变方向。", correction "负指数表示取幂的倒数。位于幂外的负号才改变方向。"]
    readings := #[concept40P]
  } #[
    pick "向左退四格" "-16" #[option "1/16", option "-16", option "16"],
    pick "对照外加负号" "16" #[option "16", option "-8", option "-16"]
  ]

def level10 : Level := withMoves {
    id := "pm-40-10"
    title := "第 247C 关 · 分数指数先还原根"
    upstreamTitle := some "36.3、40.2；拓展｜例题"
    intro := "给 27 的三分之一次方选正数，再求 27 的三分之二次方。两张牌各用立方验回。"
    conclusion := "分子给出要取的幂，分母给出需要还原的根。"
    prelude := classroom
    challenge := challenge%  :
      ∃ root : Rat, (0<root ∧ root^3=27) ∧
      ∃ value : Rat, value=root^2 ∧ value^3=27^2 := by
        pm_step root : Rat where 0<root ∧ root^3=27 using 3
        pm_finish value : Rat where value=root^2 ∧ value^3=27^2 using 9
    hints := #[hint "同样的分母三要求用立方核对。", correction "同样的分母三要求用立方核对。"]
    readings := #[concept40P]
  } #[
    pick "求单位三分之一指数" "9" #[option "9", option "1/3", option "3"],
    pick "取两份这样的指数" "6" #[option "81", option "9", option "6"]
  ]

def level11 : Level := withMoves {
    id := "pm-40-11"
    title := "第 247D 关 · 三倍增长需要几轮"
    upstreamTitle := some "指数与对数拓展｜例题"
    intro := "从两张卡起，每轮数量变三倍。已知最后为 162 张，先除掉初始数量，再找增长轮数。"
    conclusion := "求阶段数是在反向读指数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ ratio : Nat, (2*ratio=162) ∧
      ∃ rounds : Nat, 3^rounds=ratio := by
        pm_step ratio : Nat where 2*ratio=162 using 81
        pm_finish rounds : Nat where 3^rounds=ratio using 4
    hints := #[hint "指数描述的是倍率，先从总数中分离起点。", correction "指数描述的是倍率，先从总数中分离起点。"]
    readings := #[concept40L]
  } #[
    pick "求相对起点的倍率" "160" #[option "162", option "81", option "160"],
    pick "反读三倍表" "3" #[option "4", option "3", option "5"]
  ]

def level12 : Level := withMoves {
    id := "pm-40-12"
    title := "第 247E 关 · 幂表里遮住哪一个格子"
    upstreamTitle := some "对数拓展｜定义"
    intro := "同一条等式 5³＝125，把真数、指数分别遮住。正向求幂填什么？固定底数与真数反向求什么？"
    conclusion := "对数是幂表的反向读数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ power : Nat, (power=5^3) ∧
      ∃ expo : Int, PMath.LogCard 5 power expo 1 := by
        pm_step power : Nat where power=5^3 using 125
        pm_finish expo : Int where PMath.LogCard 5 power expo 1 using 3
    hints := #[hint "指数数的是重复乘法的轮数，真数是得到的正量。", correction "指数数的是重复乘法的轮数，真数是得到的正量。"]
    readings := #[concept40L]
  } #[
    pick "求幂表中的结果" "15" #[option "125", option "15", option "8"],
    pick "找回以五为底的对数" "5" #[option "5", option "125", option "3"]
  ]

def level13 : Level := withMoves {
    id := "pm-40-13"
    title := "第 247F 关 · 底数为一为什么读不出指数"
    upstreamTitle := some "对数拓展｜反例"
    intro := "在底数一的幂表里，先试指数 2，再找另一个指数有相同幂值，检验这是否是一张合法对数卡。"
    conclusion := "反读要求指数唯一，所以对数底数不能是一。"
    prelude := classroom
    challenge := challenge%  :
      ∃ same : Nat, (same=1^2) ∧
      ∃ another : Int, another≠2 ∧ (1:Rat)^another=same ∧ ¬PMath.LogCard 1 same another 1 := by
        pm_step same : Nat where same=1^2 using 1
        pm_finish another : Int where another≠2 ∧ (1:Rat)^another=same ∧ ¬PMath.LogCard 1 same another 1 using 0
    hints := #[hint "底数恒为一时幂值一直不变。", correction "底数恒为一时幂值一直不变。"]
    readings := #[concept40L]
  } #[
    pick "登记幂值" "0" #[option "0", option "2", option "1"],
    pick "给同一幂值找第二个指数" "2" #[option "1", option "0", option "2"]
  ]

def level14 : Level := withMoves {
    id := "pm-40-14"
    title := "第 248C 关 · 底数减半时幂表向哪边走"
    upstreamTitle := some "对数拓展｜性质"
    intro := "从 1 向右每轮乘 1/2。给 1/8 和 4 分别找指数。"
    conclusion := "底数在零与一之间的幂表仍可反读。"
    prelude := classroom
    challenge := challenge%  :
      ∃ right : Int, (PMath.LogCard (1/2) (1/8) right 1) ∧
      ∃ left : Int, PMath.LogCard (1/2) 4 left 1 := by
        pm_step right : Int where PMath.LogCard (1/2) (1/8) right 1 using 3
        pm_finish left : Int where PMath.LogCard (1/2) 4 left 1 using -2
    hints := #[hint "指数增加时数值变小；倒退则每轮乘二。", correction "指数增加时数值变小；倒退则每轮乘二。"]
    readings := #[concept40L]
  } #[
    pick "读出右边的列" "-3" #[option "8", option "3", option "-3"],
    pick "反向走回较大的值" "2" #[option "-2", option "2", option "-4"]
  ]

def level15 : Level := withMoves {
    id := "pm-40-15"
    title := "第 248D 关 · 没有整数列也有对数"
    upstreamTitle := some "对数拓展｜例题"
    intro := "在以 3 为底的表上，10 落在哪两列的幂值之间？给下界列号和上界的真数。"
    conclusion := "找不到整列时可以先给对数夹界。"
    prelude := classroom
    challenge := challenge%  :
      ∃ k : Nat, (3^k<10 ∧ 10<3^(k+1)) ∧
      ∃ top : Nat, top=3^(k+1) := by
        pm_step k : Nat where 3^k<10 ∧ 10<3^(k+1) using 2
        pm_finish top : Nat where top=3^(k+1) using 27
    hints := #[hint "先查 9 和 27。", correction "先查 9 和 27。"]
    readings := #[concept40L]
  } #[
    pick "确定相邻列" "1" #[option "2", option "1", option "3"],
    pick "报出右端幂值" "9" #[option "9", option "30", option "27"]
  ]

def level16 : Level := withMoves {
    id := "pm-40-16"
    title := "第 248E 关 · 分数底数与分数对数同时出现"
    upstreamTitle := some "对数拓展｜例题"
    intro := "用底数 1/4 读真数 1/2 与 2。两次读数各是二分之几？"
    conclusion := "底数小于一时，真数越大，读数越小。"
    prelude := classroom
    challenge := challenge%  :
      ∃ p : Int, (PMath.LogCard (1/4) (1/2) p 2) ∧
      ∃ n : Int, PMath.LogCard (1/4) 2 n 2 := by
        pm_step p : Int where PMath.LogCard (1/4) (1/2) p 2 using 1
        pm_finish n : Int where PMath.LogCard (1/4) 2 n 2 using -1
    hints := #[hint "把真数平方，再与底数的整数次幂核对。", correction "把真数平方，再与底数的整数次幂核对。"]
    readings := #[concept40L]
  } #[
    pick "给半数找分子" "-1" #[option "-1", option "2", option "1"],
    pick "给二找分子" "1" #[option "-2", option "-1", option "1"]
  ]

def level17 : Level := withMoves {
    id := "pm-40-17"
    title := "第 248F 关 · 用二的表翻译八的表"
    upstreamTitle := some "对数拓展｜应用"
    intro := "64 以二为底读几，以八为底读几？把两张指数牌换到以二为底的同一尺度。"
    conclusion := "换底时每一整格代表的指数单位会变。"
    prelude := classroom
    challenge := challenge%  :
      ∃ baseTwo : Int, (PMath.LogCard 2 64 baseTwo 1) ∧
      ∃ baseEight : Int, PMath.LogCard 8 64 baseEight 1 ∧ 3*baseEight=baseTwo := by
        pm_step baseTwo : Int where PMath.LogCard 2 64 baseTwo 1 using 6
        pm_finish baseEight : Int where PMath.LogCard 8 64 baseEight 1 ∧ 3*baseEight=baseTwo using 2
    hints := #[hint "八本身就是二的三次方。", correction "八本身就是二的三次方。"]
    readings := #[concept40R]
  } #[
    pick "读二进倍率" "8" #[option "5", option "6", option "8"],
    pick "三格合一后再读" "3" #[option "2", option "3", option "6"]
  ]

def level18 : Level := withMoves {
    id := "pm-40-18"
    title := "第 248G 关 · 同底条件不可丢"
    upstreamTitle := some "对数拓展｜反例"
    intro := "log₂8 与 log₄16 都是整数。先读两张卡，再核对两读数之和能否当作 log₂(8×16)。"
    conclusion := "对数相加对应真数相乘时，各卡须在同一幂表。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Int, (PMath.LogCard 2 8 first 1) ∧
      ∃ second : Int, PMath.LogCard 4 16 second 1 ∧ ¬PMath.LogCard 2 (8*16) (first+second) 1 := by
        pm_step first : Int where PMath.LogCard 2 8 first 1 using 3
        pm_finish second : Int where PMath.LogCard 4 16 second 1 ∧ ¬PMath.LogCard 2 (8*16) (first+second) 1 using 2
    hints := #[hint "第二张卡要先换底。", correction "第二张卡要先换底。"]
    readings := #[concept40R]
  } #[
    pick "读第一张卡" "2" #[option "3", option "2", option "8"],
    pick "核验混底相加" "4" #[option "4", option "16", option "2"]
  ]

def level19 : Level := withMoves {
    id := "pm-40-19"
    title := "第 247G 关 · 同一真数可以有不同读数"
    upstreamTitle := some "对数拓展｜性质"
    intro := "真数固定为 16，分别以 2 和 4 为底。再说明为什么第二个读数只有第一个的一半。"
    conclusion := "给对数报数时需要同时指明底数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Int, (PMath.LogCard 2 16 a 1) ∧
      ∃ b : Int, PMath.LogCard 4 16 b 1 ∧ 2*b=a := by
        pm_step a : Int where PMath.LogCard 2 16 a 1 using 4
        pm_finish b : Int where PMath.LogCard 4 16 b 1 ∧ 2*b=a using 2
    hints := #[hint "以四为底的一轮等于以二为底的两轮。", correction "以四为底的一轮等于以二为底的两轮。"]
    readings := #[concept40L]
  } #[
    pick "读二的表" "2" #[option "2", option "8", option "4"],
    pick "把两轮二倍并为一轮四倍" "4" #[option "1", option "2", option "4"]
  ]

def level20 : Level := withMoves {
    id := "pm-40-20"
    title := "第 248H 关 · 对数的零与零的对数"
    upstreamTitle := some "对数拓展｜反例"
    intro := "给 log₅1 找读数。再检查把真数改成零会在哪个条件失败。"
    conclusion := "对数值等于零可以发生，真数等于零则没有实数对数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ origin : Int, (PMath.LogCard 5 1 origin 1) ∧
      ∃ x : Rat, x=(5:Rat)^origin ∧ x>0 ∧ ¬PMath.LogCard 5 0 origin 1 := by
        pm_step origin : Int where PMath.LogCard 5 1 origin 1 using 0
        pm_finish x : Rat where x=(5:Rat)^origin ∧ x>0 ∧ ¬PMath.LogCard 5 0 origin 1 using 1
    hints := #[hint "合法的幂表在零指数格记一，所有幂值都为正。", correction "合法的幂表在零指数格记一，所有幂值都为正。"]
    readings := #[concept40L]
  } #[
    pick "标出能读零的那一格" "1" #[option "5", option "0", option "1"],
    pick "乘方验回合法真数" "0" #[option "1", option "0", option "5"]
  ]

def level21 : Level := withMoves {
    id := "pm-40-21"
    title := "第 248I 关 · 响铃的倍率与时间"
    upstreamTitle := some "指数与对数拓展｜应用"
    intro := "每隔 3 分钟数量翻倍，从 6 增至 96。先用比值找轮数，再求经过时间。"
    conclusion := "算增长时间需要同时知道倍率和每轮的持续时间。"
    prelude := classroom
    challenge := challenge%  :
      ∃ n : Nat, (6*2^n=96) ∧
      ∃ minutes : Nat, minutes=3*n := by
        pm_step n : Nat where 6*2^n=96 using 4
        pm_finish minutes : Nat where minutes=3*n using 12
    hints := #[hint "幂表中查的是倍率而非绝对数量。", correction "幂表中查的是倍率而非绝对数量。"]
    readings := #[concept40L]
  } #[
    pick "找到翻倍轮数" "16" #[option "4", option "16", option "5"],
    pick "把轮数换成分钟" "7" #[option "7", option "48", option "12"]
  ]

def level22 : Level := withMoves {
    id := "pm-40-22"
    title := "第 248J 关 · 指数牌出现负号时乘积仍可核对"
    upstreamTitle := some "对数拓展｜性质"
    intro := "以 2 为底分别读 1/4 和 8，把两张读数卡相加来求乘积 2 的位置。"
    conclusion := "正负指数可以抵消，乘积的对数仍适用加法。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Int, (PMath.LogCard 2 (1/4) a 1) ∧
      ∃ b : Int, PMath.LogCard 2 8 b 1 ∧ PMath.LogCard 2 2 (a+b) 1 := by
        pm_step a : Int where PMath.LogCard 2 (1/4) a 1 using -2
        pm_finish b : Int where PMath.LogCard 2 8 b 1 ∧ PMath.LogCard 2 2 (a+b) 1 using 3
    hints := #[hint "先验真数的积，再核指数的和。", correction "先验真数的积，再核指数的和。"]
    readings := #[concept40R]
  } #[
    pick "读四分之一" "2" #[option "2", option "-4", option "-2"],
    pick "接上八的读数并验回二" "8" #[option "1", option "3", option "8"]
  ]

def level23 : Level := withMoves {
    id := "pm-40-23"
    title := "第 246C 关 · 科学记数法向右一栏"
    upstreamTitle := some "40.2｜定理"
    intro := "a×10ⁿ 的数扩大十倍，首因数 a 保持不变。证明指数正好加一。"
    conclusion := "同样的有效数字可以沿数量级平移。"
    prelude := classroom
    context := #["a : Rat", "n : Nat"]
    challenge := challenge% (a : Rat) (n : Nat) :
      (a*10^n)*10=a*10^(n+1) := by
        rw [Rat.mul_assoc]
        rw [Rat.pow_succ]
    hints := #[hint "把末尾的十归入十的幂。", correction "把末尾的十归入十的幂。"]
    readings := #[concept40]
  } #[
    fact "先将后两个因数分组",
    fact "认出十的下一次幂"
  ] (wrongMoves := #[{id := "other", label := "扩大十倍使指数也乘十", code := "have bad : 10^2*10=10^(2*10) := by decide"}])

def level24 : Level := withMoves {
    id := "pm-40-24"
    title := "第 247H 关 · 合格对数卡自动排除零和一作底"
    upstreamTitle := some "对数拓展｜定理"
    intro := "假定一张以 b 为底、真数 x 的对数卡已经通过。把它携带的条件取出来，证明 b≠0、b≠1 并且 x>0。"
    conclusion := "运算律只有在定义域内可以使用。"
    prelude := classroom
    context := #["b x : Rat", "m : Int", "d : Nat", "card : PMath.LogCard b x m d"]
    challenge := challenge% (b x : Rat) (m : Int) (d : Nat) (card : PMath.LogCard b x m d) :
      b≠0 ∧ b≠1 ∧ 0<x := by
        refine ⟨Rat.ne_of_gt card.basePos, ?_⟩
        exact ⟨card.baseNotOne,card.valuePos⟩
    hints := #[hint "查底数与真数的正性，再查底数排除一的条件。", correction "查底数与真数的正性，再查底数排除一的条件。"]
    readings := #[concept40L]
  } #[
    fact "由底数为正排除零",
    fact "分别交出底数和真数的限制"
  ] (wrongMoves := #[{id := "other", label := "以零作真数也可获得普通对数", code := "have bad : PMath.LogCard 2 0 0 1 := by decide +kernel"}])

def level25 : Level := withMoves {
    id := "pm-40-25"
    title := "第 248K 关 · 同一对数的分数牌可以扩分"
    upstreamTitle := some "对数拓展｜定理"
    intro := "检查一张 log_b(x)＝m/d 的读数卡。把指数改记为 2m/(2d)，说明这一张卡仍能乘方验回。"
    conclusion := "改变指数的分数写法不会改变合法的对数读数。"
    prelude := classroom
    context := #["b x : Rat", "m : Int", "d : Nat", "h : PMath.LogCard b x m d"]
    challenge := challenge% (b x : Rat) (m : Int) (d : Nat) (h : PMath.LogCard b x m d) :
      PMath.LogCard b x (m*2) (d*2) := by
        have positive : 0<(2:Nat) := by decide
        exact h.refineScale 2 positive
    hints := #[hint "把原来的验算等式两边再平方。", correction "把原来的验算等式两边再平方。"]
    readings := #[concept40R]
  } #[
    fact "先确认细分倍数是正数",
    fact "将分子和分母同时扩大两倍"
  ] (wrongMoves := #[{id := "other", label := "只放大分子也总能通过", code := "have bad : PMath.LogCard 2 8 6 1 := by decide +kernel"}])

def level26 : Level := withMoves {
    id := "pm-40-26"
    title := "第 247I 关 · 指数表往左一步为什么是除底数"
    upstreamTitle := some "40.2；指数拓展｜定理"
    intro := "已知 b 为正，从指数 k－1 的位置乘 b 回到 k。用整数次幂的法则证明它对负的 k 也成立。"
    conclusion := "零点两侧使用相同的增长规则。"
    prelude := classroom
    context := #["b : Rat", "pos : 0<b", "k : Int"]
    challenge := challenge% (b : Rat) (pos : 0<b) (k : Int) :
      b^(k-1)*b=b^k := by
        rw [← Rat.zpow_add_one (Rat.ne_of_gt pos)]
        rw [Int.sub_add_cancel]
    hints := #[hint "指数减一再加一，回到原列。", correction "指数减一再加一，回到原列。"]
    readings := #[concept40P]
  } #[
    fact "把一次乘底数并入指数",
    fact "撤销指数的一退一进"
  ] (wrongMoves := #[{id := "other", label := "把负指数读成负的幂值", code := "have bad : (2:Rat)^(-1:Int)<0 := by decide +kernel"}])

def level27 : Level := withMoves {
    id := "pm-40-27"
    title := "第 248L 关 · 幂表的起点与第一格适用于每个合法底"
    upstreamTitle := some "对数拓展｜定理"
    intro := "设 b>0 且 b≠1，为真数 1 和 b 分别给出零指数与一指数的合法对数凭证。"
    conclusion := "log_b(1)＝0 与 log_b(b)＝1 对所有合法底数成立。"
    prelude := classroom
    context := #["b : Rat", "pos : 0<b", "notOne : b≠1"]
    challenge := challenge% (b : Rat) (pos : 0<b) (notOne : b≠1) :
      PMath.LogCard b 1 0 1 ∧ PMath.LogCard b b 1 1 := by
        constructor
        exact ⟨pos,notOne,by decide,by decide,by simp [Rat.zpow_zero,Rat.pow_one]⟩
        exact ⟨pos,notOne,pos,by decide,by simp [Rat.pow_one,Rat.zpow_one]⟩
    hints := #[hint "两张卡都要交代合法底数、正真数及乘方验算。", correction "两张卡都要交代合法底数、正真数及乘方验算。"]
    readings := #[concept40L]
  } #[
    fact "分开制作两张卡",
    fact "为起点与分母一填写条件，计算零次幂",
    fact "检验底数在它自己的一次幂位置"
  ] (wrongMoves := #[{id := "other", label := "让底数一也产生唯一读数", code := "have bad : PMath.LogCard 1 1 0 1 := by decide +kernel"}])

def level28 : Level := withMoves {
    id := "pm-40-28"
    title := "第 248M 关 · 幂表的负指数卡对应倒数"
    upstreamTitle := some "对数拓展｜定理"
    intro := "若 x＝bᵐ，b 为正，求 x 的倒数在同一幂表的哪一列。把推理写成整数指数等式。"
    conclusion := "非零真数取倒数时，对数读数改变符号。"
    prelude := classroom
    context := #["b x : Rat", "m : Int", "reading : x=b^m"]
    challenge := challenge% (b x : Rat) (m : Int) (reading : x=b^m) :
      x⁻¹=b^(-m) := by
        rw [reading]
        exact (Rat.zpow_neg b m).symm
    hints := #[hint "将 m 变成 −m，幂表的正向操作被逐次撤销。", correction "将 m 变成 −m，幂表的正向操作被逐次撤销。"]
    readings := #[concept40R]
  } #[
    fact "先以读数替换真数",
    fact "使用负指数定义翻转幂值"
  ] (wrongMoves := #[{id := "other", label := "把倒数误写为相反数", code := "have bad : (2:Rat)⁻¹= -2 := by decide +kernel"}])

def level29 : Level := withMoves {
    id := "pm-40-29"
    title := "第 248N 关 · 底数在零和一之间的下一格"
    upstreamTitle := some "对数拓展｜定理"
    intro := "证明底数在 0 和 1 之间时，从任意整数指数 k 走到 k＋1，幂值必然变小。"
    conclusion := "方向反转不妨碍唯一读数，反而说明为什么必须写明底数。"
    prelude := classroom
    context := #["b : Rat", "low : 0<b", "high : b<1", "k : Int"]
    challenge := challenge% (b : Rat) (low : 0<b) (high : b<1) (k : Int) :
      b^(k+1)<b^k := by
        have pos : 0<b^k := Rat.zpow_pos low
        have step := Rat.mul_lt_mul_of_pos_left high pos
        simpa only [Rat.zpow_add_one (Rat.ne_of_gt low),Rat.mul_one] using step
    hints := #[hint "将 b<1 的两边乘以正的旧幂值。", correction "将 b<1 的两边乘以正的旧幂值。"]
    readings := #[concept40L]
  } #[
    fact "先证明原来的幂值为正",
    fact "用这个正数放大 b 与一的不等式",
    fact "认出左端的下一次幂和右端的原幂"
  ] (wrongMoves := #[{id := "other", label := "任何合法底数的表都向右增大", code := "have bad : (1/3:Rat)<(1/3)^2 := by decide +kernel"}])

def world : World where
  id := "pm-40"
  title := "第40章　科学记数法"
  group := "小数"
  description := "§40.1–40.2。用十的幂记录数量级，再沿幂表反读指数，验证对数的乘积、商和幂法则。"
  prerequisites := #["pm-39"]
  levels := #[
    level01, level06, level07, level23, level02, level08, level09,
    level10, level11, level12, level13, level19, level24, level26,
    level03, level04, level05, level14, level15, level16, level17,
    level18, level20, level21, level22, level25, level27, level28,
    level29
  ]

end PrimaryMath.C40
