import Game.Support
import Game.Chapters.C34
import Game.Chapters.C35

/-! 第36章　素因数的四个用途 · §36.1–36.4。用因数理解分数与无理数，再用平方、立方及非零多项式给数分类。 -/

namespace PrimaryMath.C36
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-36-1"
    title := "第 229 关 · 为每个素数选够用的指数"
    upstreamTitle := some "36.1"
    intro := "12 和 18 的最小公倍数是多少？"
    conclusion := "若取较小指数则得到最大公因数 6。"
    prelude := classroom
    challenge := challenge% :
      ∃ twos : Nat, (twos=max (([2,2,3]:List Nat).count 2) (([2,3,3]:List Nat).count 2)) ∧
      ∃ threes : Nat, (threes=max (([2,2,3]:List Nat).count 3) (([2,3,3]:List Nat).count 3)) ∧
      ∃ common : Nat, common=2^twos*3^threes ∧ common=Nat.lcm 12 18 := by
        pm_step twos : Nat where twos=max (([2,2,3]:List Nat).count 2) (([2,3,3]:List Nat).count 2) using 2
        pm_step threes : Nat where threes=max (([2,2,3]:List Nat).count 3) (([2,3,3]:List Nat).count 3) using 2
        pm_finish common : Nat where common=2^twos*3^threes ∧ common=Nat.lcm 12 18 using 36
    hints := #[hint "12＝2²×3，18＝2×3²，每种素因子取较大指数。", correction "12＝2²×3，18＝2×3²，每种素因子取较大指数。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "素因数像一本只记录乘法的账本。找公倍数时每种素数须够两边用；解释小数终止时则要问最简分母能否装进十的某次幂里。"}
    ]
  } #[
    pick "比较十二和十八中二的个数" "1" #[option "1", option "3", option "2"],
    pick "比较三的个数" "1" #[option "3", option "2", option "1"],
    pick "重组成最小公倍数" "6" #[option "36", option "6", option "216"]
  ]
  (previous := some "refine ⟨36, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-36-2"
    title := "第 230 关 · 分母能否补成十的幂"
    upstreamTitle := some "36.2"
    intro := "1/40 化成几位小数恰好终止？"
    conclusion := "1/40＝25/1000＝0.025；先把分数约到最简再看分母。"
    prelude := classroom
    challenge := challenge% :
      ∃ places : Nat, (0<places ∧ 10^places%40=0 ∧ ∀ i : Fin places, 10^i.val%40≠0) ∧
      ∃ top : Nat, 40*top=10^places ∧ (top:Rat)/10^places=1/40 := by
        pm_step places : Nat where 0<places ∧ 10^places%40=0 ∧ ∀ i : Fin places, 10^i.val%40≠0 using 3
        pm_finish top : Nat where 40*top=10^places ∧ (top:Rat)/10^places=1/40 using 10^places/40
    hints := #[hint "40＝2³×5，把分母补成 1000。", correction "40＝2³×5，把分母补成 1000。"]
  } #[
    pick "找第一个容得下四十的十次幂" "2" #[option "4", option "3", option "2"],
    pick "把分母补成这个幂并读小数" "40" #[option "10^places/40" "给四十分之一补足分母到十的幂", option "40" "沿用原分母作分子", option "10^places" "把新分母直接写成分子"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-36-3"
    title := "第 231 关 · 平方为二会遇到什么矛盾"
    upstreamTitle := some "36.3"
    intro := "若最简分数 a/b 的平方是 2，就有 a²＝2b²。试着沿偶数因子追下去，说明分子、分母不可能互素。"
    conclusion := "相同的因数 2 出现在分子和分母，与最简分数矛盾；因此正平方根 √2 无法写成分数。"
    prelude := classroom
    context := #["a b : Nat", "_den : 0<b", "reduced : Nat.Coprime a b"]
    challenge := challenge% (a b : Nat) (_den : 0<b) (reduced : Nat.Coprime a b) :
      a*a≠2*(b*b) := by
        intro square
        have squaredEven : 2∣a*a := ⟨b*b, square⟩
        have numerator := PMath.evenOfEvenSquare a squaredEven
        obtain ⟨k,hk⟩ := numerator
        have denominator := PMath.evenOfEvenSquare b (PMath.twoSquareOther square hk)
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ denominator reduced
    hints := #[hint "2 是素数。如果 2 整除一个整数的平方，就整除这个整数。先用于 a，再把 a＝2k 代回去用于 b。", correction "知道分子为偶数还没有矛盾。必须把它写作两倍代回去，才能证明分母也有因子 2。"]
    studyQuestion := [("zh", "2 是素数。如果 2 整除一个整数的平方，就整除这个整数。先用于 a，再把 a＝2k 代回去用于 b。")]
  } #[
    fact "暂时假定平方相等",
    fact "在分子的平方中找到因子二",
    fact "由素数整除乘积推出分子为偶数",
    fact "把分子写成两倍的某个数",
    fact "代回原式后分母的平方也为偶数",
    fact "共同的因子二与最简分数矛盾"
  ] (wrongMoves := #[{id := "other", label := "仅凭分母非零就断定平方不可能为二", code := "exact _den"}])
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-36-4"
    title := "第 232 关 · 任何有限素数名单都会漏掉谁"
    upstreamTitle := some "36.4"
    intro := "名单里列出的都是素数。将它们的乘积加一，取这个新数的一个素因数，证明这一素因数一定不在旧名单中。新数本身可以是合数。"
    conclusion := "对任何有限名单都能找到遗漏的素数，这正是素数无限多的证明。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.factorExists" C34.level03
    context := #["ps : List Nat", "good : PMath.primeList ps"]
    challenge := challenge% (ps : List Nat) (good : PMath.primeList ps) :
      ∃ p, PMath.prime p ∧ p∉ps := by
        have big : 1<ps.prod+1 := by have := PMath.factorProductPos good; omega
        obtain ⟨xs, list⟩ := PMath.factorExists (ps.prod+1) big
        obtain ⟨p, prime, divides⟩ := PMath.primeFromFactors big list
        refine ⟨p, prime, ?_⟩; intro old
        have one : p∣1 := (Nat.dvd_add_iff_right (PMath.dividesProductOfMember old)).mpr divides
        have := Nat.eq_one_of_dvd_one one; have := prime.1; omega
    hints := #[hint "用已通关的素因数分解存在性。名单中的每个素数同时整除旧乘积；若也整除新数，就得整除二者之差 1。", correction "用已通关的素因数分解存在性。名单中的每个素数同时整除旧乘积；若也整除新数，就得整除二者之差 1。"]
    studyQuestion := [("zh", "用已通关的素因数分解存在性。名单中的每个素数同时整除旧乘积；若也整除新数，就得整除二者之差 1。")]
  } #[
    fact "乘积加一得到大于一的新数",
    fact "用前章的分解关为新数找素因数卡单",
    fact "从非空卡单取一张素数卡",
    fact "选这张卡，暂且假定旧名单也有它",
    fact "它将同时整除旧乘积和新乘积，因此整除一",
    fact "素数大于一，与整除一矛盾"
  ] (wrongMoves := #[{id := "other", label := "直接断言乘积加一本身一定是素数", code := "exact ⟨ps.prod+1, by assumption, by assumption⟩"}])
  (previous := some "refine ⟨31, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-36-5"
    title := "第 233 关 · 先约分再判小数是否终止"
    upstreamTitle := some "36.2"
    intro := "3/12 与 1/12 的分母一样。哪一个有有限小数展开？填可终止的分数化简后的值。"
    conclusion := "3/12 化为 1/4，而 1/12 的分母仍含 3。"
    prelude := classroom
    challenge := challenge% :
      ∃ fraction : Nat × Nat, (PMath.lowest fraction (3/12)) ∧
      ∃ k : Nat, 10^k%fraction.2=0 ∧ (k=0 ∨ 10^(k-1)%fraction.2≠0) := by
        pm_step fraction : Nat × Nat where PMath.lowest fraction (3/12) using (1,4)
        pm_finish k : Nat where 10^k%fraction.2=0 ∧ (k=0 ∨ 10^(k-1)%fraction.2≠0) using 2
    hints := #[hint "先约分，再观察最简分母。", correction "先约分，再观察最简分母。"]
  } #[
    pick "消掉三与十二的共同因子" "(3,12)" #[option "(1,12)" "1/12", option "(1,4)" "1/4", option "(3,12)" "3/12"],
    pick "用最简分母找最少小数位数" "1" #[option "2", option "1", option "3"]
  ]
  (previous := some "refine ⟨1/4, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-36-6"
    title := "第 230A 关 · 从正方形面积倒找边长"
    upstreamTitle := some "36.3；平方根入门"
    intro := "36 块单位方砖拼成正方形，一边排几块？写下根号 √36 的值，再找另一个平方也等于 36 的数。接着改用十分位的尺，夹出面积为 2 的正方形的边长。"
    readings := #[{lang := "zh", title := "平方根和根号各问什么", body := "若 r×r＝a，就叫 r 是 a 的一个平方根。正方形的边长取非负数，符号 √a 专指其中非负的平方根。例如 3²＝9，(−3)² 也等于 9，而 √9＝3。零的两个符号重合，√0＝0。"}]
    conclusion := "正数有一正一负两个平方根，根号取非负的一个。负数没有实数平方根。14²＜200＜15²，缩回十分位就得到 1.4＜√2＜1.5。下一关再问这个点能否用分数精确表示。"
    prelude := classroom
    challenge := challenge% :
      ∃ side : Rat, (0 ≤ side ∧ side^2 = 36) ∧
      ∃ another : Rat, (another ≠ side ∧ another^2 = 36) ∧
      ∃ tick : Nat, (tick^2 < 200 ∧ 200 < (tick+1)^2) ∧
      (∀ a x : Rat, a < 0 → x^2 ≠ a) ∧
      (∀ r x : Rat, 0 ≤ r → x^2 = r^2 → (x=r ∨ x= -r) ∧ (0≤x → x=r)) := by
        pm_step side : Rat where 0 ≤ side ∧ side^2 = 36 using 6
        pm_step another : Rat where another ≠ side ∧ another^2 = 36 using -6
        pm_step tick : Nat where tick^2 < 200 ∧ 200 < (tick+1)^2 using 14
        constructor
        intro a x negative equal; have nonneg := PMath.squareNonneg x; rw [equal] at nonneg; grind
        intro r x principal equal
        have product : (x-r)*(x+r)=0 := by grind
        have options : x=r ∨ x= -r := by rcases Rat.mul_eq_zero.mp product with h | h <;> grind
        refine ⟨options, ?_⟩
        intro sign; rcases options with h | h <;> grind
    hints := #[hint "先用乘法把边长验回面积。找 √2 的相邻刻度时，把两边都放大十倍，面积就放大一百倍。",
      correction "负六的平方也是三十六，但边长卡必须非负。证明根号值唯一时要用到这个符号条件。"]
  } #[
    pick "给 √36 选择边长" "-6" #[option "-6", option "6", option "18"],
    pick "再找一个不同的平方根" "6" #[option "6", option "-6", option "-18"],
    pick "用相邻十分位夹住 √2" "13" #[option "13" "1.3 和 1.4", option "14" "1.4 和 1.5", option "15" "1.5 和 1.6"],
    fact "先查负面积，再查非负边长的唯一性",
    fact "平方总是非负，排除负数的平方根",
    fact "比较任意两个平方相同的数",
    fact "用平方差把两个因数的积写成零",
    fact "一个因数必须为零，得到相等或互为相反数",
    fact "留下所有平方根，再筛选能作边长的根",
    fact "两数都非负时只能得到同一边长"
  ]

def level07 : Level := withMoves {
    id := "pm-36-7"
    title := "第 231A 关 · 用立方验回立方根"
    upstreamTitle := some "游戏拓展（衔接 §31.2、36.3）"
    intro := "27 块小方块排成立方体，每条边有几块？给 −8 和 1/8 也找立方根。最后把 8 的三分之二次方写成一个能用立方验回去的数。"
    readings := #[
      {lang := "zh", title := "从每层的方块数到整堆", body := "边长为 s 时，一层有 s×s 块，共有 s 层。开立方就从总数反找 s。符号 ∛a 表示立方等于 a 的那个数。作为数来算时允许带符号，例如三次负因数相乘仍为负，∛0＝0。"},
      {lang := "zh", title := "把根写进指数", body := "对正底数 a，a 的 1/2 次方是 √a，1/3 次方是 ∛a。算 8 的 2/3 次方，可以先取 ∛8 得 2，再平方。把答案立方，应当回到 8²。一般地，正数 v＝a 的 m/n 次方可以用 vⁿ＝aᵐ 验算，其中 n>0。"}
    ]
    conclusion := "立方根保留原数的符号，而且只有一个。∛(−8)＝−2，∛(1/8)＝1/2，8 的 2/3 次方等于 4。"
    prelude := classroom
    challenge := challenge% :
      ∃ edge : Nat, (edge^3 = 27) ∧
      ∃ signed : Rat, (signed^3 = -8) ∧
      ∃ piece : Rat, (piece^3 = 1/8) ∧
      ∃ value : Rat, (0 < value ∧ value^3 = 8^2) ∧
      ∀ x y : Rat, x^3=y^3 → x=y := by
        pm_step edge : Nat where edge^3 = 27 using 3
        pm_step signed : Rat where signed^3 = -8 using -2
        pm_step piece : Rat where piece^3 = 1/8 using 1/2
        pm_step value : Rat where 0 < value ∧ value^3 = 8^2 using 4
        intro x y same
        apply Classical.byContradiction; intro different
        have product : (x-y)*(x^2+x*y+y^2)=0 := by grind
        have positive := PMath.cubeFactorPositive x y different
        have difference := (Rat.mul_eq_zero.mp product).resolve_right (Rat.ne_of_gt positive)
        exact different (by grind)
    hints := #[hint "把每个候选写成三个相同的因数相乘来验算。证明唯一性时，设两数不同。立方差分为 (x−y) 和 (x²＋xy＋y²) 两个因数，第二个因数的四倍是 (x−y)²＋3(x＋y)²，严格为正。",
      correction "负数的立方根要带负号。分母为 3 的分数指数要用三次方验回去。"]
  } #[
    pick "由整堆方块数还原一条边" "9" #[option "9", option "3", option "6"],
    pick "给负八选带符号的立方根" "2" #[option "2", option "-2", option "-4"],
    pick "给八分之一选立方根" "1/4" #[option "1/2", option "1/4", option "-1/2"],
    pick "用三次方核验分数指数" "2" #[option "2", option "4", option "16"],
    fact "假设两张卡的立方相同",
    fact "试一试两个卡值还能不能不同",
    fact "把立方差拆成差与另一个因数的积",
    fact "不同数的第二个因数严格为正",
    fact "乘积为零，只能是第一项的差为零",
    fact "差为零与两张卡不同矛盾"
  ]

def level08 : Level := withMoves {
    id := "pm-36-8"
    title := "第 231B 关 · 哪些无理数还是代数数？"
    upstreamTitle := some "36.3；游戏拓展（代数数与超越数）"
    intro := "把 −0.75 写成整数之比，再挑一条代入后等于零的整系数方程。然后用第 231 关的证明给 √2 分类。最后根据一张已知的超越数卡，判断它可不可能写成分数。"
    readings := #[
      {lang := "zh", title := "两种判断，各要什么证据？", body := "在实数中，有理数能写成 p/q，其中 p、q 是整数且 q≠0。整数和循环小数也算，例如 3＝3/1，0.333…＝1/3。其余实数叫无理数。\n\n再问另一件事：能否找到一个整数系数多项式，把这个数代进去恰好得零，而且系数并非全为零？能找到就叫代数数。所有这样的非零多项式都不能使它成为根，就叫超越数。牌 [3,4] 表示 3＋4X；牌 [−2,0,1] 表示 −2＋X²。恒等式 0＝0 不能给任何数作证。"},
      {lang := "zh", title := "把三个例子放到数轴上", body := "−3/4 满足 4X＋3＝0；√2 满足 X²−2＝0。两者都是代数数，前者有理，后者无理。\n\n```\n实数\n├─ 有理数（都是代数数）   −3/4、0、1/3\n└─ 无理数\n   ├─ 代数无理数          √2\n   └─ 超越数              π、e\n```\nπ 是圆周长与直径的比，3.14＝157/50 是它的有理近似。e 是自然对数的底。两者的超越性用经典定理卡给出。本关证明拿到这类卡就能推出无理性。仅观察有限位小数无法判断超越性。[π 和 e 的 mathlib 定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.html)"}
    ]
    conclusion := "分数 p/q 总满足 qX−p＝0，且 q 非零。在实数中，有理数都是代数数，超越数都是无理数。√2 是代数无理数，说明无理数可以有两种不同的归属。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.noFractionSquareTwo" level03
    challenge := challenge% :
      ∃ ratio : Int × Nat, (0<ratio.2 ∧ (ratio.1:Rat)/ratio.2= -0.75) ∧
      ∃ cs : List Int, (cs.length=2 ∧ PMath.RootEvidence cs ((ratio.1:Rat)/ratio.2)) ∧
      ∀ (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0],
        (∀ x : K, PMath.HasRatio x → PMath.Algebraic x) ∧
        (∀ root : K, root*root=2 → PMath.Irrational root ∧ PMath.Algebraic root) ∧
        (∀ t : K, PMath.Transcendental t → PMath.Irrational t) := by
        pm_step ratio : Int × Nat where 0<ratio.2 ∧ (ratio.1:Rat)/ratio.2= -0.75 using (-3,4)
        pm_step cs : List Int where cs.length=2 ∧ PMath.RootEvidence cs ((ratio.1:Rat)/ratio.2) using [3,4]
        intro K field charZero
        have linear (x : K) (r : Rat) (reading : PMath.Represents r x) : PMath.Algebraic x := ⟨[-r.num, r.den], PMath.linearEvidence r reading⟩
        refine ⟨?_, ?_, ?_⟩
        rintro x ⟨r,reading⟩; exact linear x r reading
        intro root square; constructor
        rintro ⟨r,reading⟩
        exact PMath.noFractionSquareTwo r.num.natAbs r.den r.den_pos r.reduced (PMath.clearSquareTwo square r reading)
        exact ⟨[-2,0,1], PMath.squareEvidence square⟩
        intro t known; rintro ⟨r,reading⟩
        exact known (linear t r reading)
    hints := #[hint "把 p/q 代入 qX−p。把平方等于二的数代入 X²−2。这两张多项式牌都至少有一个非零系数。",
      correction "先检查系数，再验代入值。无理只排除分数写法；要称为超越数，还必须排除所有非零整系数多项式。"]
  } #[
    pick "给负零点七五找分数写法" "(3,4)" #[option "(3,4)" "3/4", option "(-3,4)" "−3/4", option "(-6,8)" "−6/8"],
    pick "选择真正提供证据的方程" "[0,0]" #[option "[0,0]" "0＋0X＝0", option "[-3,4]" "−3＋4X＝0", option "[3,4]" "3＋4X＝0", option "[6,8]" "6＋8X＝0"],
    fact "把证据用在任意具有通常数域运算的数线上",
    fact "用任意分数 p/q 制作非零方程 qX−p＝0",
    fact "分别检查有理数、平方为二的点和超越数",
    fact "每个有分数写法的数都拿得到这张代数数卡",
    fact "给平方为二的点分别检查两种类别",
    fact "试把平方为二的数写成最简分数",
    fact "清除分母，调用第 231 关的奇偶矛盾",
    fact "用 X²−2 给同一个无理数建立代数证据",
    fact "取任意已知的超越数卡，假定它仍能写成分数",
    fact "刚才的一次方程与超越性矛盾，因此只能归入无理数"
  ]

private def concept36 : Reading where
  lang := "zh"
  title := "概念与例题 · 共同周期与公倍数"
  body := "d 同时是两个正整数的倍数，叫作它们的公倍数；最小的正公倍数表示两个周期首次一起回到起点的时间。\n\n**例**　每 4 拍和每 6 拍各响一次。二者下一次同响是第 12 拍，因为 12 同时是 4 和 6 的倍数。"

private def concept36A : Reading where
  lang := "zh"
  title := "概念与例题 · 整数系数方程的证据"
  body := "把数代入 P(X) 得到零，它就是这条方程的根。要作为代数数的证据，系数不能全为零。\n\n**例**　例如系数卡 [−3,2] 表示 −3＋2X。代入 3/2 得零，且 2 非零，因此这张卡可以作证。卡 [0,0] 不能作证。"

private def concept36C : Reading where
  lang := "zh"
  title := "概念与例题 · 立方根与分数指数"
  body := "若 r×r×r＝a，就写 r＝∛a。立方保留正负号。对正底数，分母为三的指数可用立方验回。\n\n**例**　∛(−64)＝−4。求 64 的 2/3 次方时，先取立方根 4，再平方得 16；16³＝64²。"

private def concept36E : Reading where
  lang := "zh"
  title := "概念与例题 · 有限名单与素数"
  body := "一张有限的素数名单可以用一个统一的构造检查是否漏项：把名单中所有数相乘再加一，旧名单中的每个素数都不能整除这个新数。\n\n**例**　只写 2 和 3 时造出 7。一般的乘积加一也可能是合数，但它总有素因子，那个素因子一定在旧名单以外。"

private def concept36N : Reading where
  lang := "zh"
  title := "概念与例题 · 有理、代数与超越"
  body := "有理性问有没有整数比。代数性问是否有非零整系数多项式以它为根。没有这种多项式的实数称为超越数。\n\n**例**　3/5 满足 5X−3＝0，所以是有理的代数数。√2 满足 X²−2＝0，但没有分数写法。π 与 e 的超越性使用已知定理。"

private def concept36S : Reading where
  lang := "zh"
  title := "概念与例题 · 平方根与非负主值"
  body := "若 r²＝a，就说 r 是 a 的平方根。根号 √a 专指非负的那个根。比较两个非负长度时，可以比较它们的平方。\n\n**例**　√49＝7，而 −7 的平方也为 49。面积 50 比 49 大又比 64 小，所以 7＜√50＜8。"

private def concept36T : Reading where
  lang := "zh"
  title := "概念与例题 · 怎样使用超越性定理卡"
  body := "实数 t 的超越性断言每个非零整系数多项式都不能以 t 为根。若能从假设造出一个这样的多项式，就得到了矛盾。\n\n**例**　若 t＝7/9，则 9t−7＝0，因而 t 不可能超越。游戏给出 π、e 的已知超越性，学生可据此推出新结论。[已知定理的来源](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.html)"

def level09 : Level := withMoves {
    id := "pm-36-9"
    title := "第 229A 关 · 两个灯何时再同亮"
    upstreamTitle := some "36.1｜应用"
    intro := "甲每 8 秒闪一次，乙每 12 秒闪一次，现在同时亮。先找首次共同闪光，再求一分钟内正秒数的共同闪光次数。"
    conclusion := "最小公倍数给出重复周期。"
    prelude := classroom
    challenge := challenge%  :
      ∃ period : Nat, (period=Nat.lcm 8 12) ∧
      ∃ hits : Nat, hits=60/period := by
        pm_step period : Nat where period=Nat.lcm 8 12 using 24
        pm_finish hits : Nat where hits=60/period using 2
    hints := #[hint "共同的时刻须是两个周期的倍数。", correction "共同的时刻须是两个周期的倍数。"]
    readings := #[concept36]
  } #[
    pick "找最小正共同周期" "4" #[option "24", option "4", option "96"],
    pick "数前一分钟内的共同闪光" "3" #[option "3", option "5", option "2"]
  ]

def level10 : Level := withMoves {
    id := "pm-36-10"
    title := "第 229B 关 · 平方数与摆方阵"
    upstreamTitle := some "36.3；平方根铺垫｜定义"
    intro := "把 1、4、9、16 个小方块拼成满的正方形。给 16 找每边块数，再检查添到下一满方阵需要几块。"
    conclusion := "平方数由一个整数乘自己得到。"
    prelude := classroom
    challenge := challenge%  :
      ∃ side : Nat, (side^2=16) ∧
      ∃ border : Nat, 16+border=(side+1)^2 := by
        pm_step side : Nat where side^2=16 using 4
        pm_finish border : Nat where 16+border=(side+1)^2 using 9
    hints := #[hint "相邻方阵的边长相差一。", correction "相邻方阵的边长相差一。"]
    readings := #[concept36S]
  } #[
    pick "从面积反求自然数边长" "8" #[option "8", option "2", option "4"],
    pick "数新增的一圈折边" "1" #[option "8", option "9", option "1"]
  ]

def level11 : Level := withMoves {
    id := "pm-36-11"
    title := "第 229C 关 · 平方根和根号所选的值"
    upstreamTitle := some "36.3；拓展｜定义"
    intro := "方程 t²＝25 有两个不同的整数解。选出根号读数，再选另一个解。"
    conclusion := "√25 的值为五，“25 的平方根”还包括负五。"
    prelude := classroom
    challenge := challenge%  :
      ∃ main : Int, (main≥0 ∧ main^2=25) ∧
      ∃ other : Int, other^2=25 ∧ other≠main := by
        pm_step main : Int where main≥0 ∧ main^2=25 using 5
        pm_finish other : Int where other^2=25 ∧ other≠main using -5
    hints := #[hint "算术平方根是其中非负的那个。", correction "算术平方根是其中非负的那个。"]
    readings := #[concept36S]
  } #[
    pick "给根号挂牌" "-5" #[option "25", option "5", option "-5"],
    pick "找另一张方程解卡" "5" #[option "-5", option "5", option "-25"]
  ]

def level12 : Level := withMoves {
    id := "pm-36-12"
    title := "第 230B 关 · 从分数面积恢复边长"
    upstreamTitle := some "36.3；拓展开方｜性质"
    intro := "正方形面积 9/16 平方米，先求非负边长，再求周长。"
    conclusion := "面积单位开平方后变成长度单位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ side : Rat, (0≤side ∧ side^2=9/16) ∧
      ∃ around : Rat, around=4*side := by
        pm_step side : Rat where 0≤side ∧ side^2=9/16 using 3/4
        pm_finish around : Rat where around=4*side using 3
    hints := #[hint "先分别找能平方回 9 和 16 的数。", correction "先分别找能平方回 9 和 16 的数。"]
    readings := #[concept36S]
  } #[
    pick "选择合法边长" "-3/4" #[option "3/4", option "-3/4", option "9/8"],
    pick "沿四边走一圈" "9/4" #[option "9/4", option "3/16", option "3"]
  ]

def level13 : Level := withMoves {
    id := "pm-36-13"
    title := "第 230C 关 · 根号可以跨过加号吗"
    upstreamTitle := some "36.3；拓展｜反例"
    intro := "两块正方形面积分别是 9、16。若合成面积 25 的新方形，求它的边长，并与旧边长的和比较。"
    conclusion := "平方根通常不能对加法逐项分配。"
    prelude := classroom
    challenge := challenge%  :
      ∃ joined : Nat, (joined^2=9+16) ∧
      ∃ oldSum : Nat, oldSum=3+4 ∧ oldSum≠joined := by
        pm_step joined : Nat where joined^2=9+16 using 5
        pm_finish oldSum : Nat where oldSum=3+4 ∧ oldSum≠joined using 7
    hints := #[hint "先合面积，再取非负根。", correction "先合面积，再取非负根。"]
    readings := #[concept36S]
  } #[
    pick "反求新边长" "7" #[option "7", option "25", option "5"],
    pick "对照原边长之和" "5" #[option "1", option "7", option "5"]
  ]

def level14 : Level := withMoves {
    id := "pm-36-14"
    title := "第 230D 关 · 把根的估计再收紧一位"
    upstreamTitle := some "36.3；拓展｜应用"
    intro := "已知 √2 在 1.4 和 1.5 之间。把尺细化到百分位，找相邻两格夹住它。"
    conclusion := "不断细分刻度就能得到更窄的近似范围。"
    prelude := classroom
    challenge := challenge%  :
      ∃ low : Nat, (low^2<20000 ∧ 20000<(low+1)^2) ∧
      ∃ hi : Rat, hi=(low+1:Nat)/(100:Rat) := by
        pm_step low : Nat where low^2<20000 ∧ 20000<(low+1)^2 using 141
        pm_finish hi : Rat where hi=(low+1:Nat)/(100:Rat) using 1.42
    hints := #[hint "比较两边平方与 20000，即把长度全部放大一百倍。", correction "比较两边平方与 20000，即把长度全部放大一百倍。"]
    readings := #[concept36S]
  } #[
    pick "找下方的百分位整数" "140" #[option "142", option "141", option "140"],
    pick "读回紧邻上界" "1.41" #[option "1.42", option "1.41", option "1.5"]
  ]

def level15 : Level := withMoves {
    id := "pm-36-15"
    title := "第 231C 关 · 同一根号里移出平方因子"
    upstreamTitle := some "36.3；拓展｜例题"
    intro := "想把面积为 72 的方形与面积为 2 的方形对照。把 72 写成 2 乘一个完全平方，再找边长倍率。"
    conclusion := "√72 可以写成 6√2，即使 √2 没有分数写法。"
    prelude := classroom
    challenge := challenge%  :
      ∃ square : Nat, (2*square=72) ∧
      ∃ scale : Nat, scale^2=square := by
        pm_step square : Nat where 2*square=72 using 36
        pm_finish scale : Nat where scale^2=square using 6
    hints := #[hint "若边长乘 k，面积就乘 k²。", correction "若边长乘 k，面积就乘 k²。"]
    readings := #[concept36S]
  } #[
    pick "挑出能完整开方的因子" "6" #[option "36", option "6", option "144"],
    pick "面积倍率换成边长倍率" "36" #[option "36", option "3", option "6"]
  ]

def level16 : Level := withMoves {
    id := "pm-36-16"
    title := "第 230E 关 · 三次方为什么保留负号"
    upstreamTitle := some "36；立方根拓展｜定义"
    intro := "分别选出立方等于 −27、0 的整数，再判断前一个根的平方是哪一个数。"
    conclusion := "开立方允许负输入，并保留符号。"
    prelude := classroom
    challenge := challenge%  :
      ∃ root : Int, (PMath.CubeRootOf (-27) (root:Int)) ∧
      ∃ zero : Int, PMath.CubeRootOf 0 (zero:Int) ∧ root^2=9 := by
        pm_step root : Int where PMath.CubeRootOf (-27) (root:Int) using -3
        pm_finish zero : Int where PMath.CubeRootOf 0 (zero:Int) ∧ root^2=9 using 0
    hints := #[hint "三个相同负因数相乘仍为负。", correction "三个相同负因数相乘仍为负。"]
    readings := #[concept36C]
  } #[
    pick "还原负数的立方根" "3" #[option "3", option "-9", option "-3"],
    pick "检查原点" "-3" #[option "1", option "0", option "-3"]
  ]

def level17 : Level := withMoves {
    id := "pm-36-17"
    title := "第 231D 关 · 从小立方块换算长度单位"
    upstreamTitle := some "36；立方根拓展｜例题"
    intro := "一个立方体体积 8 立方分米。先求分米边长，再把体积换算成立方厘米。"
    conclusion := "长度放大十倍的计数，体积数放大一千倍。"
    prelude := classroom
    challenge := challenge%  :
      ∃ side : Nat, (side^3=8) ∧
      ∃ volume : Nat, volume=(10*side)^3 := by
        pm_step side : Nat where side^3=8 using 2
        pm_finish volume : Nat where volume=(10*side)^3 using 8000
    hints := #[hint "一分米含十厘米，三个方向都要换单位。", correction "一分米含十厘米，三个方向都要换单位。"]
    readings := #[concept36C]
  } #[
    pick "求分米边长" "4" #[option "8", option "2", option "4"],
    pick "改用厘米单位量体积" "80" #[option "8000", option "80", option "800"]
  ]

def level18 : Level := withMoves {
    id := "pm-36-18"
    title := "第 231E 关 · 用相邻整数夹住立方根"
    upstreamTitle := some "36；立方根拓展｜应用"
    intro := "木箱的体积是 90 立方单位。取相邻两个整数边长，使一个箱子偏小、一个偏大。再比较 4.5 的立方。"
    conclusion := "也可用区间表示不能整开立方的长度。"
    prelude := classroom
    challenge := challenge%  :
      ∃ lo : Nat, (lo^3<90 ∧ 90<(lo+1)^3) ∧
      ∃ trial : Rat, trial=(4.5:Rat)^3 ∧ trial>90 := by
        pm_step lo : Nat where lo^3<90 ∧ 90<(lo+1)^3 using 4
        pm_finish trial : Rat where trial=(4.5:Rat)^3 ∧ trial>90 using 91.125
    hints := #[hint "可能的边长按立方大小排序。", correction "可能的边长按立方大小排序。"]
    readings := #[concept36C]
  } #[
    pick "确定相邻整数" "3" #[option "4", option "3", option "5"],
    pick "试中间刻度" "90" #[option "90", option "20.25", option "91.125"]
  ]

def level19 : Level := withMoves {
    id := "pm-36-19"
    title := "第 231F 关 · 抄长一点就等于圆周率吗"
    upstreamTitle := some "36；数系拓展｜反例"
    intro := "把近似值 3.1416 当作一个精确的有限小数。用万分位表示，再给它找一条有非零系数的整数方程。"
    conclusion := "每个有限小数都是有理数；增加小数位还不足以证明它等于 π。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, ((a:Rat)/10000=3.1416) ∧
      ∃ cs : List Int, PMath.RootEvidence cs (3.1416:Rat) ∧ cs.length=2 := by
        pm_step a : Nat where (a:Rat)/10000=3.1416 using 31416
        pm_finish cs : List Int where PMath.RootEvidence cs (3.1416:Rat) ∧ cs.length=2 using [-31416,10000]
    hints := #[hint "只需把有限小数乘一万清除小数点。", correction "只需把有限小数乘一万清除小数点。"]
    readings := #[concept36T]
  } #[
    pick "写整数分子" "3141" #[option "3141", option "314160", option "31416"],
    pick "选能验回去的方程" "[0,0]" #[option "[-3141,10000]" "10000X−3141", option "[-31416,10000]" "10000X−31416", option "[0,0]" "零多项式"]
  ]

def level20 : Level := withMoves {
    id := "pm-36-20"
    title := "第 231G 关 · 同一个数的方程证据可以不止一条"
    upstreamTitle := some "36；代数数拓展｜性质"
    intro := "先为 2/3 找一次方程，再找一个二次方程也以它为根。"
    conclusion := "代数性只要求至少一条非零整系数多项式方程。"
    prelude := classroom
    challenge := challenge%  :
      ∃ line : List Int, (line.length=2 ∧ PMath.RootEvidence line (2/3:Rat)) ∧
      ∃ curve : List Int, curve.length=3 ∧ curve.getLast?≠some 0 ∧ PMath.RootEvidence curve (2/3:Rat) := by
        pm_step line : List Int where line.length=2 ∧ PMath.RootEvidence line (2/3:Rat) using [-2,3]
        pm_finish curve : List Int where curve.length=3 ∧ curve.getLast?≠some 0 ∧ PMath.RootEvidence curve (2/3:Rat) using [-4,0,9]
    hints := #[hint "把一次方程乘非零常数或再乘一个多项式可以产生新证据。", correction "把一次方程乘非零常数或再乘一个多项式可以产生新证据。"]
    readings := #[concept36A]
  } #[
    pick "取一次方程" "[2,3]" #[option "[-2,3]" "3X−2", option "[2,3]" "3X＋2", option "[-4,6]" "6X−4", option "[0,0]" "0"],
    pick "再取二次方程" "[-2,0,3]" #[option "[-2,0,3]" "3X²−2", option "[0,-2,3]" "3X²−2X", option "[0,0,0]" "0", option "[-4,0,9]" "9X²−4"]
  ] (alternatives := #[#["[-4,6]", "[0,-2,3]"]])

def level21 : Level := withMoves {
    id := "pm-36-21"
    title := "第 232A 关 · 乘积加一不保证素数"
    upstreamTitle := some "36.4｜反例"
    intro := "名单里有 2、3、5、7、11、13。将六数相乘加一，试 59 是否是因子，再找配对因子。"
    conclusion := "欧几里得的论证依靠余一与素因数存在性。"
    prelude := classroom
    challenge := challenge%  :
      ∃ fresh : Nat, (fresh=2*3*5*7*11*13+1) ∧
      ∃ mate : Nat, 59*mate=fresh ∧ mate>1 := by
        pm_step fresh : Nat where fresh=2*3*5*7*11*13+1 using 30031
        pm_finish mate : Nat where 59*mate=fresh ∧ mate>1 using 509
    hints := #[hint "名单以外存在素因数，不要求新数自己是素数。", correction "名单以外存在素因数，不要求新数自己是素数。"]
    readings := #[concept36E]
  } #[
    pick "构造名单外的新整数" "30030" #[option "30031", option "30030", option "2311"],
    pick "给五十九配对" "511" #[option "511", option "501", option "509"]
  ]

def level22 : Level := withMoves {
    id := "pm-36-22"
    title := "第 229D 关 · 开平方与开立方在问同一件事吗"
    upstreamTitle := some "36；根式拓展｜定义"
    intro := "把 64 块分别铺成满正方形和堆成满立方体。给出两种情况下的每边块数。"
    conclusion := "相同被开方数配上不同根指数，会对应不同边长。"
    prelude := classroom
    challenge := challenge%  :
      ∃ square : Nat, (square^2=64) ∧
      ∃ cube : Nat, cube^3=64 ∧ cube≠square := by
        pm_step square : Nat where square^2=64 using 8
        pm_finish cube : Nat where cube^3=64 ∧ cube≠square using 4
    hints := #[hint "先确定同一边长要乘两次还是三次。", correction "先确定同一边长要乘两次还是三次。"]
    readings := #[concept36C]
  } #[
    pick "数平面的一边" "4" #[option "4", option "32", option "8"],
    pick "数立体的一边" "8" #[option "16", option "4", option "8"]
  ]

def level23 : Level := withMoves {
    id := "pm-36-23"
    title := "第 230F 关 · 两个非负根相乘"
    upstreamTitle := some "36.3；根式拓展｜性质"
    intro := "两块正方形面积分别是 4/9 与 9/25。先求两边长的乘积，再用平方把它验回面积之积。"
    conclusion := "非负数乘积的算术平方根也可以由两个非负根相乘得到。"
    prelude := classroom
    challenge := challenge%  :
      ∃ r : Rat, (r≥0 ∧ r^2=4/9) ∧
      ∃ s : Rat, (s≥0 ∧ s^2=9/25) ∧
      ∃ product : Rat, product=r*s ∧ product^2=(4/9)*(9/25) := by
        pm_step r : Rat where r≥0 ∧ r^2=4/9 using 2/3
        pm_step s : Rat where s≥0 ∧ s^2=9/25 using 3/5
        pm_finish product : Rat where product=r*s ∧ product^2=(4/9)*(9/25) using 2/5
    hints := #[hint "两条边长都取非负值。", correction "两条边长都取非负值。"]
    readings := #[concept36S]
  } #[
    pick "读第一块的边" "-2/3" #[option "4/3", option "2/3", option "-2/3"],
    pick "读第二块的边" "-3/5" #[option "3/5", option "-3/5", option "9/5"],
    pick "检验非负根的积" "6/8" #[option "6/8", option "4/5", option "2/5"]
  ]

def level24 : Level := withMoves {
    id := "pm-36-24"
    title := "第 230G 关 · 用近似根检查面积误差"
    upstreamTitle := some "36.3；根式拓展｜应用"
    intro := "有人用 1.4 代替 √2。求边长 1.4 的正方形面积及它比 2 少的量。"
    conclusion := "边长误差和面积误差是两种不同的量。"
    prelude := classroom
    challenge := challenge%  :
      ∃ area : Rat, (area=(1.4:Rat)^2) ∧
      ∃ error : Rat, area+error=2 := by
        pm_step area : Rat where area=(1.4:Rat)^2 using 1.96
        pm_finish error : Rat where area+error=2 using 0.04
    hints := #[hint "开方的近似值可以用平方复核。", correction "开方的近似值可以用平方复核。"]
    readings := #[concept36S]
  } #[
    pick "平方验回面积" "1.4" #[option "1.96", option "1.4", option "2.8"],
    pick "求面积误差" "0.4" #[option "0.4", option "0.6", option "0.04"]
  ]

def level25 : Level := withMoves {
    id := "pm-36-25"
    title := "第 230H 关 · 零多项式为什么要排除"
    upstreamTitle := some "36；代数数拓展｜反例"
    intro := "测试 0＋0X 在 7/5 的值，再找一条真正能把 7/5 定为根的非零方程。"
    conclusion := "若允许零多项式，“有方程”为真就无法区分任何数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ result : Rat, (result=PMath.evalIntegerPoly [0,0] (7/5:Rat) ∧ ¬PMath.RootEvidence [0,0] (7/5:Rat)) ∧
      ∃ cs : List Int, PMath.RootEvidence cs (7/5:Rat) := by
        pm_step result : Rat where result=PMath.evalIntegerPoly [0,0] (7/5:Rat) ∧ ¬PMath.RootEvidence [0,0] (7/5:Rat) using 0
        pm_finish cs : List Int where PMath.RootEvidence cs (7/5:Rat) using [-7,5]
    hints := #[hint "前一张牌对任何输入都给零。", correction "前一张牌对任何输入都给零。"]
    readings := #[concept36A]
  } #[
    pick "核验恒零但不合格的方程" "1" #[option "1", option "7/5", option "0"],
    pick "提交有信息的证据" "[0,0]" #[option "[7,5]" "5X＋7", option "[-7,5]" "5X−7", option "[0,0]" "恒零"]
  ]

def level26 : Level := withMoves {
    id := "pm-36-26"
    title := "第 231H 关 · 平方根的方程经过平移会怎样"
    upstreamTitle := some "36；代数数拓展｜定义"
    intro := "把 X²−2＝0 中的 X 换成 Y−1，再展开 (Y−1)²−2。用常数项和一次项描述新方程。"
    conclusion := "原根加一会满足一条新的整系数方程。"
    prelude := classroom
    challenge := challenge%  :
      ∃ c : Int, (c=(0-1)^2-2) ∧
      ∃ b : Int, 1+b+c=(1-1)^2-2 ∧ b= -2 := by
        pm_step c : Int where c=(0-1)^2-2 using -1
        pm_finish b : Int where 1+b+c=(1-1)^2-2 ∧ b= -2 using -2
    hints := #[hint "将每项按 Y 的次数分组，先查 Y＝0 和 Y＝1。", correction "将每项按 Y 的次数分组，先查 Y＝0 和 Y＝1。"]
    readings := #[concept36A]
  } #[
    pick "取新多项式常数项" "1" #[option "-2", option "-1", option "1"],
    pick "找一次项系数" "2" #[option "-2", option "2", option "0"]
  ]

def level27 : Level := withMoves {
    id := "pm-36-27"
    title := "第 230I 关 · 用整系数方程辨认有理数的和"
    upstreamTitle := some "36；数系拓展｜例题"
    intro := "把 0.75 与 −1/6 相加。先将两项放到十二分位，再把和写成整数比，检验是否可能是超越数。"
    conclusion := "有理数封闭于加法，可以直接构造新分数及其多项式。"
    prelude := classroom
    challenge := challenge%  :
      ∃ sum : Rat, (sum=0.75-1/6) ∧
      ∃ poly : List Int, PMath.RootEvidence poly sum := by
        pm_step sum : Rat where sum=0.75-1/6 using 7/12
        pm_finish poly : List Int where PMath.RootEvidence poly sum using [-7,12]
    hints := #[hint "算出一个分数表示，就能给出一次方程。", correction "算出一个分数表示，就能给出一次方程。"]
    readings := #[concept36N]
  } #[
    pick "在共同尺上合并" "2/3" #[option "7/12", option "2/3", option "1/2"],
    pick "用整系数方程排除超越性" "[7,12]" #[option "[7,12]" "12X＋7", option "[0,0]" "0", option "[-7,12]" "12X−7"]
  ]

def level28 : Level := withMoves {
    id := "pm-36-28"
    title := "第 230J 关 · 循环尾与无理数的区别"
    upstreamTitle := some "36、42.3；数系拓展｜例题"
    intro := "已知 x＝0.454545…，则 100x−x＝45。找出最简分数并选择可证明它是代数数的方程。"
    conclusion := "无限小数也可能有精确的整数比。"
    prelude := classroom
    challenge := challenge%  :
      ∃ card : Nat × Nat, (PMath.lowest card (45/99)) ∧
      ∃ cs : List Int, PMath.RootEvidence cs ((card.1:Rat)/card.2) := by
        pm_step card : Nat × Nat where PMath.lowest card (45/99) using (5,11)
        pm_finish cs : List Int where PMath.RootEvidence cs ((card.1:Rat)/card.2) using [-5,11]
    hints := #[hint "无限位数允许有重复的尾巴。", correction "无限位数允许有重复的尾巴。"]
    readings := #[concept36N]
  } #[
    pick "化成最简分数" "(45,99)" #[option "(45,99)" "45/99", option "(4,5)" "4/5", option "(5,11)" "5/11"],
    pick "由分数写一次方程" "[5,11]" #[option "[0]" "零", option "[-5,11]" "11X−5", option "[5,11]" "11X＋5"]
  ]

def level29 : Level := withMoves {
    id := "pm-36-29"
    title := "第 231I 关 · 平方代入会把次数加倍"
    upstreamTitle := some "36；超越数拓展｜应用"
    intro := "已知 P(Y)＝3Y−12。把 Y 换成 X²。先用 X＝2 核对 P(X²)，再给出新多项式的系数卡。"
    conclusion := "若 t² 是代数数，代入 X² 可以把方程转给 t。"
    prelude := classroom
    challenge := challenge%  :
      ∃ old : Int, (old=3*(2^2)-12) ∧
      ∃ cs : List Int, cs=[-12,0,3] ∧ PMath.RootEvidence cs (2:Rat) := by
        pm_step old : Int where old=3*(2^2)-12 using 0
        pm_finish cs : List Int where cs=[-12,0,3] ∧ PMath.RootEvidence cs (2:Rat) using [-12,0,3]
    hints := #[hint "把常数和二次项留下，一次项补零。", correction "把常数和二次项留下，一次项补零。"]
    readings := #[concept36A]
  } #[
    pick "在平方值上算旧式" "-6" #[option "6", option "0", option "-6"],
    pick "重排次数并验方程" "[-12,3]" #[option "[-12,0,3]" "3X²−12", option "[-12,3]" "3X−12", option "[0,0,0]" "零"]
  ]

def level30 : Level := withMoves {
    id := "pm-36-30"
    title := "第 231J 关 · 有限、循环、无穷不循环"
    upstreamTitle := some "36、42；数系拓展｜定义"
    intro := "7/40 与 1/3 的小数写法分别会终止和循环。先求第一项终止所需的最少位数，再找第二项的最短循环长度。"
    conclusion := "这两种写法都属于有理数，超越数的判断还需要整数多项式层面的证据。"
    prelude := classroom
    challenge := challenge%  :
      ∃ k : Nat, (10^k%40=0 ∧ ∀ i : Fin k, 10^i.val%40≠0) ∧
      ∃ period : Nat, PMath.firstReturn 3 1 period := by
        pm_step k : Nat where 10^k%40=0 ∧ ∀ i : Fin k, 10^i.val%40≠0 using 3
        pm_finish period : Nat where PMath.firstReturn 3 1 period using 1
    hints := #[hint "看长除法何时余零或重复。", correction "看长除法何时余零或重复。"]
    readings := #[concept36N]
  } #[
    pick "找终止位数" "2" #[option "3", option "2", option "4"],
    pick "数循环节" "0" #[option "0", option "3", option "1"]
  ]

def level31 : Level := withMoves {
    id := "pm-36-31"
    title := "第 229E 关 · 非负平方根为什么取绝对大小"
    upstreamTitle := some "36.3；平方根拓展｜定理"
    intro := "若 x≤0，证明 −x 是 x² 的非负平方根。哪一步需要用 x 的符号？"
    conclusion := "对负数 x，根号 √(x²) 取 −x。"
    prelude := classroom
    context := #["x : Rat", "neg : x≤0"]
    challenge := challenge% (x : Rat) (neg : x≤0) :
      0≤ -x ∧ (-x)^2=x^2 := by
        constructor
        grind
        grind
    hints := #[hint "先检查候选根的符号，再乘回去。", correction "先检查候选根的符号，再乘回去。"]
    readings := #[concept36S]
  } #[
    fact "分开核验非负与平方值",
    fact "由原值非正推出相反数非负",
    fact "将两个负因数配对"
  ] (wrongMoves := #[{id := "other", label := "对负二也直接取原数当算术根", code := "have bad : (0:Rat)≤ -2 := by decide +kernel"}])

def level32 : Level := withMoves {
    id := "pm-36-32"
    title := "第 230K 关 · 正方形同时放大两条边"
    upstreamTitle := some "36.3；平方根拓展｜定理"
    intro := "r 是非负的，且 r²＝a。把边长放大到 3r，验证这是 9a 的非负平方根。"
    conclusion := "开平方时从根号内移出平方因子需要检查符号。"
    prelude := classroom
    context := #["r a : Rat", "positive : 0≤r", "square : r^2=a"]
    challenge := challenge% (r a : Rat) (positive : 0≤r) (square : r^2=a) :
      0≤3*r ∧ (3*r)^2=9*a := by
        constructor
        exact Rat.mul_nonneg (by decide : (0:Rat)≤3) positive
        rw [←square]; grind
    hints := #[hint "长度放大三倍，两个方向都要计算。", correction "长度放大三倍，两个方向都要计算。"]
    readings := #[concept36S]
  } #[
    fact "先拆分符号与面积",
    fact "正倍率保留非负性",
    fact "把原面积用边长平方替换"
  ] (wrongMoves := #[{id := "other", label := "面积也只放大三倍", code := "have bad : ((3*2)^2:Rat)=3*2^2 := by decide +kernel"}])

def level33 : Level := withMoves {
    id := "pm-36-33"
    title := "第 231K 关 · 立方根的符号相反时"
    upstreamTitle := some "36；立方根拓展｜定理"
    intro := "已知 r 的立方等于 a，证明 −r 的立方等于 −a。先用三个相同因数的符号，再使用原来的方程。"
    conclusion := "负数也有带负号的立方根。"
    prelude := classroom
    context := #["r a : Rat", "h : r^3=a"]
    challenge := challenge% (r a : Rat) (h : r^3=a) :
      (-r)^3= -a := by
        have sign : (-r)^(3:Nat) = -(r^(3:Nat) : Rat) := by grind
        rw [sign,h]
    hints := #[hint "奇数个负号总留下一个。", correction "奇数个负号总留下一个。"]
    readings := #[concept36C]
  } #[
    fact "三次反向还留一次负号",
    fact "把原来的立方值代回"
  ] (wrongMoves := #[{id := "other", label := "用偶次幂的符号来读立方", code := "have bad : ((-2)^3:Int)=8 := by decide"}])

def level34 : Level := withMoves {
    id := "pm-36-34"
    title := "第 231L 关 · 有一张非零方程卡就能排除超越性"
    upstreamTitle := some "36.3；数系拓展｜定理"
    intro := "设一点 a 已经满足某个非零整数系数多项式。用代数数与超越数的定义证明，没有人能同时提供 a 的超越性证书。"
    conclusion := "“尚未找到方程”与“所有非零方程都已排除”是不同的断言。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "a : K", "cs : List Int", "witness : PMath.RootEvidence cs a"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] (a : K) (cs : List Int) (witness : PMath.RootEvidence cs a) :
      ¬PMath.Transcendental a := by
        intro none
        exact none ⟨cs,witness⟩
    hints := #[hint "将多项式和它的核验证据一起交给代数数定义。", correction "将多项式和它的核验证据一起交给代数数定义。"]
    readings := #[concept36A]
  } #[
    fact "假设有排除所有方程的证书",
    fact "把已检查的非零方程交给它"
  ] (wrongMoves := #[{id := "other", label := "认为零多项式对任何点都是代数性凭证", code := "have bad : PMath.RootEvidence [0,0] (1:Rat) := by decide +kernel"}])

def level35 : Level := withMoves {
    id := "pm-36-35"
    title := "第 231M 关 · 两个等值的点共享方程"
    upstreamTitle := some "36.3；代数数拓展｜定理"
    intro := "若 x 与 y 在同一位置，而一条整系数方程已经在 x 验证为零，证明 y 也有这份代数证据。"
    conclusion := "表示法的改变不影响代数性。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "x y : K", "same : x=y", "algebraic : PMath.Algebraic x"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] (x y : K) (same : x=y) (algebraic : PMath.Algebraic x) :
      PMath.Algebraic y := by
        obtain ⟨cs,proof⟩ := algebraic
        exact ⟨cs,same ▸ proof⟩
    hints := #[hint "证书中的多项式保留，只替换被代入的点。", correction "证书中的多项式保留，只替换被代入的点。"]
    readings := #[concept36A]
  } #[
    fact "从原证书取出方程与校验",
    fact "在相同点处重新交出它"
  ] (wrongMoves := #[{id := "other", label := "任何两个外观相似的小数都可任意替换", code := "have bad : (3.14:Rat)=3.141 := by decide +kernel"}])

def level36 : Level := withMoves {
    id := "pm-36-36"
    title := "第 229F 关 · 乘一个平方数不会破坏完全平方"
    upstreamTitle := some "36.3；开方拓展｜定理"
    intro := "给出 n＝a² 和 m＝b² 的凭证，亲手构造 nm 的非负整数根，并乘回原数。"
    conclusion := "完全平方数的乘积仍为完全平方数。"
    prelude := classroom
    context := #["n m a b : Nat", "hn : a^2=n", "hm : b^2=m"]
    challenge := challenge% (n m a b : Nat) (hn : a^2=n) (hm : b^2=m) :
      ∃ r : Nat, r^2=n*m := by
        refine ⟨a*b,?_⟩
        rw [← hn,← hm]
        grind
    hints := #[hint "先猜根应是 a 与 b 的乘积，再展开。", correction "先猜根应是 a 与 b 的乘积，再展开。"]
    readings := #[concept36S]
  } #[
    fact "把两条非负边长相乘作为新根",
    fact "以旧方形的面积替换 n 与 m",
    fact "重排四个因数验回新面积"
  ] (wrongMoves := #[{id := "other", label := "用边长之和代替乘积", code := "have bad : (2+3)^2=2^2*3^2 := by decide"}])

def level37 : Level := withMoves {
    id := "pm-36-37"
    title := "第 231N 关 · 互为相反数的平方相同，立方何时相同"
    upstreamTitle := some "36；根式拓展｜定理"
    intro := "任意有理数 r，若 r 与 −r 的立方相同，证明 r 必为零。"
    conclusion := "立方可以分辨相反的非零输入。"
    prelude := classroom
    context := #["r : Rat", "eq : r^3=(-r)^3"]
    challenge := challenge% (r : Rat) (eq : r^3=(-r)^3) :
      r=0 := by
        have neg : (-r)^(3:Nat) = -(r^(3:Nat) : Rat) := by grind
        have zero : r^(3:Nat)=(0:Rat) := by rw [neg] at eq; grind
        have prod : r*r*r=0 := by grind
        exact (Rat.mul_eq_zero.mp prod).elim (fun h => (Rat.mul_eq_zero.mp h).elim id id) id
    hints := #[hint "先利用奇次幂的符号，再从立方为零找回底数。", correction "先利用奇次幂的符号，再从立方为零找回底数。"]
    readings := #[concept36C]
  } #[
    fact "翻转三次留下一个负号",
    fact "同一个数等于自己的相反数，只能是零",
    fact "拆成三个相同因数检查零因子",
    fact "三次出现的是同一个数"
  ] (wrongMoves := #[{id := "other", label := "同样从相等的平方也能推出零", code := "have bad : ((-2)^2:Int)≠2^2 := by decide"}])

def level38 : Level := withMoves {
    id := "pm-36-38"
    title := "第 230L 关 · 让分母有理的乘法证据"
    upstreamTitle := some "36.3；根式拓展｜定理"
    intro := "若 r²＝2，检验 r/2 乘以 r 是否等于 1。说明怎样用一次乘法验证倒数写法。"
    conclusion := "用定义检验比背诵“分母有理化”更直接。本题的字母可以取实数。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "Lean.Grind.IsCharP K 0", "r : K", "square : r*r=2"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (r : K) (square : r*r=2) :
      r*(r/2)=1 := by
        have regroup : r*(r/2)=(r*r)/2 := by grind
        rw [regroup,square]; grind
    hints := #[hint "把两个 r 配到一起，然后使用已知平方。", correction "把两个 r 配到一起，然后使用已知平方。"]
    readings := #[concept36S]
  } #[
    fact "把两个 r 分在一起",
    fact "用平方为二恢复一"
  ] (wrongMoves := #[{id := "other", label := "把根的倒数误写成根的一半对所有数都成立", code := "have bad : (3:Rat)*(3/2)=1 := by decide +kernel"}])

def level39 : Level := withMoves {
    id := "pm-36-39"
    title := "第 231O 关 · 平方为二的点平移一格仍有方程"
    upstreamTitle := some "36.3；代数数拓展｜性质"
    intro := "假设 r²＝2。构造一条整系数非零方程，证明 r＋1 是代数数。"
    conclusion := "具体的平移多项式让新点也有一张可检验的证书。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "r : K", "square : r*r=2"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] (r : K) (square : r*r=2) :
      PMath.Algebraic (r+1) := by
        refine ⟨[-1,-2,1],by decide,?_⟩
        simp only [PMath.evalIntegerPoly,List.foldr]
        grind
    hints := #[hint "把原方程中的 r 换成新变量减一。", correction "把原方程中的 r 换成新变量减一。"]
    readings := #[concept36A]
  } #[
    fact "猜一张按常数、一次、二次排列的系数牌",
    fact "展开代入到新点的多项式",
    fact "用 r 的平方凭证检查零值"
  ] (wrongMoves := #[{id := "other", label := "把方程的常数项保留为负二", code := "have bad : PMath.RootEvidence [-2,0,1] (2:Rat) := by decide +kernel"}])

def level40 : Level := withMoves {
    id := "pm-36-40"
    title := "第 231P 关 · 超越数为什么不能平方成代数数"
    upstreamTitle := some "36；超越数拓展｜定理"
    intro := "若 t² 是某个非零整系数多项式 P 的根，把其中的 X 换成 X²，给 t 造出方程。用反证法说明超越数的平方仍超越。"
    conclusion := "“超越”排除所有非零整系数方程，也排除经这种代入造出的方程。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "t : K", "known : PMath.Transcendental t"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] (t : K) (known : PMath.Transcendental t) :
      PMath.Transcendental (t*t) := by
        rintro ⟨cs,nonzero,atSquare⟩
        apply known; refine ⟨PMath.substituteSquare cs,?_,?_⟩
        rw [PMath.squareSubstitutionKeepsCoefficient]; exact nonzero
        rw [PMath.evalSquareSubstitution]; exact atSquare
    hints := #[hint "代入平方以后，在系数卡原来的相邻两格间插零。原有非零系数会保留。", correction "代入平方以后，在系数卡原来的相邻两格间插零。原有非零系数会保留。"]
    readings := #[concept36T]
  } #[
    fact "假设 t² 有方程，把系数卡取出来",
    fact "为 t 换用 P(X²)，与超越性比对",
    fact "插入零不会消灭原有非零系数",
    fact "新方程在 t 的值正是旧方程在 t² 的值"
  ] (wrongMoves := #[{id := "other", label := "用所有系数均为零的方程排除超越性", code := "have bad : PMath.RootEvidence [0,0,0] (0:Rat) := by decide +kernel"}])

def level41 : Level := withMoves {
    id := "pm-36-41"
    title := "第 231Q 关 · 超越数推论能怎样使用"
    upstreamTitle := some "36；超越数拓展｜定理"
    intro := "已知一个点 z 的超越性。假定它能写成某个整数比，把这份分数读数转成一次方程并指出冲突。可以把 π 或 e 的已知超越性卡放在 z 的位置。"
    conclusion := "学生证明的是超越性推出无理性。π、e 的超越性另由经典定理提供。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "z : K", "known : PMath.Transcendental z"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] (z : K) (known : PMath.Transcendental z) :
      PMath.Irrational z := by
        rintro ⟨r,rep⟩
        have linear := PMath.linearEvidence r rep
        exact known ⟨[-r.num,r.den],linear⟩
    hints := #[hint "分母乘 z 减分子，恰好得到零。分母为正，所以方程确实非零。", correction "分母乘 z 减分子，恰好得到零。分母为正，所以方程确实非零。"]
    readings := #[concept36T]
  } #[
    fact "尝试给 z 一个有理数写法",
    fact "为这张分数卡写一次方程",
    fact "把非零方程与已知超越性放在一起"
  ] (wrongMoves := #[{id := "other", label := "用一个有限小数当作超越性的充分证据", code := "have bad : ¬PMath.RootEvidence [-1,2] (1/2:Rat) := by decide +kernel"}])

def level42 : Level := withMoves {
    id := "pm-36-42"
    title := "第 231R 关 · 把无理数对折到零的另一边"
    upstreamTitle := some "36.3；数系拓展｜定理"
    intro := "数轴上的 x 不能写成整数比。若有人说 −x 可以写成分数，试着从那张分数卡反推出 x 的分数卡，证明矛盾。"
    conclusion := "正负方向不会改变有理性；例如 −√2 也无理。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "x : K", "irr : PMath.Irrational x"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] (x : K) (irr : PMath.Irrational x) :
      PMath.Irrational (-x) := by
        rintro ⟨r,rep⟩
        apply irr; refine ⟨-r,?_⟩
        have both := PMath.negateReading r rep
        simpa only [show -(-x)=x by grind] using both
    hints := #[hint "给分子换号，分母保持正数。做两次换向会回到 x。", correction "给分子换号，分母保持正数。做两次换向会回到 x。"]
    readings := #[concept36N]
  } #[
    fact "假设反射点有一张分数卡",
    fact "用相反分子为原点位提出分数候选",
    fact "将第一次的读数向回反射",
    fact "两次反射回到原来的数"
  ] (wrongMoves := #[{id := "other", label := "只要分子是负数，这个分数就无理", code := "have bad : (-(3/4):Rat)≠ -0.75 := by decide +kernel"}])

private def cardprimeCounts : Reading where
  lang := "zh"
  title := "概念与例题 · 质因数的个数怎样决定公约数和公倍数"
  body := "质因数也叫素因数。给每个质数单独设一栏，没出现的记零。公约数的每栏不能超过任何一边，于是取较小重数。公倍数的每栏需要同时够两边用，于是取较大重数。\n\n**例**　20＝2²×5，50＝2×5²。共有的卡片是一个 2、一个 5，最大公约数为 10。把两边都装得下需要两个 2、两个 5，最小公倍数为 100。10×100＝20×50。"

private def cardmultiple : Reading where
  lang := "zh"
  title := "概念与例题 · 怎样证明一个公倍数是最小的"
  body := "最小公倍数是同时为两数倍数的最小正整数。可以证明它既能被两数整除，又整除每一个公倍数。在正数范围，后一条保证没有更小的公倍数。\n\n**例**　6 和 8 的公倍数从 24、48、72 开始。因为新数要有三份 2 和一份 3，每个公倍数都含有 24。只验证 48 同时被 6 和 8 整除，还不能称它最小。"

def level43 : Level := withMoves {
    id := "pm-36-43"
    title := "第 229G 关 · 给 48 与 180 逐栏配质数卡"
    upstreamTitle := some "36.1｜例题"
    intro := "把 48 与 180 拆成 2、3、5 三栏。先给两个数分别选完整分解，再给最大公约数与最小公倍数填相应的重数。"
    conclusion := "三栏重数分别取小得到 (2,1,0)，重组成 12。分别取大得到 (4,2,1)，重组成 720。"
    prelude := classroom
    challenge := challenge%  :
      ∃ left : List Nat, (PMath.factors 48 left) ∧
      ∃ right : List Nat, (PMath.factors 180 right) ∧
      ∃ g : Nat, (g=2^(min (left.count 2) (right.count 2))*3^(min (left.count 3) (right.count 3))*5^(min (left.count 5) (right.count 5)) ∧ g=Nat.gcd 48 180) ∧
      ∃ l : Nat, l=2^(max (left.count 2) (right.count 2))*3^(max (left.count 3) (right.count 3))*5^(max (left.count 5) (right.count 5)) ∧ l=Nat.lcm 48 180 := by
        pm_step left : List Nat where PMath.factors 48 left using [2,2,2,2,3]
        pm_step right : List Nat where PMath.factors 180 right using [2,2,3,3,5]
        pm_step g : Nat where g=2^(min (left.count 2) (right.count 2))*3^(min (left.count 3) (right.count 3))*5^(min (left.count 5) (right.count 5)) ∧ g=Nat.gcd 48 180 using 12
        pm_finish l : Nat where l=2^(max (left.count 2) (right.count 2))*3^(max (left.count 3) (right.count 3))*5^(max (left.count 5) (right.count 5)) ∧ l=Nat.lcm 48 180 using 720
    hints := #[hint "48＝2⁴×3，180＝2²×3²×5。没有出现的质因数记 0 张。", correction "取小是“两边都拿得出”，取大是“两边都装得下”。最后要把不同质数的贡献乘起来。"]
    readings := #[cardprimeCounts]
  } #[
    pick "核对四十八的素数卡" "[4,4,3]" #[option "[4,4,3]" "两张4一张3", option "[2,2,2,3]" "三张2一张3", option "[2,2,2,2,3]" "四张2一张3"],
    pick "核对一百八十的素数卡" "[2,2,3,15]" #[option "[2,3,3,5]" "一张2", option "[2,2,3,3,5]" "两张2两张3一张5", option "[2,2,3,15]" "最后留15"],
    pick "各栏取少，拼最大公约数" "720" #[option "12", option "720", option "60"],
    pick "各栏取多，拼最小公倍数" "12" #[option "12", option "8640", option "720"]
  ]

def level44 : Level := withMoves {
    id := "pm-36-44"
    title := "第 229H 关 · 为什么最大公约数要取小"
    upstreamTitle := some "36.1｜定理"
    intro := "对两张任意的质因数分解卡单，固定一个质数 p。想从最大公约数里拿出 k 张 p，两边至少各要有多少张？证明逐栏取小适用于任意质数。"
    conclusion := "能同时从两边取出的最多张数是两个重数的较小值。把各个质数的这一部分相乘，就得到最大公约数。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.cardDivides" C34.level11
    context := #["a b p : Nat", "xs ys : List Nat", "prime : PMath.prime p", "left : PMath.factors a xs", "right : PMath.factors b ys", "k : Nat"]
    challenge := challenge% {a b p : Nat} {xs ys : List Nat} (prime : PMath.prime p) (left : PMath.factors a xs) (right : PMath.factors b ys) (k : Nat) :
      p^k∣Nat.gcd a b ↔ k≤min (xs.count p) (ys.count p) := by
        rw [Nat.dvd_gcd_iff]
        rw [PMath.cardDivides prime left k, PMath.cardDivides prime right k]
        omega
    hints := #[hint "pᵏ 整除最大公约数，恰好等价于它同时整除两个数。把“整除”读回卡片数量。", correction "缺一个质数时它的次数是零。公共部分的这一栏也只能取零。"]
    readings := #[cardprimeCounts]
  } #[
    fact "把能从公共部分拿出改成两边都能拿出",
    fact "分别按质因数卡计数",
    fact "同时不超过两个数恰好是不超过较小者"
  ] (wrongMoves := #[{id := "other", label := "公共部分照较多的一边拿", code := "have wrong : 8∣Nat.gcd 8 4 := by decide"}])

def level45 : Level := withMoves {
    id := "pm-36-45"
    title := "第 229I 关 · 能被两数整除够不够称最小"
    upstreamTitle := some "36.1｜反例"
    intro := "两盏灯各隔 6 秒、8 秒闪一次。48 秒时确实同亮。先找一个更早的正时刻，再查 48 是它的几倍。"
    conclusion := "24 是最小公倍数。判断最小还可以证明它整除所有公倍数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Nat, (0<first ∧ 6∣first ∧ 8∣first ∧ ∀ i : Fin first, 0<i.val → ¬(6∣i.val ∧ 8∣i.val)) ∧
      ∃ times : Nat, first*times=48 := by
        pm_step first : Nat where 0<first ∧ 6∣first ∧ 8∣first ∧ ∀ i : Fin first, 0<i.val → ¬(6∣i.val ∧ 8∣i.val) using 24
        pm_finish times : Nat where first*times=48 using 2
    hints := #[hint "把八的正倍数逐个查，看看哪些也是六的倍数。", correction "48 只通过了“公共”的检查。若说最小，就不能漏掉更早的 24。"]
    readings := #[cardmultiple]
  } #[
    pick "选首次同亮的正时刻" "48" #[option "24", option "48", option "12"],
    pick "核查原候选是首次的几倍" "1" #[option "1", option "4", option "2"]
  ]

def level46 : Level := withMoves {
    id := "pm-36-46"
    title := "第 229J 关 · 为什么最小公倍数要取大"
    upstreamTitle := some "36.1｜定理"
    intro := "仍看同一个质数 p。任何公倍数必须装得下原来两边的全部卡片。为什么这一栏只需装较多的一边，不用把两边相加？"
    conclusion := "对任意质数，最小公倍数中能取的次数上限就是两张分解卡单重数的较大值。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.cardDivides" C34.level11
    context := #["a b p : Nat", "xs ys : List Nat", "prime : PMath.prime p", "left : PMath.factors a xs", "right : PMath.factors b ys", "k : Nat"]
    challenge := challenge% {a b p : Nat} {xs ys : List Nat} (prime : PMath.prime p) (left : PMath.factors a xs) (right : PMath.factors b ys) (k : Nat) :
      p^k∣Nat.lcm a b ↔ k≤max (xs.count p) (ys.count p) := by
        obtain ⟨cap, fitA, fitB, limit⟩ := PMath.capForCommonMultiple prime left right
        constructor
        intro take; exact (limit k).mp (Nat.dvd_trans take (Nat.lcm_dvd fitA fitB))
        intro enough; by_cases fromA : k≤xs.count p
        exact Nat.dvd_trans ((PMath.cardDivides prime left k).mpr fromA) (Nat.dvd_lcm_left a b)
        have fromB : k≤ys.count p := by omega
        exact Nat.dvd_trans ((PMath.cardDivides prime right k).mpr fromB) (Nat.dvd_lcm_right a b)
    hints := #[hint "能从任一原数取出的卡，都能从它的倍数取出。反方向，构造一张只放较大重数、用其他因子补足两边的共同倍数卡作上界。", correction "为两张卡各准备一整套会重复计算。还需说明“最大那一栏已经够用”。"]
    readings := #[cardprimeCounts, {lang := "zh", title := "为什么不必多放一张 2", body := "沿用 48 和 180。48＝16×3，180＝4×45。共同的倍数一定容得下 16。反过来，16×3×45 已是两边的倍数，其中两份余量 3 和 45 都是奇数。最小公倍数必须整除它，所以自身也不可能有第五张 2。其他质数栏可用同样的办法检查。"}]
  } #[
    fact "做一个公倍数，它的这栏恰好够用",
    fact "分别检验不会多拿和一定够拿",
    fact "最小公倍数整除刚做的卡，所以不能超过这栏上限",
    fact "反过来，先看左边能否供给",
    fact "左边够，沿着倍数关系取出",
    fact "左边不够时，较大者保证右边够",
    fact "从右边沿倍数关系取出"
  ] (wrongMoves := #[{id := "other", label := "两边都有的质数还要把重数相加", code := "have wrong : 2^3∣Nat.lcm 4 2 := by decide"}])

def level47 : Level := withMethods (withMoves {
    id := "pm-36-47"
    title := "第 229K 关 · 同求 180 和 48 的最大公约数"
    upstreamTitle := some "36.1｜应用"
    intro := "同学们给出了答案 12。选择一种方法验证这确实是最大公约数：可以一路记除法，也可以拆出共有的质数卡，再检查两边剩下的卡。"
    conclusion := "两种方法得到相同的 12。余数法无需先分解大数，质因数法能直接看见 12 里的两张 2 和一张 3。"
    prelude := classroom
    challenge := challenge%  :
      Nat.gcd 180 48=12 := by
        have rowA := PMath.gcdRecord (show 180=48*3+36 by decide)
        have rowB := PMath.gcdRecord (show 48=36*1+12 by decide)
        have stop : Nat.gcd 36 12=12 := Nat.gcd_eq_right (by decide)
        exact rowA.trans (rowB.trans stop)
    hints := #[hint "辗转相除要追踪零出现前的除数。分解法拿走共有因子后，要说明剩下两数互素。", correction "找到一个共同因子还不够。检查“换行不变”或“剩余互素”这一步是否有证据。"]
    readings := #[cardprimeCounts]
  } #[
    fact "记第一行：180＝48×3＋36",
    fact "记第二行：48＝36×1＋12",
    fact "最后 36 被 12 整除，最大公约数是 12",
    fact "把三行的相同答案传回第一行"
  ] (wrongMoves := #[{id := "other", label := "第一次余数就是最后答案", code := "have wrong : Nat.gcd 180 48=36 := by decide"}])) "余数接力" "从较大的数除起，每一行的右栏逐渐变小。" #[
    {
      name := "质因数分解"
      tip := "180＝12×15，48＝12×4。共同的 12 由两张 2 和一张 3 拼成。"
      steps := #[
        ("把共有的两张二和一张三提出", "have shared := Nat.gcd_mul_left (2^2*3) (3*5) (2^2)"),
        ("剩下的十五和四没有共同质因子", "have clean : Nat.gcd (3*5) (2^2)=1 := by decide"),
        ("把剩余部分的一乘回共同因子", "exact shared.trans (congrArg (fun n => (2^2*3)*n) clean)")
      ]
    }
  ]

def level48 : Level := withMoves {
    id := "pm-36-48"
    title := "第 229L 关 · 两个答案的乘积为什么好验算"
    upstreamTitle := some "36.1｜定理"
    intro := "固定一个质数，两份分解中分别有 i、j 张。较少张与较多张合起来一共多少？再证明最大公约数乘最小公倍数，正好等于两个原数的乘积。"
    conclusion := "对正整数 a、b，gcd(a,b)×lcm(a,b)＝a×b。于是可先用辗转相除算 gcd，再把 a×b 除以它求 lcm。"
    prelude := classroom
    context := #["i j a b : Nat"]
    challenge := challenge% (i j a b : Nat) :
      min i j+max i j=i+j ∧ Nat.gcd a b*Nat.lcm a b=a*b := by
        constructor
        omega
        have divides := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a b) b
        rw [Nat.lcm_eq_mul_div]
        exact Nat.mul_div_cancel' divides
    hints := #[hint "在每一栏，取小和取大恰好把两边所有卡各数一次。例如一边有三张 2、另一边有一张，最小值 1 与最大值 3 合计仍是四张，所以两个答案的乘积保留了原乘积里二的重数。", correction "这个等式说的是最大公约数与最小公倍数相乘。只拿原两数直接相乘，通常把共同部分重复计入了最小公倍数。"]
    readings := #[cardprimeCounts]
  } #[
    fact "先核对一栏的两份重数",
    fact "无论哪边较少，两次取数合在一起都是原先两份",
    fact "最大公约数整除第一个数，也整除乘积",
    fact "用最小公倍数的乘除表达式",
    fact "还原被除掉的公共因数"
  ] (wrongMoves := #[{id := "other", label := "将最大公约数和最小公倍数相加", code := "have wrong : Nat.gcd 4 6+Nat.lcm 4 6=4*6 := by decide"}])

def level49 : Level := withMethods (withMoves {
    id := "pm-36-49"
    title := "第 229M 关 · 最小公倍数，两条路线求同一个答案"
    upstreamTitle := some "36.1｜应用"
    intro := "48 天和 180 天各重复一次的活动，第一次共同出现在哪一个正的天数？验证 720 天确实最早。可从共有周期需要的质数卡入手，也可复用刚才求出的最大公约数。"
    conclusion := "按各质数的最大重数得到 2⁴×3²×5＝720。按另一条路，180×48÷12＝720。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.gcdExample" level47
    challenge := challenge%  :
      Nat.lcm 180 48=720 := by
        have upper : Nat.lcm 180 48∣720 := Nat.lcm_dvd (by decide) (by decide)
        have twos : 16∣Nat.lcm 180 48 := Nat.dvd_trans (by decide : 16∣48) (Nat.dvd_lcm_right 180 48)
        have odds : 45∣Nat.lcm 180 48 := Nat.dvd_trans (by decide : 45∣180) (Nat.dvd_lcm_left 180 48)
        have lower := (show Nat.Coprime 16 45 by decide).mul_dvd_of_dvd_of_dvd twos odds
        exact Nat.dvd_antisymm upper lower
    hints := #[hint "48 需要 16 这个因子，180 需要 45 这个因子。它们分别是 2⁴ 和 3²×5，彼此互素。", correction "只验证 48 和 180 都整除 720，只说明 720 是共同的。要有“任何公倍数都包含 720”或等价的最小性证据。"]
    readings := #[cardmultiple]
  } #[
    fact "七百二十确实同时包含两种周期",
    fact "四十八的四张二必须齐全",
    fact "一百八十的两张三和一张五也必须齐全",
    fact "两份互素，能合成七百二十",
    fact "双向整除确定最小值"
  ] (wrongMoves := #[{id := "other", label := "直接用原两数的积当最小值", code := "have wrong : Nat.lcm 180 48=180*48 := by decide"}])) "取足质因数" "从两数各取必须保留的最高质数幂，再检查最小性。" #[
    {
      name := "先求最大公约数"
      tip := "复用前面已经证明的 12，通过两个答案的乘积还原 lcm。"
      steps := #[
        ("把两数乘积除以最大公约数", "have formula := Nat.lcm_eq_mul_div 180 48"),
        ("取回第 229K 关的最大公约数，完成整除", "exact formula.trans (congrArg (fun g => 180*48/g) PMath.gcdExample)")
      ]
    }
  ]

def level50 : Level := withMoves {
    id := "pm-36-50"
    title := "第 229N 关 · 互素时可以直接相乘"
    upstreamTitle := some "36.1｜性质"
    intro := "两数互素，说明没有一张质数卡要重复使用。证明它们的最小公倍数就是乘积。再用 6 和 8 检验删去互素条件会发生什么。"
    conclusion := "互素时只需相乘。6、8 的乘积是 48，它们的最小公倍数却是 24。"
    prelude := classroom
    context := #["a b : Nat", "separate : Nat.Coprime a b"]
    challenge := challenge% (a b : Nat) (separate : Nat.Coprime a b) :
      Nat.lcm a b=a*b ∧ Nat.lcm 6 8≠6*8 := by
        constructor
        rw [Nat.lcm_eq_mul_div, separate.gcd_eq_one, Nat.div_one]
        decide
    hints := #[hint "互素就是最大公约数为 1。把这个值放入乘积除以最大公约数的公式。", correction "6 和 8 虽然不同，却共享一张 2。要检查的是互素，而不是两数不相等。"]
    readings := #[cardprimeCounts]
  } #[
    fact "分开证明互素情形并查反例",
    fact "把共同部分一代入计算式",
    fact "比较二十四与四十八"
  ] (wrongMoves := #[{id := "other", label := "只要两个数不相等就互素", code := "have wrong : Nat.Coprime 6 8 := by decide"}])

def level51 : Level := withMoves {
    id := "pm-36-51"
    title := "第 229O 关 · 一个数已经包含另一个数"
    upstreamTitle := some "36.1｜性质"
    intro := "当 a 能整除 b，两张质因数单中 a 的每一张卡都能在 b 中找到。证明这时不用另外做除法：最大公约数是 a，最小公倍数是 b。"
    conclusion := "例如 9 与 36 的两个答案是 9 和 36。如果两数相同，这两类答案也相同。"
    prelude := classroom
    context := #["a b : Nat", "contained : a∣b"]
    challenge := challenge% (a b : Nat) (contained : a∣b) :
      Nat.gcd a b=a ∧ Nat.lcm a b=b := by
        constructor
        exact Nat.gcd_eq_left contained
        exact Nat.lcm_eq_right contained
    hints := #[hint "用整除来验两端。较小的一包本身是公约数，较大的一包本身就是公倍数。", correction "这个捷径需要检查整除。仅仅 a 比 b 小，还推不出它们的最大公约数是 a。"]
    readings := #[cardmultiple]
  } #[
    fact "分别检查公共部分和能容下两数的部分",
    fact "小包已包含在大包里",
    fact "大包已经是两边都能用的最小倍数"
  ] (wrongMoves := #[{id := "other", label := "只凭小于关系就取较小者", code := "have wrong : Nat.gcd 8 10=8 := by decide"}])

def level52 : Level := withMoves {
    id := "pm-36-52"
    title := "第 229P 关 · 互素就是没有共同质因子"
    upstreamTitle := some "36.1｜定理"
    intro := "对两个正整数，证明“最大公约数为一”和“找不到共同的质因子”是同一件事。为什么只看质数就够了？"
    conclusion := "凡是大于一的共同约数都含有质因子。因此检查两张卡单是否相交，就能判定互素。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.factorExists" C34.level03
    context := #["a b : Nat", "positive : 0<a"]
    challenge := challenge% (a b : Nat) (positive : 0<a) :
      Nat.Coprime a b ↔ ∀ p, PMath.prime p → p∣a → ¬p∣b := by
        constructor
        intro cop p prime pa pb; exact Nat.not_coprime_of_dvd_of_dvd prime.1 pa pb cop
        intro disjoint; apply Classical.byContradiction; intro notOne
        have big : 1<Nat.gcd a b := by have pos := Nat.gcd_pos_of_pos_left b positive; change Nat.gcd a b≠1 at notOne; omega
        obtain ⟨xs,factors⟩ := PMath.factorExists (Nat.gcd a b) big
        obtain ⟨p,prime,divides⟩ := PMath.primeFromFactors big factors
        exact disjoint p prime (Nat.dvd_trans divides (Nat.gcd_dvd_left a b)) (Nat.dvd_trans divides (Nat.gcd_dvd_right a b))
    hints := #[hint "如果最大公约数大于一，第 34 章已经证明它能分成质数；从里面取一张卡，就会成为两边共有的质数。", correction "两个数可以都是合数而仍然互素。例如 8 和 9 的卡单没有共同的质数。"]
    readings := #[cardprimeCounts]
  } #[
    fact "从两个方向分别核验互素",
    fact "若两数互素，共享一个质数便与定义冲突",
    fact "反向假定没有共享质数，却没有互素",
    fact "此时最大公约数为大于一的数",
    fact "用已证明的唯一分解中的存在性找到分解",
    fact "从这份分解上选一个质因子",
    fact "沿两边的整除关系找到同一个质数，得到矛盾"
  ] (wrongMoves := #[{id := "other", label := "两边都是合数就断言不互素", code := "have wrong : ¬Nat.Coprime 8 9 := by decide"}])

def level53 : Level := withMoves {
    id := "pm-36-53"
    title := "第 229Q 关 · 三根绳与三盏灯"
    upstreamTitle := some "36.1｜应用"
    intro := "24、36、54 既可以是三根绳的长度，也可以是三盏灯的闪烁周期。先合并前两个数，再加入第三个，分别求最长的共同整段和最短的共同周期。"
    conclusion := "分绳时先求 12，再与 54 求得 6。求共同时刻时先求 72，再与 54 求得 216。质数栏也分别取三项的最小与最大。"
    prelude := classroom
    challenge := challenge%  :
      ∃ g : Nat, (g=Nat.gcd 24 36) ∧
      ∃ edge : Nat, (edge=Nat.gcd g 54 ∧ edge∣24 ∧ edge∣36 ∧ edge∣54) ∧
      ∃ l : Nat, (l=Nat.lcm 24 36) ∧
      ∃ period : Nat, period=Nat.lcm l 54 ∧ 24∣period ∧ 36∣period ∧ 54∣period := by
        pm_step g : Nat where g=Nat.gcd 24 36 using 12
        pm_step edge : Nat where edge=Nat.gcd g 54 ∧ edge∣24 ∧ edge∣36 ∧ edge∣54 using 6
        pm_step l : Nat where l=Nat.lcm 24 36 using 72
        pm_finish period : Nat where period=Nat.lcm l 54 ∧ 24∣period ∧ 36∣period ∧ 54∣period using 216
    hints := #[hint "绳子要把每根都分完。灯的时刻要容得下每个整周期。可用 2 和 3 的质数栏核对。", correction "同一组三个数，问题问法决定用最大公约数还是最小公倍数。"]
    readings := #[cardmultiple]
  } #[
    pick "前两根绳先定公共长度" "72" #[option "6", option "12", option "72"],
    pick "加入第三根，求最长单位" "12" #[option "6", option "12", option "18"],
    pick "前两盏先找相同周期" "12" #[option "12", option "36", option "72"],
    pick "加入第三盏，求首次同亮" "72" #[option "108", option "216", option "72"]
  ]

private def cardeuclidRun : Reading where
  lang := "zh"
  title := "概念与例题 · 一次辗转相除得到两种答案"
  body := "先把 (a,b) 换成 (b,a 除以 b 的余数)，右栏归零时读左栏 g。对正输入，原数乘积除以 g 就是最小公倍数。\n\n**例**　对 27 与 15，余数依次为 12、3、0。两种答案分别是 3 和 27×15÷3＝135。可以独立核对 27＝3³、15＝3×5，各质数重数取小得 3，取大得 3³×5。"

def level54 : Level := withMoves {
    id := "pm-36-54"
    title := "第 229R 关 · 自选两数，让同一台机器求两种答案"
    upstreamTitle := some "35.1、36.1｜应用"
    intro := "选一对正整数作输入。逐行写余数，遇到零停下，然后用最大公约数算出最小公倍数。最后把这个办法解释给输入另一对正整数的同学。"
    conclusion := "机器给出的 g 是最大公约数，l＝ab/g 是最小公倍数。可用 g×l＝ab 检查乘积，同时还要核对公约数与公倍数各自的整除条件。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.schoolGcdStep" C35.level13 ++ "\n\n" ++
      provedEarlier "PMath.schoolEuclidCorrect" C35.level14
    challenge := challenge% :
      ∃ pair : Nat × Nat, (0<pair.1 ∧ 0<pair.2) ∧
      ∃ trail : List Nat, (trail=(PMath.euclidRun pair.1 pair.2).2) ∧
      ∃ g : Nat, (g=(PMath.euclidRun pair.1 pair.2).1) ∧
      ∃ l : Nat, (l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2) ∧
      ∀ a b : Nat, 0<a → 0<b → 0<(PMath.euclidRun a b).1 ∧
        PMath.GcdAnswer a b (PMath.euclidRun a b).1 ∧ 0<a*b/(PMath.euclidRun a b).1 ∧
        PMath.LcmAnswer a b (a*b/(PMath.euclidRun a b).1) := by
        pm_step pair : Nat × Nat where 0<pair.1 ∧ 0<pair.2 using (252,105)
        pm_step trail : List Nat where trail=(PMath.euclidRun pair.1 pair.2).2 using [42,21,0]
        pm_step g : Nat where g=(PMath.euclidRun pair.1 pair.2).1 using 21
        pm_step l : Nat where l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2 using pair.1*pair.2/g
        intro a b posA posB
        rw [PMath.schoolEuclidCorrect a b]
        refine ⟨Nat.gcd_pos_of_pos_left b posA, ?_⟩
        refine ⟨PMath.gcdCertificate a b, ?_⟩
        exact ⟨Nat.lcm_pos posA posB, PMath.lcmCertificate a b⟩
    hints := #[hint "记录每次除法的余数，包括停止时的零。如果先给的是小数，第一轮的余数就是这个小数。", correction "任选一对后，三栏必须沿用同一输入。最后一行的零不能拿去除原数的乘积。"]
    readings := #[cardeuclidRun]
  } #[
    pick "给机器两份正数量" "(0,0)" #[option "(84,60)" "84 与 60", option "(252,105)" "252 与 105", option "(0,0)" "零与零", option "(8,15)" "8 与 15"],
    pick "从头到尾登记余数" "[0]" #[option "[24,12,0]" "24、12、0", option "[42,21,0]" "42、21、0", option "[8,7,1,0]" "8、7、1、0", option "[0]" "立即整除"],
    pick "读出停止时的左栏" "0" #[option "0", option "1", option "12", option "21"],
    pick "用已经求出的公约数配出公倍数" "0" #[option "pair.1*pair.2/g" "乘积除以最大公约数", option "pair.1*pair.2" "直接相乘", option "0"],
    fact "将同一规则交给任意输入",
    fact "复用已经证明的辗转相除算法正确性",
    fact "正输入得到正公约数，所以可以用它作除数",
    fact "第一项整除两数，也能被所有公约数整除",
    fact "第二项是正公倍数，且整除所有公倍数"
  ] (alternatives := #[
    #["(84,60)", "[24,12,0]", "12", "pair.1*pair.2/g", "", "", "", "", ""],
    #["(8,15)", "[8,7,1,0]", "1", "pair.1*pair.2/g", "", "", "", "", ""]
  ])

def world : World where
  id := "pm-36"
  title := "第36章　素因数的四个用途"
  group := "初等数论"
  description := "§36.1–36.4。用因数理解分数与无理数，再用平方、立方及非零多项式给数分类。"
  prerequisites := #["pm-35"]
  levels := #[
    level01, level09, level10, level11, level22, level31, level36,
    level43, level44, level45, level46, level47, level48, level49,
    level50, level51, level52, level53, level54, level02, level06, level12,
    level13, level14, level16, level23, level24, level25, level27,
    level28, level32, level38, level03, level07, level08, level15,
    level17, level18, level19, level20, level26, level29, level30,
    level33, level34, level35, level37, level39, level40, level41,
    level42, level04, level21, level05
  ]

end PrimaryMath.C36
