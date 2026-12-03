import Game.Support

/-! 第13章　同一个分数的不同写法 · §13.1–13.6。细分、合并，再用同分母或交叉乘积验证。 -/

namespace PrimaryMath.C13
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-13-1"
    title := "第 101 关 · 每一份再细分"
    upstreamTitle := some "13.1–13.3"
    intro := "把每个五分之一再分成 3 小份，原来的 2/5 现在占几小份？"
    conclusion := "2/5＝6/15。细分使总长度保持不变。"
    prelude := classroom
    challenge := challenge% :
      ∃ fine : Nat, (fine=5*3) ∧
      ∃ colored : Nat, colored=2*3 ∧ (colored:Rat)/fine=2/5 := by
        pm_step fine : Nat where fine=5*3 using 15
        pm_finish colored : Nat where colored=2*3 ∧ (colored:Rat)/fine=2/5 using 2*3
    hints := #[hint "分子和分母同时乘 3。", correction "分子和分母同时乘 3。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "把一半纸条细分为四分之二，纸条端点没有移动。分子与分母同乘一个正整数，就只细化刻度；逆向合并叫约分。"}
    ]
  } #[
    pick "重数一整个单位的小份数" "8" #[option "5", option "15", option "8"],
    pick "重数原来两份的长度" "2+3" #[option "2*3" "两份各切三小份", option "2+3" "把两数相加", option "fine" "涂满整个单位"]
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-13-2"
    title := "第 102 关 · 把十分位换成百分位"
    upstreamTitle := some "13.2"
    intro := "0.4 写成整数个百分之一，共有几个？"
    conclusion := "0.40 和 0.4 是数轴上同一点。"
    prelude := classroom
    challenge := challenge% :
      ∃ factor : Nat, (10*factor=100) ∧
      ∃ pieces : Nat, pieces=4*factor ∧ (pieces:Rat)/100=0.4 := by
        pm_step factor : Nat where 10*factor=100 using 10
        pm_finish pieces : Nat where pieces=4*factor ∧ (pieces:Rat)/100=0.4 using 40
    hints := #[hint "十分之一细分成十个百分之一。", correction "十分之一细分成十个百分之一。"]
  } #[
    pick "确定刻度细分的倍数" "100" #[option "10", option "100", option "1"],
    pick "换刻度后给同一点挂牌" "4" #[option "4", option "400", option "40"]
  ]
  (previous := some "refine ⟨40, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-13-3"
    title := "第 103 关 · 补上等值分数的分子"
    upstreamTitle := some "13.4–13.5"
    intro := "4/7＝□/21。填分子。"
    conclusion := "4×21＝7×12。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (7*scale=21) ∧
      ∃ top : Nat, top=4*scale ∧ (top:Rat)/21=4/7 := by
        pm_step scale : Nat where 7*scale=21 using 3
        pm_finish top : Nat where top=4*scale ∧ (top:Rat)/21=4/7 using 12
    hints := #[hint "同分母，或让交叉乘积相等。", correction "同分母，或让交叉乘积相等。"]
  } #[
    pick "先找分母放大的倍数" "14" #[option "14", option "7", option "3"],
    pick "用相同倍数放大分子" "18" #[option "4", option "12", option "18"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-13-4"
    title := "第 104 关 · 做一把七十分之一的尺"
    upstreamTitle := some "13.6"
    intro := "比较 5/7 和 7/10。取 70 作分母时，较大的分子是几？"
    conclusion := "共同的单位让不同分母的分数可比。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, (first*7=5*70) ∧
      ∃ second : Nat, (second*10=7*70) ∧
      ∃ larger : Nat, larger=max first second := by
        pm_step first : Nat where first*7=5*70 using 50
        pm_step second : Nat where second*10=7*70 using 49
        pm_finish larger : Nat where larger=max first second using 50
    hints := #[hint "两数分别变成 50/70 和 49/70。", correction "两数分别变成 50/70 和 49/70。"]
  } #[
    pick "标出七分之五的位置" "35" #[option "49", option "50", option "35"],
    pick "标出十分之七的位置" "50" #[option "49", option "50", option "70"],
    pick "选数轴上靠右的坐标" "49" #[option "49", option "1", option "50"]
  ]
  (previous := some "refine ⟨50, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-13-5"
    title := "第 105 关 · 给错误的扩分找反例"
    upstreamTitle := some "13.1"
    intro := "同伴给 2/3 的上下各加 1 得 3/4。把两个数都换成十二分之几，分子相差几？"
    conclusion := "8/12 与 9/12 不等。"
    prelude := classroom
    challenge := challenge% :
      ∃ oldMark : Nat, (oldMark*3=2*12) ∧
      ∃ newMark : Nat, (newMark*4=3*12) ∧
      ∃ difference : Nat, oldMark+difference=newMark ∧ 0<difference := by
        pm_step oldMark : Nat where oldMark*3=2*12 using 8
        pm_step newMark : Nat where newMark*4=3*12 using 9
        pm_finish difference : Nat where oldMark+difference=newMark ∧ 0<difference using 1
    hints := #[hint "同加一个数和同乘一个数有不同效果。", correction "同加一个数和同乘一个数有不同效果。"]
  } #[
    pick "给原来的三分之二标位置" "6" #[option "8", option "6", option "9"],
    pick "给上下同加一后的数标位置" "8" #[option "8", option "12", option "9"],
    pick "指出两点相差多少小格" "0" #[option "2", option "1", option "0"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-13-6"
    title := "第 106 关 · 约分凭什么保留同一点"
    upstreamTitle := some "13.1、13.5"
    intro := "分子和分母同时乘 k。用交叉乘积验证两条刻度线对应同一点，原分母和 k 均为正。"
    conclusion := "每一份细分为 k 份，端点不动；代数上的交叉乘积也相等。"
    prelude := classroom
    context := #["a b k : Nat", "hb : 0<b", "hk : 0<k"]
    challenge := challenge% (a b k : Nat) (hb : 0<b) (hk : 0<k) :
      b*k>0 ∧ a*(b*k)=(a*k)*b := by
        constructor
        exact Nat.mul_pos hb hk
        ac_rfl
    hints := #[hint "把左右两边的三个因数都排成同一顺序。", correction "位置保持还有一个条件：分子也要按同一倍数细分。"]
  } #[
    fact "既要合法分母也要相同位置",
    fact "正数分母细分后仍为正",
    fact "把三因子重排成同一个乘积"
  ] (wrongMoves := #[{id := "other", label := "只扩大分母", code := "have onlyOne : a*b=(a*k)*b := by omega"}])

def level07 : Level := withMoves {
    id := "pm-13-7"
    title := "第 103A 关 · 扩分与约分为什么互为逆操作"
    upstreamTitle := some "13.1–13.3"
    intro := "点 x 原先在每单位 q 格的尺上。把每一小格细分 k 份，k 为正。证明“旧尺读 p 格”和“新尺读 p×k 格”等价，两个方向都要说明。"
    conclusion := "正倍扩分和逆向约分都保持数轴位置。这条证明也覆盖分子为零的情形。"
    prelude := classroom
    context := #["p q k : Nat", "x : Rat", "hq : 0<q", "hk : 0<k"]
    challenge := challenge% (p q k : Nat) (x : Rat) (hq : 0<q) (hk : 0<k) :
      PMath.Mark p q x ↔ PMath.Mark (p*k) (q*k) x := by
        constructor
        intro old
        exact ⟨Nat.mul_pos hq hk, PMath.moreTicks old k⟩
        intro fine
        have same : (x*(q : Rat))*(k : Rat)=(p : Rat)*(k : Rat) := by simpa only [Rat.natCast_mul, ← Rat.mul_assoc] using fine.2
        have cancel := congrArg (fun z : Rat => z/k) same
        exact ⟨hq, by simpa only [Rat.mul_div_cancel (PMath.nonzeroScale hk)] using cancel⟩
    hints := #[hint "向细尺走，格数和分母同时乘 k。回粗尺时，把两边的格数同时除以这个非零数。", correction "只改变分母会移动点。若 k 为零，也无法把细分后的结果约回去。"]
  } #[
    fact "分别验证细分和合并",
    fact "取旧尺读数",
    fact "确认新分母为正，并把每份拆成 k 份",
    fact "反向取细尺的读数",
    fact "分离共同倍率",
    fact "把等量两边都除以 k",
    fact "用 k 非零消去倍率，读回旧尺"
  ] (wrongMoves := #[{id := "other", label := "只给分母乘 k", code := "have changed : ∀ p q k : Nat, p*(q*k)=(p*k)*(q*k) := by intro p q k; omega"}])

def level08 : Level := withMoves {
    id := "pm-13-8"
    title := "第 105A 关 · 任意两把分数尺都能通分"
    upstreamTitle := some "13.4"
    intro := "x 是 a/b，y 是 c/d。取每单位 b×d 格的新尺。分别证明 x 占 a×d 格，y 占 c×b 格。后面的加减法和大小比较都会用到这两张读数卡。"
    conclusion := "b×d 永远是一把可用的共同尺。想少画一些格时，还可以使用两分母的最小公倍数。"
    prelude := classroom
    context := #["a b c d : Nat", "x y : Rat", "first : PMath.Mark a b x", "second : PMath.Mark c d y"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (first : PMath.Mark a b x) (second : PMath.Mark c d y) :
      PMath.Mark (a*d) (b*d) x ∧ PMath.Mark (c*b) (b*d) y := by
        have positive := Nat.mul_pos first.1 second.1
        constructor
        exact ⟨positive, PMath.moreTicks first d⟩
        refine ⟨positive, ?_⟩
        rw [Nat.mul_comm b d]; exact PMath.moreTicks second b
    hints := #[hint "把第一把尺的每格分成 d 份，第二把尺的每格分成 b 份。两把新尺的格子同样大。", correction "分母变细多少倍，分子所数的份数也要乘同样的倍数。"]
  } #[
    fact "先确认共同尺有正数个小格",
    fact "分开制作两个点的读数卡",
    fact "第一把尺的每格细分 d 份",
    fact "第二张卡也使用 b×d 作分母",
    fact "交换分母因数次序后，每格可细分 b 份"
  ] (wrongMoves := #[{id := "other", label := "把旧尺格数直接写在新尺上", code := "exact ⟨first,second⟩"}])

def gridEnv : String := classroom ++ "\n\n" ++ provedEarlier "PMath.onSharedGrid" level08

def level09 : Level := withMoves {
    id := "pm-13-9"
    title := "第 106A 关 · 交叉相乘怎样判定同一个点"
    upstreamTitle := some "13.4–13.5"
    intro := "x 表示 a/b，y 表示 c/d。证明 x＝y 当且仅当 a×d＝c×b。请先把两张牌放在上一关的共同尺上。"
    conclusion := "交叉相乘判等来自共同单位和位置的唯一性。"
    prelude := C13.gridEnv
    context := #["a b c d : Nat", "x y : Rat", "hx : PMath.Mark a b x", "hy : PMath.Mark c d y"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x = y ↔ a*d = c*b := by
        obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
        constructor
        intro same; apply Rat.natCast_inj.mp; rw [← left.2, ← right.2, same]
        intro same; rw [PMath.readMark left, PMath.readMark right, same]
    hints := #[hint "同一个点在同一把尺上有同一读数。反过来，同尺上的同一读数也确定同一个点。", correction "交叉乘积数的是共同尺的小格。先说明两张卡的分母都合法。"]
  } #[
    fact "调用上一关的共同尺证明",
    fact "分别说明两个方向",
    fact "若两点重合，相同刻度的读数必相同",
    fact "若两数的交叉乘积相同，读回同一位置"
  ] (wrongMoves := #[{id := "other", label := "只看两个分子是否相等", code := "have same : (1/2:Rat)=1/3 := by decide +kernel"}])

private def concept13 : Reading where
  lang := "zh"
  title := "概念与例题 · 等值分数"
  body := "把每一份都继续等分，份数增加但总长度保持相同。逆向地把等长小份成组合并，就是约分。\n\n**例**　2/3 的每一份再分成四小份，整个单位有 12 份，原来两份变成八份，所以 2/3＝8/12。"

def level10 : Level := withMoves {
    id := "pm-13-10"
    title := "第 101A 关 · 同一点可以挂几张牌"
    upstreamTitle := some "13.1｜定义"
    intro := "把 3/5 扩成分母 20 的牌，再从 15/25 还原到最简。两张牌落在何处？"
    conclusion := "同一点上的分数写法可以很多。"
    prelude := classroom
    challenge := challenge%  :
      ∃ top : Nat, (5*top=3*20) ∧
      ∃ card : Nat × Nat, PMath.lowest card (15/25) ∧ PMath.lowest card ((top:Rat)/20) := by
        pm_step top : Nat where 5*top=3*20 using 12
        pm_finish card : Nat × Nat where PMath.lowest card (15/25) ∧ PMath.lowest card ((top:Rat)/20) using (3,5)
    hints := #[hint "扩分和约分必须改变上下两数相同的倍数。", correction "扩分和约分必须改变上下两数相同的倍数。"]
    readings := #[concept13]
  } #[
    pick "给二十分位找分子" "15" #[option "15", option "18", option "12"],
    pick "找共同的最简牌" "(15,25)" #[option "(5,3)" "5/3", option "(3,5)" "3/5", option "(15,25)" "15/25"]
  ]

def level11 : Level := withMoves {
    id := "pm-13-11"
    title := "第 102A 关 · 小数尾零与整数尾零"
    upstreamTitle := some "13.2｜反例"
    intro := "比较 2.50 与 2.5，再比较 250 与 25。为两对数各填一个倍率。"
    conclusion := "小数末尾添零只改变记录精度，整数右侧添零改变了位值。"
    prelude := classroom
    challenge := challenge%  :
      ∃ decimal : Rat, (2.5*decimal=2.50) ∧
      ∃ integer : Nat, 25*integer=250 := by
        pm_step decimal : Rat where 2.5*decimal=2.50 using 1
        pm_finish integer : Nat where 25*integer=250 using 10
    hints := #[hint "先确定最后一个零所在的单位。", correction "先确定最后一个零所在的单位。"]
    readings := #[concept13]
  } #[
    pick "比较两种小数记录" "10" #[option "1/10", option "1", option "10"],
    pick "比较整数号码" "1" #[option "10", option "1", option "100"]
  ]

def level12 : Level := withMoves {
    id := "pm-13-12"
    title := "第 104A 关 · 选择更短的共同尺"
    upstreamTitle := some "13.4｜例题"
    intro := "给 5/12 和 7/18 挑一把能整分的共同尺，分别标出两个点的格数。先用最短的尺，再用格数为它两倍的尺试一遍。"
    conclusion := "共同分母可以很大，最小公倍数能减少格数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ d : Nat, (0<d ∧ d%12=0 ∧ d%18=0) ∧
      ∃ p : Nat, (12*p=5*d) ∧
      ∃ q : Nat, 18*q=7*d := by
        pm_step d : Nat where 0<d ∧ d%12=0 ∧ d%18=0 using 36
        pm_step p : Nat where 12*p=5*d using 15
        pm_finish q : Nat where 18*q=7*d using 14
    hints := #[hint "分母 12 与 18 都要能整除总格数。", correction "分母 12 与 18 都要能整除总格数。"]
    readings := #[concept13]
  } #[
    pick "确定每单位总格数" "30" #[option "36", option "30", option "72"],
    pick "给第一个点挂牌" "10" #[option "10", option "30", option "15"],
    pick "给第二个点挂牌" "21" #[option "28", option "14", option "21"]
  ] (alternatives := #[#["72", "30", "28"]])

def level13 : Level := withMoves {
    id := "pm-13-13"
    title := "第 103B 关 · 等值分数的传递"
    upstreamTitle := some "13.1–13.5｜定理"
    intro := "三张分数牌分别读 x、y、z。知道前两张同点，后两张同点，拼出第一和第三张同点，再把结论用于加法。"
    conclusion := "合法替换可以重复进行，也能在更长的算式内部进行。"
    prelude := classroom
    context := #["x y z t : Rat", "a : x=y", "b : y=z"]
    challenge := challenge% (x y z t : Rat) (a : x=y) (b : y=z) :
      x+t=z+t := by
        have same := a.trans b
        rw [same]
    hints := #[hint "通过中间那张牌传递等号。", correction "通过中间那张牌传递等号。"]
    readings := #[concept13]
  } #[
    fact "从两张凭证连出同一点",
    fact "在较长的算式中替换"
  ] (wrongMoves := #[{id := "other", label := "只替换加数却去掉共同的 t", code := "exact a"}])

def world : World where
  id := "pm-13"
  title := "第13章　同一个分数的不同写法"
  group := "分数"
  description := "§13.1–13.6。细分、合并，再用同分母或交叉乘积验证。"
  prerequisites := #["pm-12"]
  levels := #[
    level01, level10, level02, level11, level03, level07, level13,
    level04, level12, level05, level08, level06, level09
  ]

end PrimaryMath.C13
