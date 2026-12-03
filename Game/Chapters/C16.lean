import Game.Support
import Game.Chapters.C13

/-! 第16章　分数与小数减法 · §16.1–16.2。补足、通分、比较同减一个数前后的次序。 -/

namespace PrimaryMath.C16
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-16-1"
    title := "第 118 关 · 剪去不同刻度的一段"
    upstreamTitle := some "16.1"
    intro := "从 5/6 米剪去 1/4 米，还剩几米？"
    conclusion := "10/12－3/12＝7/12。"
    prelude := classroom
    challenge := challenge% :
      ∃ d : Nat, (0<d ∧ d%6=0 ∧ d%4=0) ∧
      ∃ leftCells : Nat, (leftCells=5*(d/6)-d/4) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((leftCells:Rat)/d) := by
        pm_step d : Nat where 0<d ∧ d%6=0 ∧ d%4=0 using 12
        pm_step leftCells : Nat where leftCells=5*(d/6)-d/4 using 5*(d/6)-d/4
        pm_finish answer : Nat × Nat where PMath.lowest answer ((leftCells:Rat)/d) using (7,12)
    hints := #[hint "每米均分成 12 份。", correction "两段绳要放在同一把尺上量。相减后要把留下的格数和整尺格数一起约分。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "先问“从哪个数加多少能到终点”。例如从 1/4 到 3/4 还差两个四分之一；若两端刻度不同，就先统一刻度。"}
    ]
  } #[
    pick "挑能量两段绳的共同单位" "10" #[option "10", option "24", option "12"],
    pick "从总格数中剪去四分之一米" "5*(d/6)+d/4" #[option "14", option "5*(d/6)-d/4" "同尺格数相减", option "5*(d/6)+d/4" "同尺格数相加", option "7"],
    pick "把剩下的长度化成最简分数" "(14,24)" #[option "(7,12)" "7/12", option "(14,24)" "14/24", option "(4,2)" "4/2"]
  ] (alternatives := #[#["24", "14", "(7,12)"]])
  (previous := some "refine ⟨7/12, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-16-2"
    title := "第 119 关 · 两个整换成百分位"
    upstreamTitle := some "16.1"
    intro := "2.00－0.38 是多少？"
    conclusion := "162 个百分之一就是 1.62。"
    prelude := classroom
    challenge := challenge% :
      ∃ units : Nat, (units=2*100) ∧
      ∃ leftover : Nat, (leftover+38=units) ∧
      ∃ value : Rat, value=(leftover:Rat)/100 := by
        pm_step units : Nat where units=2*100 using 200
        pm_step leftover : Nat where leftover+38=units using 162
        pm_finish value : Rat where value=(leftover:Rat)/100 using (leftover:Rat)/100
    hints := #[hint "改为 200 个百分之一来算。", correction "改为 200 个百分之一来算。"]
  } #[
    pick "把两整写成百分之一的个数" "20" #[option "2", option "200", option "20"],
    pick "剪去三十八份" "172" #[option "162", option "172", option "238"],
    pick "读回小数" "(leftover:Rat)/10" #[option "(leftover:Rat)/10" "把剩余格数读成十分位", option "(units:Rat)/100" "仍读原来的总量", option "(leftover:Rat)/100" "把剩余格数读成百分位"]
  ]
  (previous := some "refine ⟨1.62, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-16-3"
    title := "第 120 关 · 同剪一段再比较"
    upstreamTitle := some "16.2"
    intro := "两绳各剪去 1/6 米。原长 3/4 米的那根比 2/3 米的那根仍长几米？现在把剪去的长度改成 t。用加回和抵消说明两条绳的差保持不变。"
    conclusion := "剪去相同长度，差保持不变。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Rat, (a=3/4-1/6) ∧
      ∃ b : Rat, (b=2/3-1/6) ∧
      ∃ gap : Rat, (b+gap=a ∧ gap=3/4-2/3) ∧
      (∀ a b t : Rat, (a-t)-(b-t)=a-b) := by
        pm_step a : Rat where a=3/4-1/6 using 7/12
        pm_step b : Rat where b=2/3-1/6 using 1/2
        pm_step gap : Rat where b+gap=a ∧ gap=3/4-2/3 using 1/12
        intro a b t
        apply Rat.add_right_cancel (b-t)
        rw [Rat.sub_add_cancel]
        grind
    hints := #[hint "两端同向移相同距离。", correction "两端同向移相同距离。"]
  } #[
    pick "算第一根剪后长度" "1/2" #[option "7/12", option "1/2", option "5/6"],
    pick "算第二根剪后长度" "7/12" #[option "7/12", option "1/3", option "1/2"],
    pick "比较剪前剪后的差" "1/6" #[option "0", option "1/12", option "1/6"],
    fact "把两段原长和剪下的长度命名",
    fact "把比较的差都加回第二条剩绳",
    fact "恢复第一条剩绳",
    fact "沿第二条绳把剪下的长度也还原"
  ]
  (previous := some "refine ⟨1/12, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-16-4"
    title := "第 118A 关 · 从带分数借来一整"
    upstreamTitle := some "16.1"
    intro := "有 1 又 1/6 米彩带，要剪去 5/6 米。把一个整米换成六分之一，再剪。在剩余的彩带上分别试剪去零米、剪去全部。"
    conclusion := "7/6 减去 5/6，剩下两份六分之一，也就是 1/3。减零保留长度，自减剩零。"
    prelude := classroom
    challenge := challenge%  :
      ∃ cells : Nat, (cells=6+1) ∧
      ∃ leftOver : Rat, (PMath.Mark (cells-5) 6 leftOver ∧ leftOver+5/6=1+1/6) ∧
      ∃ still : Rat, (still=leftOver-0) ∧
      ∃ endPoint : Rat, endPoint=still-still := by
        pm_step cells : Nat where cells=6+1 using 7
        pm_step leftOver : Rat where PMath.Mark (cells-5) 6 leftOver ∧ leftOver+5/6=1+1/6 using 1/3
        pm_step still : Rat where still=leftOver-0 using 1/3
        pm_finish endPoint : Rat where endPoint=still-still using 0
    hints := #[hint "要用同一把尺数总长和剪掉的长度。先算整米换来几个六分之一。", correction "借来的一整是六份，原来另有一份。同减数核对时，把剪下的五份接回去。"]
  } #[
    pick "把全长换成六分之一的份数" "6" #[option "6", option "2", option "7"],
    pick "从七小格剪去五格并验算" "2/5" #[option "5/6", option "1/3", option "2/5"],
    pick "剪去零米" "0" #[option "1/3", option "0", option "1"],
    pick "剪去全部" "1" #[option "1", option "1/3", option "0"]
  ]

def level05 : Level := withMoves {
    id := "pm-16-5"
    title := "第 118C 关 · 从剪去的格数推出分数减法"
    upstreamTitle := some "16.1"
    intro := "原长 x＝a/b，剪去 y＝c/d，且 y 不长于 x。证明剩长为 (a×d−c×b)/(b×d)，并说明为什么这个分子够减。"
    conclusion := "两段可以共用原来的共同尺。分子相减给出剩余格数，剪下的部分加回去会恢复原长。"
    prelude := C13.gridEnv
    context := #["a b c d : Nat", "x y : Rat", "hx : PMath.Mark a b x", "hy : PMath.Mark c d y", "fits : y≤x"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) (fits : y≤x) :
      x-y = ((a*d-c*b : Nat) : Rat) / ((b*d : Nat) : Rat) := by
        obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
        have order := Rat.mul_le_mul_of_nonneg_right fits (Rat.le_of_lt (PMath.positiveScale left.1))
        rw [left.2, right.2] at order; have enough := Rat.natCast_le_natCast.mp order
        apply PMath.readMark; refine ⟨left.1, ?_⟩
        rw [PMath.differenceTimes, left.2, right.2]
        exact (PMath.countDifference enough).symm
    hints := #[hint "先把两段量成整格。同乘正刻度后，剪去的格数仍不超过原来的格数。", correction "这里用自然数数格。要先证明 c×b≤a×d，才能把格数之差读成有理数的差。"]
  } #[
    fact "取共同尺的两张读数卡",
    fact "把可剪的条件移到共同刻度",
    fact "验证被减的格数够用",
    fact "给剩长使用同一把尺",
    fact "分别数原绳和剪下部分，再相减",
    fact "把两格数的差读回非负分子"
  ] (wrongMoves := #[{id := "other", label := "把分母也相减", code := "have rule : (3/4-1/2 : Rat)=(3-1)/(4-2) := by decide +kernel"}])

def level06 : Level := withMoves {
    id := "pm-16-6"
    title := "第 120A 关 · 减号两侧和括号能随便挪吗"
    upstreamTitle := some "16.1–16.2"
    intro := "同伴说“交换加数、移动括号都行，减法也行”。先看 5/6 减 1/3，再把它们对调，比较哪个方向能剪出非负的剩长。接着对 1、1/2、1/4 试两种括号。"
    conclusion := "1/3 米的绳剪不下 5/6 米。(1−1/2)−1/4 与 1−(1/2−1/4) 分别剩 1/4 和 3/4。"
    prelude := classroom
    challenge := challenge%  :
      ∃ forward : Rat, (forward+1/3=5/6 ∧ (1/3:Rat)<5/6) ∧
      ∃ twice : Rat, (twice=(1-1/2)-1/4) ∧
      ∃ once : Rat, once=1-(1/2-1/4) ∧ once≠twice := by
        pm_step forward : Rat where forward+1/3=5/6 ∧ (1/3:Rat)<5/6 using 1/2
        pm_step twice : Rat where twice=(1-1/2)-1/4 using 1/4
        pm_finish once : Rat where once=1-(1/2-1/4) ∧ once≠twice using 3/4
    hints := #[hint "把“减去”读成剪绳。先剪两次，和只剪掉两段的差，剪走的总量不同。", correction "两种括号用的是同样三个数。要推翻“总是相同”，找出这两个结果不同就够了。"]
  } #[
    pick "从较长的一段剪去较短的一段" "1/3" #[option "1/2", option "1/3", option "0"],
    pick "先剪一半，再剪四分之一" "3/4" #[option "3/4", option "1/2", option "1/4"],
    pick "改剪括号里的差，检验结合律" "1/4" #[option "1/2", option "3/4", option "1/4"]
  ]

def level07 : Level := withMoves {
    id := "pm-16-7"
    title := "第 120B 关 · 较大的点为什么多出一段正长"
    upstreamTitle := some "16.2"
    intro := "数轴上 x 在 y 左边，能不能找到一段正长 g，使 x＋g＝y？反过来，如果找到了这样一段，能推出 x<y 吗？"
    conclusion := "x<y 当且仅当从 x 沿正方向还能走一段到 y。减法给出了这段的长度。"
    prelude := classroom
    context := #["x y : Rat"]
    challenge := challenge% (x y : Rat) :
      x<y ↔ ∃ g : Rat, 0<g ∧ x+g=y := by
        constructor
        intro h; refine ⟨y-x, (Rat.lt_iff_sub_pos x y).mp h, ?_⟩
        rw [Rat.add_comm, Rat.sub_add_cancel]
        rintro ⟨g,positive,arrives⟩
        have move := (Rat.add_lt_add_left (c:=x)).mpr positive
        simpa only [Rat.add_zero, arrives] using move
    hints := #[hint "从两点的差开始。反方向把 0<g 的两边同时加上起点 x。", correction "若两点重合，差为零。严格在右边才有严格为正的一段。"]
  } #[
    fact "给两个方向分别找理由",
    fact "从已知大小取出两点之差",
    fact "把差接回起点验算",
    fact "反向取出题目给的正长",
    fact "从同一起点出发，走正长就更靠右",
    fact "读出平移后的两个端点"
  ] (wrongMoves := #[{id := "other", label := "允许零长度也推出严格不等式", code := "have zero : (0:Rat)<0 := by decide +kernel"}])

def level08 : Level := withMoves {
    id := "pm-16-8"
    title := "第 118B 关 · 加回去的那一段为什么唯一"
    upstreamTitle := some "16.1"
    intro := "把分数减法当作加法里的缺项。已知 y 不长于 x，证明恰好有一段非负长度 r，满足 y＋r＝x。先造出这段，再检查别人补的段会不会不同。"
    conclusion := "在非负分数里，x−y 是加到 y 上可得到 x 的唯一非负数。这一解释也适用于两段等长、差为零的时候。"
    prelude := classroom
    context := #["x y : Rat", "fits : y≤x"]
    challenge := challenge% (x y : Rat) (fits : y≤x) :
      ∃ r : Rat, 0≤r ∧ y+r=x ∧ ∀ s, y+s=x → s=r := by
        refine ⟨x-y, (Rat.le_iff_sub_nonneg y x).mp fits, ?_⟩
        have back : y+(x-y)=x := by rw [Rat.add_comm, Rat.sub_add_cancel]
        refine ⟨back, ?_⟩; intro s same
        exact Rat.add_left_cancel y (same.trans back.symm)
    hints := #[hint "从 x 剪去 y 得到候选 r。把它接回 y 验证总长。最后从两个相等的总长中都移去 y。", correction "只有 y≤x 时，缺的这一段才是非负长度。只找出一个能接回去的例子，还要排除第二个不同答案。"]
  } #[
    fact "选取候选的缺项",
    fact "用加回验算总长",
    fact "拿任意另一种补法作比较",
    fact "从相等的总长中去掉共同的 y"
  ] (wrongMoves := #[{id := "other", label := "直接用较小量减去较大量作为非负余段", code := "have wrong : (0:Rat)≤1/3-3/4 := by decide +kernel"}])

def level09 : Level := withMoves {
    id := "pm-16-9"
    title := "第 118D 关 · 同分母相减和两种零情形"
    upstreamTitle := some "16.1"
    intro := "两段的刻度相同，被减数有 a 格，减数有 b 格，b 不超过 a。证明剩长为 (a−b)/q。再分别证明减去零和减去自己这两条口算规则。"
    conclusion := "同分母分数可以直接减分子。对任意原长，减零保留原长，自减得零。"
    prelude := classroom
    context := #["a b q : Nat", "x y : Rat", "hx : PMath.Mark a q x", "hy : PMath.Mark b q y", "fits : b≤a"]
    challenge := challenge% {a b q : Nat} {x y : Rat} (hx : PMath.Mark a q x) (hy : PMath.Mark b q y) (fits : b≤a) :
      x-y=((a-b : Nat) : Rat)/q ∧ x-0=x ∧ x-x=0 := by
        constructor
        apply PMath.readMark; refine ⟨hx.1, ?_⟩
        rw [PMath.differenceTimes, hx.2, hy.2, PMath.countDifference fits]
        constructor
        simpa only [Rat.add_zero] using (Rat.sub_add_cancel (a:=x) (b:=0))
        rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    hints := #[hint "先将剩长乘 q。对两个特例，可以把剪掉的量加回，或把减法写成加相反数。", correction "同分母减法保持 q。减去零时什么都没剪，减去全部时才剩零。"]
  } #[
    fact "先检查同尺的差",
    fact "把所求分数改成同一把尺上的读数",
    fact "从原格数扣去剪掉的格数",
    fact "两个零情形分别检查",
    fact "减零后用加回零的结果核验",
    fact "自减就是把原量与相反量合在一起"
  ] (wrongMoves := #[{id := "other", label := "剪去零段后让原长归零", code := "have wrong : (2/7-0:Rat)=0 := by decide +kernel"}])

private def concept16 : Reading where
  lang := "zh"
  title := "概念与例题 · 分数差与顺序"
  body := "剪去的一段加上留下的一段应等于原段。在非负分数里先确认够剪，再统一刻度。\n\n**例**　3/4−1/2 可看作四分位的三格剪掉两格，剩 1/4。若颠倒顺序，就不能用非负的剩长表示。"

def level10 : Level := withMoves {
    id := "pm-16-10"
    title := "第 119A 关 · 过一个整数需要借几份"
    upstreamTitle := some "16.1｜例题"
    intro := "从 3 又 1/8 米剪去 1 又 5/8 米。把一个整数换成八份，再算余长。"
    conclusion := "借一的兑换率由当前的分母决定。"
    prelude := classroom
    challenge := challenge%  :
      ∃ borrow : Nat, (borrow=8+1) ∧
      ∃ length : Rat, length=(2-1:Rat)+(borrow-5:Nat)/(8:Rat) ∧ length+(1+5/8)=3+1/8 := by
        pm_step borrow : Nat where borrow=8+1 using 9
        pm_finish length : Rat where length=(2-1:Rat)+(borrow-5:Nat)/(8:Rat) ∧ length+(1+5/8)=3+1/8 using 3/2
    hints := #[hint "留下的分数栏可先写成九个八分之一。", correction "留下的分数栏可先写成九个八分之一。"]
    readings := #[concept16]
  } #[
    pick "把借来的一整送入零头栏" "11" #[option "11", option "8", option "9"],
    pick "两栏相减再验" "1/2" #[option "2", option "3/2", option "1/2"]
  ]

def level11 : Level := withMoves {
    id := "pm-16-11"
    title := "第 120C 关 · 看见分子大就一定能剪吗"
    upstreamTitle := some "16.2｜反例"
    intro := "要从 4/9 米剪去 3/5 米。先在四十五分位上标出两段，再算实际还缺多少。"
    conclusion := "只比较分子可能会给出错误的大小顺序。"
    prelude := classroom
    challenge := challenge%  :
      ∃ original : Nat, (9*original=4*45) ∧
      ∃ missing : Nat, original+missing=3*(45/5) ∧ 0<missing := by
        pm_step original : Nat where 9*original=4*45 using 20
        pm_finish missing : Nat where original+missing=3*(45/5) ∧ 0<missing using 7
    hints := #[hint "比较之前先统一单位。", correction "比较之前先统一单位。"]
    readings := #[concept16]
  } #[
    pick "标出原绳" "4" #[option "36", option "20", option "4"],
    pick "量缺少的小格" "0" #[option "7", option "0", option "1"]
  ]

def level12 : Level := withMoves {
    id := "pm-16-12"
    title := "第 119B 关 · 给两条差同时加一段"
    upstreamTitle := some "16.2｜性质"
    intro := "小禾想用平移避开难减的分母。证明 x、y 两端都向右移 t 后，差保持不变。"
    conclusion := "等距平移保留有向距离。"
    prelude := classroom
    context := #["x y t : Rat"]
    challenge := challenge% (x y t : Rat) :
      (x+t)-(y+t)=x-y := by
        apply Rat.add_right_cancel (y+t)
        rw [Rat.sub_add_cancel, ← Rat.add_assoc, Rat.sub_add_cancel]
    hints := #[hint "把待比较的两段都接回去同一个端点再比较。", correction "把待比较的两段都接回去同一个端点再比较。"]
    readings := #[concept16]
  } #[
    fact "在两端都加回新的起点",
    fact "恢复平移后的终点并重组"
  ] (wrongMoves := #[{id := "other", label := "只移被减数就保留差", code := "have bad : ((1:Rat)+1)-0=1-0 := by decide +kernel"}])

def world : World where
  id := "pm-16"
  title := "第16章　分数与小数减法"
  group := "分数"
  description := "§16.1–16.2。补足、通分、比较同减一个数前后的次序。"
  prerequisites := #["pm-15"]
  levels := #[
    level01, level04, level08, level05, level09, level02, level10,
    level12, level03, level06, level07, level11
  ]

end PrimaryMath.C16
