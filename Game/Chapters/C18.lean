import Game.Support

/-! 第18章　分数除法 · §18.1–18.6。用乘法反求，解释倒数、单位和商的大小。 -/

namespace PrimaryMath.C18
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-18-1"
    title := "第 126 关 · 绳中装得下多少小段"
    upstreamTitle := some "18.1–18.2"
    intro := "3/4 米可剪成几段 1/8 米？"
    conclusion := "把两边乘 8 就能找出段数。"
    prelude := classroom
    challenge := challenge% :
      ∃ eighths : Nat, ((eighths:Rat)/8=3/4) ∧
      ∃ pieces : Nat, pieces=eighths ∧ (pieces:Rat)*(1/8)=3/4 := by
        pm_step eighths : Nat where (eighths:Rat)/8=3/4 using 6
        pm_finish pieces : Nat where pieces=eighths ∧ (pieces:Rat)*(1/8)=3/4 using 6
    hints := #[hint "找一个数，乘 1/8 等于 3/4。", correction "找一个数，乘 1/8 等于 3/4。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "a 除以非零数 b，意思是找 x 使 b×x＝a。若 b＝2/3，把等式两边乘 3/2，就让 x 的系数变为 1。这解释了为什么除以分数会乘倒数。"}
    ]
  } #[
    pick "把四分之三量成八分之一的份数" "3" #[option "6", option "3", option "8"],
    pick "用段数乘每段长度验算" "8" #[option "8", option "3", option "6"]
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-18-2"
    title := "第 127 关 · 乘什么能撤销除数"
    upstreamTitle := some "18.2"
    intro := "2/3÷4/5，填最简分数。再解释对任意非零除数，乘它的倒数为什么真的能找回未知因数。"
    conclusion := "除以非零分数，相当于乘它的倒数。"
    prelude := classroom
    challenge := challenge% :
      ∃ undo : Rat, ((4/5)*undo=1) ∧
      ∃ value : Nat × Nat, (PMath.lowest value ((2/3)*undo)) ∧
      (∀ a b x : Rat, b≠0 → x*b=a → x=a*b⁻¹) := by
        pm_step undo : Rat where (4/5)*undo=1 using 5/4
        pm_step value : Nat × Nat where PMath.lowest value ((2/3)*undo) using (5,6)
        intro a b x nonzero product
        rw [← product]
        rw [Rat.mul_assoc]
        rw [Rat.mul_inv_cancel b nonzero, Rat.mul_one]
    hints := #[hint "求未知因数时，将两边乘 5/4。", correction "先看你选的因数能否与除数乘成 1。正确的商乘上原除数，还会回到被除数。"]
  } #[
    pick "选能把除数化成一的因数" "4/5" #[option "4/5", option "3/2", option "5/4"],
    pick "两边乘这个数，约出最简商" "(10,12)" #[option "(8,15)" "8/15", option "(5,6)" "5/6", option "(10,12)" "10/12"],
    fact "拿到非零除数以及乘回去的等式",
    fact "把被除数换回未知数乘除数",
    fact "把除数与倒数放在一组",
    fact "用除数非零把这一组化成一"
  ]
  (previous := some "refine ⟨5/6, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-18-3"
    title := "第 128 关 · 换单位后倒果汁"
    upstreamTitle := some "18.3–18.4"
    intro := "0.9 升果汁每杯 0.15 升，能倒几杯？"
    conclusion := "90÷15＝6，商的单位是杯。"
    prelude := classroom
    challenge := challenge% :
      ∃ volume : Nat, ((volume:Rat)/100=0.9) ∧
      ∃ cup : Nat, ((cup:Rat)/100=0.15) ∧
      ∃ number : Nat, cup*number=volume := by
        pm_step volume : Nat where (volume:Rat)/100=0.9 using 90
        pm_step cup : Nat where (cup:Rat)/100=0.15 using 15
        pm_finish number : Nat where cup*number=volume using volume/cup
    hints := #[hint "两量同时改用百分之一升。", correction "两量同时改用百分之一升。"]
  } #[
    pick "用百分之一升数总量" "9" #[option "900", option "90", option "9"],
    pick "用同一单位数每杯的量" "150" #[option "15", option "150", option "5"],
    pick "按每杯的大小分组" "cup/volume" #[option "cup/volume" "用每杯量除总量", option "volume-cup" "只去掉一杯", option "volume/cup" "同单位的总量除以每杯量"]
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-18-4"
    title := "第 129 关 · 除完也可以变大"
    upstreamTitle := some "18.5–18.6"
    intro := "判断“除完总会变小”：2÷1/4 等于几？"
    conclusion := "正数除以小于一的正数，结果更大。"
    prelude := classroom
    challenge := challenge% :
      ∃ perWhole : Nat, ((perWhole:Rat)*(1/4)=1) ∧
      ∃ portions : Nat, portions=2*perWhole ∧ (portions:Rat)*(1/4)=2 := by
        pm_step perWhole : Nat where (perWhole:Rat)*(1/4)=1 using 4
        pm_finish portions : Nat where portions=2*perWhole ∧ (portions:Rat)*(1/4)=2 using 8
    hints := #[hint "数一数两个整里面有多少个四分之一。", correction "数一数两个整里面有多少个四分之一。"]
  } #[
    pick "数一个整含几份四分之一" "1" #[option "4", option "1", option "2"],
    pick "数两个整，乘回去检验" "2" #[option "2", option "4", option "8"]
  ]
  (previous := some "refine ⟨8, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-18-5"
    title := "第 130 关 · 每人分得的是已知量"
    upstreamTitle := some "18.6"
    intro := "两张同样大的饼平均分，每人分得 2/3 张。人数可以用 2×2/3 求吗？求正确人数。"
    conclusion := "3×2/3＝2；题中的“分”要结合未知量判断。"
    prelude := classroom
    challenge := challenge% :
      ∃ oneThirds : Nat, (oneThirds=2*3) ∧
      ∃ people : Nat, people*2=oneThirds ∧ (people:Rat)*(2/3)=2 := by
        pm_step oneThirds : Nat where oneThirds=2*3 using 6
        pm_finish people : Nat where people*2=oneThirds ∧ (people:Rat)*(2/3)=2 using 3
    hints := #[hint "先问几份 2/3 能拼回两张。", correction "先问几份 2/3 能拼回两张。"]
  } #[
    pick "把两张饼切成若干三分之一" "3" #[option "3", option "2", option "6"],
    pick "每两小块发给一人" "6" #[option "4", option "3", option "6"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-18-6"
    title := "第 131 关 · 修复取整误差"
    upstreamTitle := some "18.6"
    intro := "同伴把 3/4÷2/3 算成“3÷2 与 4÷3 各自取整再相除”，得到 1。用乘回去的办法找正确商。"
    conclusion := "分子分母分别作有理数除法后取比值也可成立；把中间结果取整会改变值。"
    prelude := classroom
    challenge := challenge% :
      ∃ wrong : Rat, (wrong=((3/2:Nat):Rat)/((4/3:Nat):Rat) ∧ wrong*(2/3)≠3/4) ∧
      ∃ right : Nat × Nat, PMath.lowest right ((3/4)/(2/3)) := by
        pm_step wrong : Rat where wrong=((3/2:Nat):Rat)/((4/3:Nat):Rat) ∧ wrong*(2/3)≠3/4 using 1
        pm_finish right : Nat × Nat where PMath.lowest right ((3/4)/(2/3)) using (9,8)
    hints := #[hint "让答案乘 2/3 后恰好等于 3/4。", correction "让答案乘 2/3 后恰好等于 3/4。"]
  } #[
    pick "算出提前取整会得到哪个错商" "9/8" #[option "2", option "1", option "9/8"],
    pick "保留分数重算正确的商" "(1,1)" #[option "(9,8)" "9/8", option "(1,1)" "1", option "(8,9)" "8/9"]
  ]
  (previous := some "refine ⟨9/8, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-18-7"
    title := "第 127A 关 · 为什么只翻转除数"
    upstreamTitle := some "18.1–18.2"
    intro := "被除数 x＝a/b，除数 y＝c/d，其中 c 大于零。想把商写成 (a×d)/(b×c)。用“商乘除数等于被除数”逐步核验这张新分数牌。"
    conclusion := "除以非零的 c/d，相当于乘 d/c。原分母 b、d 为正，除数的分子 c 也必须为正。"
    prelude := classroom
    context := #["a b c d : Nat", "x y : Rat", "hx : PMath.Mark a b x", "hy : PMath.Mark c d y", "numerator : 0<c"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) (numerator : 0<c) :
      x/y = ((a*d : Nat) : Rat) / ((b*c : Nat) : Rat) := by
        have nz : y≠0 := fun h => PMath.nonzeroScale numerator (by rw [← hy.2, h, Rat.zero_mul])
        apply PMath.readMark; refine ⟨Nat.mul_pos hx.1 numerator, ?_⟩
        simp only [Rat.natCast_mul]; rw [← hy.2]
        have regroup : (x/y)*((b:Rat)*(y*d))=((x/y)*y*b)*d := by rw [← Rat.mul_assoc, PMath.groupRectangle, ← Rat.mul_assoc (x/y*y) b d]
        rw [regroup, Rat.div_mul_cancel nz, hx.2]
    hints := #[hint "除数分子 c 也要进入新分母，必须先排除零。把 c 换成 y×d，就能找回商乘 y 的一组。", correction "只翻转 c/d。若连被除数也一起翻转，乘回去常常得不到 x。"]
  } #[
    fact "用除数的格数为正排除除零",
    fact "检验新分母为正",
    fact "将两边拆成因数，用除数乘 d 替换 c",
    fact "把商和原除数并到一起",
    fact "用商乘除数恢复 x，读回原分子"
  ] (wrongMoves := #[{id := "other", label := "翻转被除数后再相乘", code := "have rule : ((2/3)/(4/5):Rat)=(3/2)*(4/5) := by decide +kernel"}])

def level08 : Level := withMoves {
    id := "pm-18-8"
    title := "第 128A 关 · 零量、单位除数和自除"
    upstreamTitle := some "18.1–18.2"
    intro := "用“商 × 除数＝被除数”检验三张商卡。空壶分装成每杯 3/5 升要几杯？3/5 升按一升作单位是多少？按 3/5 升作单位又是多少？"
    conclusion := "0 除以非零量得 0，除以 1 保留原量，非零量自除得 1。"
    prelude := classroom
    challenge := challenge%  :
      ∃ empty : Rat, (empty*(3/5)=0) ∧
      ∃ byOne : Rat, (byOne*1=3/5) ∧
      ∃ self : Rat, self*(3/5)=3/5 := by
        pm_step empty : Rat where empty*(3/5)=0 using 0
        pm_step byOne : Rat where byOne*1=3/5 using 3/5
        pm_finish self : Rat where self*(3/5)=3/5 using 1
    hints := #[hint "三题的除数都大于零。先说出本题的单位，再乘回去。", correction "同一个数除以自己得到 1，需要被除数和除数共同的那个数非零。"]
  } #[
    pick "核验零作被除数" "1" #[option "3/5", option "0", option "1"],
    pick "核验一作除数" "1" #[option "3/5", option "1", option "5/3"],
    pick "核验同量自除" "0" #[option "0", option "3/5", option "1"]
  ]

def level09 : Level := withMoves {
    id := "pm-18-9"
    title := "第 128B 关 · 零被分与非零数自除的一般规律"
    upstreamTitle := some "18.1–18.2"
    intro := "设 x 是任意非零分数。用相乘和倒数证明 0÷x＝0、x÷x＝1、x÷1＝x。哪一步用到了 x 非零？"
    conclusion := "三个特例都可由普通的乘除法则得到。自除得一只适用于非零数。"
    prelude := classroom
    context := #["x : Rat", "nonzero : x≠0"]
    challenge := challenge% (x : Rat) (nonzero : x≠0) :
      0/x=0 ∧ x/x=1 ∧ x/1=x := by
        constructor
        rw [Rat.div_def, Rat.zero_mul]
        constructor
        rw [Rat.div_def, Rat.mul_inv_cancel x nonzero]
        rw [Rat.div_def, show (1:Rat)⁻¹=1 by decide +kernel, Rat.mul_one]
    hints := #[hint "在每一句中把“除以”改写成“乘倒数”。特意检查只有哪些推理依赖非零条件。", correction "用 x 乘自己的倒数得到 1 时必须有非零凭证。零作被除数可以正常运算。"]
  } #[
    fact "先处理零作被除数",
    fact "改为零乘倒数",
    fact "再分开自除与除一",
    fact "拿到非零凭证后用倒数消去 x",
    fact "一的倒数仍是一"
  ] (wrongMoves := #[{id := "other", label := "把自除得一直接用于零乘任何数", code := "have unit : (0:Rat)*0⁻¹=1 := by decide +kernel"}])

def level10 : Level := withMoves {
    id := "pm-18-10"
    title := "第 129A 关 · 比一大、比一小与除号的顺序"
    upstreamTitle := some "18.2、18.5"
    intro := "取 3/4 作为被除数，先除以 1/2，再除以 3/2，各与原数比较。另用 1、1/2、1/4 检查交换除数和被除数、移动括号是否总可行。"
    conclusion := "较小的正单位能量出更多份。对调 3/4 与 1/2 会改变商，移动两道除号的括号也会改变结果。"
    prelude := classroom
    challenge := challenge%  :
      ∃ bigger : Rat, (bigger*(1/2)=3/4 ∧ 3/4<bigger) ∧
      ∃ smaller : Rat, (smaller*(3/2)=3/4 ∧ smaller<3/4) ∧
      ∃ swapped : Rat, (swapped*(3/4)=1/2 ∧ swapped≠bigger) ∧
      ∃ left : Rat, (left=(1/(1/2))/(1/4)) ∧
      ∃ right : Rat, right=1/((1/2)/(1/4)) ∧ right≠left := by
        pm_step bigger : Rat where bigger*(1/2)=3/4 ∧ 3/4<bigger using 3/2
        pm_step smaller : Rat where smaller*(3/2)=3/4 ∧ smaller<3/4 using 1/2
        pm_step swapped : Rat where swapped*(3/4)=1/2 ∧ swapped≠bigger using 2/3
        pm_step left : Rat where left=(1/(1/2))/(1/4) using 8
        pm_finish right : Rat where right=1/((1/2)/(1/4)) ∧ right≠left using 1/2
    hints := #[hint "先估每题的商在被除数哪一侧，再选择商。移动括号会改变哪一个量被取倒数。", correction "1÷(1/2÷1/4) 的内层商是 2。外层要算 1 除以 2。"]
  } #[
    pick "用小于一的正除数" "3/8" #[option "3/8", option "2/3", option "3/2"],
    pick "用大于一的除数" "9/8" #[option "2", option "1/2", option "9/8"],
    pick "将第一题的被除数、除数对调" "3/2" #[option "2/3", option "3/2", option "3/8"],
    pick "从左到右连续除" "1/2" #[option "1/2", option "2", option "8"],
    pick "先做括号里的除法" "8" #[option "2", option "1/2", option "8"]
  ]

def level11 : Level := withMoves {
    id := "pm-18-11"
    title := "第 128C 关 · 零为什么不能作除数"
    upstreamTitle := some "18.1–18.2"
    intro := "给“除以零”也找一张唯一的商卡，行得通吗？先试 3/5 和 0 作被除数，再把 3/5 换成任意非零的 a。证明没有数乘零能得到 a，而要得到零时又可以给出两张不同的商卡。"
    conclusion := "任何非零数除以零都找不到商，0÷0 则无法确定唯一的商。因此小学分数除法只在除数非零时定义。"
    prelude := classroom
    context := #["a : Rat", "nonzero : a≠0"]
    challenge := challenge% (a : Rat) (nonzero : a≠0) :
      (¬∃ z : Rat, z*0=a) ∧ (∃ r s : Rat, r≠s ∧ r*0=0 ∧ s*0=0) := by
        constructor
        rintro ⟨z,h⟩
        rw [Rat.mul_zero] at h
        exact nonzero h.symm
        exact ⟨0,1,by decide +kernel⟩
    hints := #[hint "先用“任何数乘零得零”排查第一题。第二题只需找两张不同的卡，就足以推翻“商唯一”。", correction "零作被除数和零作除数是两件事。请检查在乘回去的等式里，哪一个因数是零。"]
  } #[
    fact "把找不到商和商不唯一区分开",
    fact "假设第一题找到了一张商卡",
    fact "把乘回去的左边化为零",
    fact "用被除数非零排除这张卡",
    fact "给第二题两张不同却都能乘回零的卡"
  ] (wrongMoves := #[{id := "other", label := "认为两题都没有任何数能乘回去", code := "have none : ¬(0:Rat)*0=0 := by decide +kernel"}])

def level12 : Level := withMoves {
    id := "pm-18-12"
    title := "第 129B 关 · 正除数越大，商为何越小"
    upstreamTitle := some "18.5"
    intro := "果汁总量 x 大于零，两种杯子每杯分别装 a 和 b，且 0<a<b。证明 x/b<x/a。把总量取作一，就得到正分数的倒数反向排列。"
    conclusion := "同一个正数除以两个正量，除数越大，商越小。特别地，0<a<b 时有 1/b<1/a。"
    prelude := classroom
    context := #["x a b : Rat", "juice : 0<x", "cup : 0<a", "order : a<b"]
    challenge := challenge% (x a b : Rat) (juice : 0<x) (cup : 0<a) (order : a<b) :
      x/b<x/a := by
        have big : 0<b := by grind
        have portions : 0<x/a := by rw [Rat.div_def]; exact Rat.mul_pos juice (Rat.inv_pos.mpr cup)
        apply (Rat.div_lt_iff big).mpr
        have compare := Rat.mul_lt_mul_of_pos_left order portions
        have nonzero : a≠0 := by intro eq; rw [eq] at cup; exact Rat.lt_irrefl cup
        simpa only [Rat.div_mul_cancel nonzero] using compare
    hints := #[hint "把两个商的比较改成乘回较大杯量的比较。小杯装出的份数 x/a 是正数。", correction "杯量和总量都要检查符号。如果总量为零，两个商同为零。"]
  } #[
    fact "先确认大杯的量也为正",
    fact "小杯装出的份数为正",
    fact "将尺上的不等式乘回大杯量",
    fact "用相同的正份数比较两种杯量",
    fact "正的小杯量可以消去",
    fact "把小杯份数乘回小杯量，恢复果汁总量"
  ] (wrongMoves := #[{id := "other", label := "认为相同总量用大杯会装出更多份", code := "have reversed : (1/(3/4):Rat)>1/(1/2) := by decide +kernel"}])

def level13 : Level := withMoves {
    id := "pm-18-13"
    title := "第 126A 关 · 商是哪个缺少的因数"
    upstreamTitle := some "18.1–18.2"
    intro := "已知总量 x、每份量 y，且 y 非零。做一张商卡，乘 y 能回到 x。再证明任何能乘回 x 的另一张卡，都与第一张数值相同。"
    conclusion := "除法解的是乘法中的未知因数。非零除数保证商存在且唯一。"
    prelude := classroom
    context := #["x y : Rat", "nonzero : y≠0"]
    challenge := challenge% (x y : Rat) (nonzero : y≠0) :
      ∃ q : Rat, q*y=x ∧ ∀ t, t*y=x → t=q := by
        refine ⟨x/y, ?_⟩
        refine ⟨Rat.div_mul_cancel nonzero, ?_⟩
        intro t same
        have divided := congrArg (fun z : Rat => z/y) same
        simpa only [Rat.mul_div_cancel nonzero] using divided
    hints := #[hint "先用 x÷y 作候选。比较两份答案时，把“乘 y”的记录都除以同一个非零 y。", correction "消去共同的除数需要非零条件。它不能因为书写方便而被省掉。"]
  } #[
    fact "选一个候选商",
    fact "乘回原除数并核对被除数",
    fact "取另一张同样能乘回去的商卡",
    fact "将两份乘法记录同时除以非零除数",
    fact "消去另一张卡上的乘除操作"
  ] (wrongMoves := #[{id := "other", label := "把被除数与除数对调后再当商", code := "have wrong : ((3/4)/(1/2):Rat)=(1/2)/(3/4) := by decide +kernel"}])

def level14 : Level := withMoves {
    id := "pm-18-14"
    title := "第 131A 关 · 除法在哪一边可以分开算"
    upstreamTitle := some "18.2、18.6"
    intro := "两段合起来或相减后用同一个非零单位 d 去量，可以分别量了再相加或相减吗？如果改成除数本身是两数之和，还能照搬这条规律吗？"
    conclusion := "和或差除以同一个非零数，可以分项算。1/2÷(1/4＋1/4) 得 1，若改为分别除再相加则得 4。"
    prelude := classroom
    context := #["x y d : Rat", "nonzero : d≠0"]
    challenge := challenge% (x y d : Rat) (nonzero : d≠0) :
      (x+y)/d=x/d+y/d ∧ (x-y)/d=x/d-y/d ∧ (1/2:Rat)/(1/4+1/4)≠(1/2)/(1/4)+(1/2)/(1/4) := by
        have cancel : ∀ u v : Rat, u*d=v*d → u=v := by intro u v h; simpa only [Rat.mul_div_cancel nonzero] using congrArg (fun z : Rat => z/d) h
        constructor
        apply cancel; rw [Rat.div_mul_cancel nonzero, Rat.add_mul, Rat.div_mul_cancel nonzero, Rat.div_mul_cancel nonzero]
        constructor
        apply cancel; rw [Rat.div_mul_cancel nonzero, PMath.differenceTimes, Rat.div_mul_cancel nonzero, Rat.div_mul_cancel nonzero]
        decide +kernel
    hints := #[hint "前两式各乘回 d，检查是否恢复相同的总量。最后用半升水和四分之一升的量杯做反例。", correction "共同除数 d 量的是同一个单位。把除数拆成两个不同的单位再各除一次，会改变问题。"]
  } #[
    fact "先建立乘回同一非零数的检验办法",
    fact "先比较整段和各段的总长",
    fact "把两边都乘回共同单位",
    fact "再检查差和除数被拆开的说法",
    fact "将两段各自乘回去后再相减",
    fact "用一与四的不同排除拆除数的错法"
  ] (wrongMoves := #[{id := "other", label := "把除数的和分开再把商相加", code := "have wrong : (1/2:Rat)/(1/4+1/4)=(1/2)/(1/4)+(1/2)/(1/4) := by decide +kernel"}])

private def concept18 : Reading where
  lang := "zh"
  title := "概念与例题 · 除法是反向找因数"
  body := "x÷d 寻找乘 d 后得到 x 的数，要求 d 非零。除以正的小于一的数时，商可比被除数大。\n\n**例**　1 米可剪成四段各 1/4 米。1÷(1/4)＝4，可用 4×1/4＝1 验回。"

def level15 : Level := withMoves {
    id := "pm-18-15"
    title := "第 126B 关 · 同一商的两种问题"
    upstreamTitle := some "18.1｜定义"
    intro := "3/2 升水每瓶 1/4 升能装几瓶？若已知装了这么多瓶，反过来求每瓶多少。"
    conclusion := "不同的未知量对应不同的除法问题。"
    prelude := classroom
    challenge := challenge%  :
      ∃ bottles : Nat, ((bottles:Rat)*(1/4)=3/2) ∧
      ∃ each : Rat, bottles*each=3/2 := by
        pm_step bottles : Nat where (bottles:Rat)*(1/4)=3/2 using 6
        pm_finish each : Rat where bottles*each=3/2 using 1/4
    hints := #[hint "两次都写出份数乘每份量等于总量。", correction "两次都写出份数乘每份量等于总量。"]
    readings := #[concept18]
  } #[
    pick "求份数" "3" #[option "6", option "3", option "8"],
    pick "由份数反求每份量" "1/6" #[option "1/6", option "3/2", option "1/4"]
  ]

def level16 : Level := withMoves {
    id := "pm-18-16"
    title := "第 128D 关 · 量杯没有装到整杯"
    upstreamTitle := some "18.3–18.4｜应用"
    intro := "有 0.7 升，每满杯 0.2 升。先回答等于几杯的量，再回答实际能倒几杯满杯。"
    conclusion := "要看问题要求一个精确的比还是整数个容器。"
    prelude := classroom
    challenge := challenge%  :
      ∃ amount : Rat, (amount*0.2=0.7) ∧
      ∃ full : Nat, (full:Rat)≤amount ∧ amount<full+1 := by
        pm_step amount : Rat where amount*0.2=0.7 using 3.5
        pm_finish full : Nat where (full:Rat)≤amount ∧ amount<full+1 using 3
    hints := #[hint "数量可以是分数，满杯的个数取整。", correction "数量可以是分数，满杯的个数取整。"]
    readings := #[concept18]
  } #[
    pick "求总量相当于几杯" "3" #[option "3", option "4", option "3.5"],
    pick "只数装满的杯子" "4" #[option "7", option "3", option "4"]
  ]

def level17 : Level := withMoves {
    id := "pm-18-17"
    title := "第 130A 关 · 相同比例放大两量，商还相等"
    upstreamTitle := some "18.2–18.4｜定理"
    intro := "总长和每段长都乘同一个正数 k。用乘回去证明能分的段数保持不变。"
    conclusion := "除法同时换单位时要保持两量的倍率一致。"
    prelude := classroom
    context := #["x d k : Rat", "hd : d≠0", "hk : k≠0"]
    challenge := challenge% (x d k : Rat) (hd : d≠0) (hk : k≠0) :
      (x*k)/(d*k)=x/d := by
        have test : (x/d)*(d*k)=x*k := by rw [← Rat.mul_assoc, Rat.div_mul_cancel hd]
        have eq := congrArg (fun v : Rat => v/(d*k)) test
        simpa only [Rat.mul_div_cancel (fun h => (Rat.mul_eq_zero.mp h).elim hd hk : d*k≠0)] using eq.symm
    hints := #[hint "将候选商乘新每段长，看看是否得到新总量。", correction "将候选商乘新每段长，看看是否得到新总量。"]
    readings := #[concept18]
  } #[
    fact "两边同乘新每段长以检验商",
    fact "把乘回去的结果同除新单位",
    fact "用两个非零因子消去新单位"
  ] (wrongMoves := #[{id := "other", label := "只放大分子也保留商", code := "have bad : (6/2:Rat)=3/2 := by decide +kernel"}])

def world : World where
  id := "pm-18"
  title := "第18章　分数除法"
  group := "分数"
  description := "§18.1–18.6。用乘法反求，解释倒数、单位和商的大小。"
  prerequisites := #["pm-17"]
  levels := #[
    level01, level13, level15, level02, level07, level03, level08,
    level09, level11, level16, level04, level10, level12, level05,
    level17, level06, level14
  ]

end PrimaryMath.C18
