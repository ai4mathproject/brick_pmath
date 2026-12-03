import Game.Support
import Game.Chapters.C13

/-! 第14章　分数与小数加法 · §14.1–14.6。先统一份的大小，再加份数。 -/

namespace PrimaryMath.C14
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-14-1"
    title := "第 107 关 · 自己选择共同刻度"
    upstreamTitle := some "14.1"
    intro := "走 1/3 米再走 1/6 米，共几米？写为最简分数。"
    conclusion := "3/6＝1/2。"
    prelude := classroom
    challenge := challenge% :
      ∃ d : Nat, (0<d ∧ d%3=0 ∧ d%6=0) ∧
      ∃ a : Nat, (3*a=d) ∧
      ∃ b : Nat, (6*b=d) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer (((a+b:Nat):Rat)/d) := by
        pm_step d : Nat where 0<d ∧ d%3=0 ∧ d%6=0 using 6
        pm_step a : Nat where 3*a=d using d/3
        pm_step b : Nat where 6*b=d using d/6
        pm_finish answer : Nat × Nat where PMath.lowest answer (((a+b:Nat):Rat)/d) using (1,2)
    hints := #[hint "一份三分之一等于两份六分之一。", correction "用十二格的尺时，三分之一占四格，六分之一占两格。沿用六格尺上的格数会改变长度。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "加法在数轴上把两段路首尾接起来。若两种刻度不同，先细分到共同刻度。单位都是六分之一时，两个六分之一加一个六分之一共三个六分之一。"}
    ]
  } #[
    pick "挑一个能同时量两段的分母" "9" #[option "12", option "6", option "9"],
    pick "把三分之一换成新格数" "d" #[option "d/3" "把新分母均分三份，取一份", option "d" "取全部新格", option "2", option "4"],
    pick "把六分之一换成新格数" "d" #[option "d" "取全部新格", option "1", option "2", option "d/6" "把新分母均分六份，取一份"],
    pick "把合在一起的长度约到最简" "(3,6)" #[option "(2,9)" "2/9", option "(1,2)" "1/2", option "(3,6)" "3/6"]
  ] (alternatives := #[#["12", "4", "2", "(1,2)"]])
  (previous := some "refine ⟨1/2, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-14-2"
    title := "第 108 关 · 小数点对齐有何用"
    upstreamTitle := some "14.2"
    intro := "0.7＋0.08 等于多少？"
    conclusion := "小数点对齐使同一列表示同一单位。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, ((first:Rat)/100=0.7) ∧
      ∃ total : Nat, (total=first+8) ∧
      ∃ value : Rat, value=total/100 := by
        pm_step first : Nat where (first:Rat)/100=0.7 using 70
        pm_step total : Nat where total=first+8 using 78
        pm_finish value : Rat where value=total/100 using (total:Rat)/100
    hints := #[hint "把 0.7 写成 70 个百分之一。", correction "把 0.7 写成 70 个百分之一。"]
  } #[
    pick "把十分位换成百分位" "7" #[option "70", option "7", option "700"],
    pick "合并相同单位的小格" "15" #[option "15", option "708", option "78"],
    pick "读回小数" "(total:Rat)/10" #[option "total" "把格数直接当整数单位", option "(total:Rat)/100" "以百分之一为单位读回", option "(total:Rat)/10" "按十分位读"]
  ]
  (previous := some "refine ⟨0.78, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-14-3"
    title := "第 109 关 · 分数部分凑出一整"
    upstreamTitle := some "14.3"
    intro := "1 又 3/4 加上 1 又 1/2，结果是几又 1/4？"
    conclusion := "2＋5/4＝3 又 1/4。"
    prelude := classroom
    challenge := challenge% :
      ∃ quarters : Nat, ((quarters:Rat)/4=3/4+1/2) ∧
      ∃ carry : Nat, (4*carry+1=quarters) ∧
      ∃ whole : Nat, whole=1+1+carry := by
        pm_step quarters : Nat where (quarters:Rat)/4=3/4+1/2 using 5
        pm_step carry : Nat where 4*carry+1=quarters using 1
        pm_finish whole : Nat where whole=1+1+carry using 1+1+carry
    hints := #[hint "分数部分能凑出一个整。", correction "分数部分能凑出一个整。"]
  } #[
    pick "先数两段零头共有几个四分之一" "4" #[option "4", option "3", option "5"],
    pick "留下四分之一，换出几个整" "0" #[option "4", option "1", option "0"],
    pick "把换出的一整送入整数部分" "1+1" #[option "1+1+carry" "两份原整数加新凑出的整", option "1+1" "只算原整数", option "1+1+quarters" "把每个四分之一当一个整"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-14-4"
    title := "第 110 关 · 找到最小公分母"
    upstreamTitle := some "14.4–14.5"
    intro := "用最小公分母核对计算器：1/6＋1/4＝□/12。"
    conclusion := "结果小于 1；用分数可保留精确值。"
    prelude := classroom
    challenge := challenge% :
      ∃ d : Nat, (d=Nat.lcm 6 4) ∧
      ∃ a : Nat, (6*a=d) ∧
      ∃ top : Nat, top=a+d/4 ∧ (top:Rat)/d=1/6+1/4 := by
        pm_step d : Nat where d=Nat.lcm 6 4 using 12
        pm_step a : Nat where 6*a=d using 2
        pm_finish top : Nat where top=a+d/4 ∧ (top:Rat)/d=1/6+1/4 using 5
    hints := #[hint "分别换成 2 份和 3 份。", correction "分别换成 2 份和 3 份。"]
  } #[
    pick "挑六和四的最小公倍数" "24" #[option "10", option "12", option "24"],
    pick "把六分之一换为新单位" "6" #[option "2", option "6", option "3"],
    pick "加上四分之一的份数" "2" #[option "2", option "7", option "5"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-14-5"
    title := "第 111 关 · 新卡出现在哪一组"
    upstreamTitle := some "14.6"
    intro := "挑战：从 4 张不同卡选 2 张有 6 种。加一张新卡后，选 2 张有几种？"
    conclusion := "6＋4＝10，也等于 5!/(2!×3!)。把含阶乘的两个分数通分能验证同一递推。"
    prelude := classroom
    challenge := challenge% :
      ∃ withNew : Nat, (withNew=(List.range 4).length) ∧
      ∃ total : Nat, total=6+withNew ∧ 2*total=5*4 := by
        pm_step withNew : Nat where withNew=(List.range 4).length using 4
        pm_finish total : Nat where total=6+withNew ∧ 2*total=5*4 using 10
    hints := #[hint "不用新卡有 6 种；用新卡要从旧卡中选一张。", correction "不用新卡有 6 种；用新卡要从旧卡中选一张。"]
  } #[
    pick "选新卡后数另一张的选法" "5" #[option "4", option "5", option "6"],
    pick "合并用新卡和不用新卡的选法" "24" #[option "24", option "20", option "10"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-14-6"
    title := "第 112 关 · 阶乘先约再相加"
    upstreamTitle := some "14.6"
    intro := "挑战：把 4!/(2!×2!) 与 4!/(1!×3!) 相加，共有几种？"
    conclusion := "对应把“选新卡”和“不选新卡”两种互斥情形相加。"
    prelude := classroom
    challenge := challenge% :
      ∃ leftTerm : Nat, (leftTerm*(2*2)=4*3*2*1) ∧
      ∃ rightTerm : Nat, (rightTerm*(1*6)=4*3*2*1) ∧
      ∃ total : Nat, total=leftTerm+rightTerm := by
        pm_step leftTerm : Nat where leftTerm*(2*2)=4*3*2*1 using 6
        pm_step rightTerm : Nat where rightTerm*(1*6)=4*3*2*1 using 4
        pm_finish total : Nat where total=leftTerm+rightTerm using 10
    hints := #[hint "先在每个分数中约掉阶乘，或用公分母 2!×3!。", correction "先在每个分数中约掉阶乘，或用公分母 2!×3!。"]
  } #[
    pick "在第一项里约掉两个阶乘" "12" #[option "12", option "4", option "6"],
    pick "在第二项里约掉两个阶乘" "6" #[option "12", option "4", option "6"],
    pick "合计两类选法" "24" #[option "10", option "24", option "20"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-14-7"
    title := "第 113 关 · 同单位的份数为何能相加"
    upstreamTitle := some "14.1、14.4"
    intro := "若 a、b 都数同一长度为 u 的小格，证明 a 格加 b 格恰是 a＋b 格。"
    conclusion := "通分就是先找同样大小的小格，再应用这条运算律。"
    prelude := classroom
    context := #["a b u : Nat"]
    challenge := challenge% (a b u : Nat) :
      a*u+b*u=(a+b)*u := by
        exact (Nat.add_mul a b u).symm
    hints := #[hint "把一个总份数拆回两段。", correction "共同单位保留，份数相加。"]
  } #[
    fact "把总份数分回前后两组"
  ] (wrongMoves := #[{id := "other", label := "把份数相乘", code := "have multiply : a*u+b*u=(a*b)*u := by omega"}])

def level08 : Level := withMoves {
    id := "pm-14-8"
    title := "第 107A 关 · 五分之一的格子怎样相接"
    upstreamTitle := some "14.1"
    intro := "每一步都是五分之一。先走三步，接着分别试“再走零步”“再走两步”“再走四步”。给三个终点读数。"
    conclusion := "加零留在原点位，3/5 加 2/5 恰好到一，再加的是 4/5 时终点会越过一。"
    prelude := classroom
    challenge := challenge%  :
      ∃ stay : Rat, (stay=3/5+0 ∧ PMath.Mark 3 5 stay) ∧
      ∃ whole : Rat, (whole=stay+2/5 ∧ PMath.Mark 5 5 whole) ∧
      ∃ last : Rat, last=stay+4/5 ∧ PMath.Mark 7 5 last := by
        pm_step stay : Rat where stay=3/5+0 ∧ PMath.Mark 3 5 stay using 3/5
        pm_step whole : Rat where whole=stay+2/5 ∧ PMath.Mark 5 5 whole using 1
        pm_finish last : Rat where last=stay+4/5 ∧ PMath.Mark 7 5 last using 7/5
    hints := #[hint "每一小格的长度从头到尾相同，只需要数过了多少格。", correction "走到一整后，下一格依旧是五分之一。留意是否把分母也加了起来。"]
  } #[
    pick "标原地停留后的点" "0" #[option "3/10", option "3/5", option "0"],
    pick "把单位线补满" "5/10" #[option "1", option "5/10", option "2/5"],
    pick "走过一整仍用同一刻度" "7/10" #[option "7/10", option "1/5", option "7/5"]
  ]

def level09 : Level := withMoves {
    id := "pm-14-9"
    title := "第 110A 关 · 从共同尺推出异分母加法公式"
    upstreamTitle := some "14.1、14.4"
    intro := "已经会算 1/3＋1/6。现在只知道两段分别长 a/b 和 c/d。把两段首尾相接，在一把共同尺上数总格数，证明和为 (a×d＋c×b)/(b×d)。"
    conclusion := "异分母加法先统一刻度，再把两段的格数相加。同分母时可以直接用原来的尺。"
    prelude := C13.gridEnv
    context := #["a b c d : Nat", "x y : Rat", "hx : PMath.Mark a b x", "hy : PMath.Mark c d y"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x+y = ((a*d+c*b : Nat) : Rat) / ((b*d : Nat) : Rat) := by
        obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
        apply PMath.readMark
        refine ⟨left.1, ?_⟩
        rw [Rat.add_mul, left.2, right.2]
        exact (Rat.natCast_add _ _).symm
    hints := #[hint "取每单位 b×d 格。第一段和第二段各占几格？拼接后，一小格的长度会改变吗？", correction "分子相加前，两边所数的单位必须一致。分母记的是每单位的格子数。"]
  } #[
    fact "取两段在共同尺上的读数",
    fact "把等于这个分数化为检查总格数",
    fact "给合并后的线段沿用同一把尺",
    fact "把总长度换成两段各自的格数",
    fact "合成分子，保持分母"
  ] (wrongMoves := #[{id := "other", label := "把两分子、两分母各自直接相加", code := "have rule : (1/2+1/3 : Rat) = 2/5 := by decide +kernel"}])

def level10 : Level := withMoves {
    id := "pm-14-10"
    title := "第 113A 关 · 为什么分数加法可以换位、换括号"
    upstreamTitle := some "14.1"
    intro := "把任意三条分数长的纸带放到同一把尺上。用整格数的运算律证明，交换前两条的位置，或改变三条的拼接次序，都有相同的总长度。"
    conclusion := "任意分数的加法都有交换律和结合律，依据是同一单位下的整数格数也有这两条律。"
    prelude := classroom
    context := #["x y z : Rat"]
    challenge := challenge% (x y z : Rat) :
      x+y=y+x ∧ (x+y)+z=x+(y+z) := by
        obtain ⟨q,a,b,c,hq,rfl,rfl,rfl⟩ := PMath.threeOnOneGrid x y z
        constructor
        simp only [PMath.joinTicks _ _ hq]
        exact congrArg (fun n => mkRat n q) (Int.add_comm a b)
        simp only [PMath.joinTicks _ _ hq]
        exact congrArg (fun n => mkRat n q) (Int.add_assoc a b c)
    hints := #[hint "每单位 q 格，三条分别数到 a、b、c。相加只改变上方的格数，q 始终相同。", correction "换位是交换加数，换括号是改变先合并哪两段。这是两份不同的证明。"]
  } #[
    fact "给三段选一把共同尺",
    fact "分别处理换位和换括号",
    fact "把交换两边的和都读成同尺格数",
    fact "交换整数格数后贴回同一把尺",
    fact "把三段的拼接也读成同尺格数",
    fact "用整数加法的结合律移动括号"
  ] (wrongMoves := #[{id := "other", label := "把换位直接照搬给减法", code := "have swap : (3/4-1/4 : Rat)=1/4-3/4 := by decide +kernel"}])

def level11 : Level := withMoves {
    id := "pm-14-11"
    title := "第 107B 关 · 同分母为何保持原刻度"
    upstreamTitle := some "14.1"
    intro := "两张读数卡已有同一正分母 q，各读 a 格和 b 格。直接证明两段相接是 (a＋b)/q，再把第二段换成零长度，验证相接后位置不变。"
    conclusion := "同分母加法只加分子。这条规律也解释了加上零长度为什么仍是原数。"
    prelude := classroom
    context := #["a b q : Nat", "x y : Rat", "hx : PMath.Mark a q x", "hy : PMath.Mark b q y"]
    challenge := challenge% {a b q : Nat} {x y : Rat} (hx : PMath.Mark a q x) (hy : PMath.Mark b q y) :
      x+y=((a+b : Nat) : Rat)/q ∧ x+0=x := by
        constructor
        apply PMath.readMark; refine ⟨hx.1, ?_⟩
        rw [Rat.add_mul, hx.2, hy.2, Rat.natCast_add]
        have still : PMath.Mark a q (x+0) := ⟨hx.1, by rw [Rat.add_mul, Rat.zero_mul, Rat.add_zero, hx.2]⟩
        exact (PMath.readMark still).trans (PMath.readMark hx).symm
    hints := #[hint "每单位 q 格从头到尾相同。把总长乘 q 就能分别数出两段，再合并格数。", correction "若再把分母也加起来，就换了一把格子更小的尺，而分子还在数旧尺的格子。"]
  } #[
    fact "分别查两段相接和接零长度",
    fact "用旧刻度检验新的分数",
    fact "总格数等于前后两段的格数相加",
    fact "接上零长度后再量一次",
    fact "读数相同就回到同一点"
  ] (wrongMoves := #[{id := "other", label := "拼好后把同一个分母也加倍", code := "have wrong : (1/5+2/5:Rat)=3/10 := by decide +kernel"}])

private def concept14 : Reading where
  lang := "zh"
  title := "概念与例题 · 分数相加的单位"
  body := "分母说明一份的大小。先用共同刻度量两段，再加总份数。\n\n**例**　1/2＋1/8 可以都用八分之一量。半段占四格，另一段占一格，总长为 5/8。"

private def concept14C : Reading where
  lang := "zh"
  title := "概念与例题 · 选取与重复计数"
  body := "数选择方案时，要先说明是否区分次序。若每一种方案都被重复数了同样多次，可以除以这个次数。\n\n**例**　从三张不同卡选两张，先后拿共有 3×2 种。每一对无序卡出现两次，所以实际有三对。"

def level12 : Level := withMoves {
    id := "pm-14-12"
    title := "第 107C 关 · 一整减去余下的小段"
    upstreamTitle := some "14.1｜例题"
    intro := "一根单位线涂了 5/8，先把空的部分补出来，再把原来和新增部分都换成十六分之一。"
    conclusion := "互补分数在任意相同刻度上都会凑成一整。"
    prelude := classroom
    challenge := challenge%  :
      ∃ rest : Rat, (5/8+rest=1) ∧
      ∃ cells : Nat, ((cells:Rat)/16)=rest ∧ cells+10=16 := by
        pm_step rest : Rat where 5/8+rest=1 using 3/8
        pm_finish cells : Nat where ((cells:Rat)/16)=rest ∧ cells+10=16 using 6
    hints := #[hint "补足是寻找加法缺项。", correction "补足是寻找加法缺项。"]
    readings := #[concept14]
  } #[
    pick "求未涂部分" "5/8" #[option "3/8", option "5/8", option "3/16"],
    pick "把新涂部分改用细尺" "3" #[option "3", option "8", option "6"]
  ]

def level13 : Level := withMoves {
    id := "pm-14-13"
    title := "第 109A 关 · 接三段绳先把谁配一起"
    upstreamTitle := some "14.3–14.4｜应用"
    intro := "三段绳分别长 2 又 3/7 米、1/5 米、4/7 米。先挑两段凑整，再算总长。"
    conclusion := "换序分组可以让分数加法先凑整。"
    prelude := classroom
    challenge := challenge%  :
      ∃ pair : Rat, (pair=(2+3/7)+4/7) ∧
      ∃ total : Rat, total=pair+1/5 := by
        pm_step pair : Rat where pair=(2+3/7)+4/7 using 3
        pm_finish total : Rat where total=pair+1/5 using 16/5
    hints := #[hint "检查哪些零头用同一把尺且合起来为一。", correction "检查哪些零头用同一把尺且合起来为一。"]
    readings := #[concept14]
  } #[
    pick "把七分位两段先接好" "2" #[option "2", option "1", option "3"],
    pick "给整段加剩余" "4/5" #[option "18/7", option "16/5", option "4/5"]
  ]

def level14 : Level := withMoves {
    id := "pm-14-14"
    title := "第 110B 关 · 只通分其中一个加数"
    upstreamTitle := some "14.4｜反例"
    intro := "同伴说 1/4＋1/6＝(3＋1)/12。先查第二段应占多少格，再纠正分子。"
    conclusion := "分母一旦改变，每个加数都要重新数格。"
    prelude := classroom
    challenge := challenge%  :
      ∃ b : Nat, (6*b=12) ∧
      ∃ top : Nat, top=3+b ∧ (top:Rat)/12=1/4+1/6 := by
        pm_step b : Nat where 6*b=12 using 2
        pm_finish top : Nat where top=3+b ∧ (top:Rat)/12=1/4+1/6 using 5
    hints := #[hint "两段都换到十二分位。", correction "两段都换到十二分位。"]
    readings := #[concept14]
  } #[
    pick "修正第二个分子" "1" #[option "6", option "2", option "1"],
    pick "合计共同刻度" "4" #[option "5", option "4", option "7"]
  ]

def level15 : Level := withMoves {
    id := "pm-14-15"
    title := "第 113B 关 · 阶乘分母里的消去"
    upstreamTitle := some "14.6｜应用"
    intro := "从 6 张卡选 2 张。先数有先后的选法，再去掉交换两张产生的重复。"
    conclusion := "除以 2 的理由来自重复次数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ ordered : Nat, (ordered=6*5) ∧
      ∃ pairs : Nat, 2*pairs=ordered := by
        pm_step ordered : Nat where ordered=6*5 using 30
        pm_finish pairs : Nat where 2*pairs=ordered using 15
    hints := #[hint "每个无序对对应两种先后顺序。", correction "每个无序对对应两种先后顺序。"]
    readings := #[concept14C]
  } #[
    pick "数有序选择" "36" #[option "30", option "36", option "12"],
    pick "还原无序对" "30" #[option "30", option "10", option "15"]
  ]

def level16 : Level := withMoves {
    id := "pm-14-16"
    title := "第 109B 关 · 带分数的整数部分可以先合并"
    upstreamTitle := some "14.3｜性质"
    intro := "两段长分别写作整数部分 i、j 与零头 x、y。证明合计时可以先合整数部分。"
    conclusion := "带分数的加法可以先分开处理再归一。"
    prelude := classroom
    context := #["i j x y : Rat"]
    challenge := challenge% (i j x y : Rat) :
      (i+x)+(j+y)=(i+j)+(x+y) := by
        rw [Rat.add_assoc i x]
        rw [Rat.add_left_comm x j, ← Rat.add_assoc]
    hints := #[hint "用交换和结合移动中间的两项。", correction "用交换和结合移动中间的两项。"]
    readings := #[concept14]
  } #[
    fact "把第一对括号展开",
    fact "交换中间两段的次序"
  ] (wrongMoves := #[{id := "other", label := "把两个零头相乘", code := "have bad : (1/2+1/3:Rat)=(1/2)*(1/3) := by decide +kernel"}])

def world : World where
  id := "pm-14"
  title := "第14章　分数与小数加法"
  group := "分数"
  description := "§14.1–14.6。先统一份的大小，再加份数。"
  prerequisites := #["pm-13"]
  levels := #[
    level01, level08, level11, level12, level02, level03, level13,
    level16, level04, level09, level14, level05, level06, level07,
    level10, level15
  ]

end PrimaryMath.C14
