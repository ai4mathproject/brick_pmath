import Game.Support

/-! 第17章　分数与小数乘法 · §17.1–17.5。先取一部分，再画面积，最后判断乘积范围。 -/

namespace PrimaryMath.C17
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-17-1"
    title := "第 121 关 · 取一个分数的几分之几"
    upstreamTitle := some "17.1"
    intro := "2/3 的 3/5 是多少？"
    conclusion := "乘积分子相乘、分母相乘，再约分。"
    prelude := classroom
    challenge := challenge% :
      ∃ unit : Rat, (5*unit=2/3) ∧
      ∃ value : Nat × Nat, PMath.lowest value (3*unit) := by
        pm_step unit : Rat where 5*unit=2/3 using 2/15
        pm_finish value : Nat × Nat where PMath.lowest value (3*unit) using (2,5)
    hints := #[hint "把 2/3 分五份取三份。", correction "把 2/3 分五份取三份。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "“某个量的三分之二”是把那个量均分三份再取两份。在单位正方形中沿横、纵方向分别等分，重叠区域的面积也能读出两个分数的乘积。"}
    ]
  } #[
    pick "把三分之二均分成五份" "1/5" #[option "1/5", option "2/5", option "2/15"],
    pick "取三份并约分" "(6,15)" #[option "(2,15)" "2/15", option "(2,5)" "2/5", option "(6,15)" "6/15"]
  ]
  (previous := some "refine ⟨2/5, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-17-2"
    title := "第 122 关 · 小数点阵的面积单位"
    upstreamTitle := some "17.2"
    intro := "0.3×0.4 等于几？"
    conclusion := "有 12 个小格。"
    prelude := classroom
    challenge := challenge% :
      ∃ cells : Nat, (cells=3*4) ∧
      ∃ cellArea : Rat, (100*cellArea=1) ∧
      ∃ area : Rat, area=cells*cellArea ∧ area=0.3*0.4 := by
        pm_step cells : Nat where cells=3*4 using 12
        pm_step cellArea : Rat where 100*cellArea=1 using 1/100
        pm_finish area : Rat where area=cells*cellArea ∧ area=0.3*0.4 using cells*cellArea
    hints := #[hint "用十分之一作边长，小格面积是百分之一。", correction "用十分之一作边长，小格面积是百分之一。"]
  } #[
    pick "数阴影中的小格" "7" #[option "1", option "12", option "7"],
    pick "确定每小格占单位面积多少" "1/10" #[option "1/100", option "1/10", option "1"],
    pick "按小格数换成面积" "(cells:Rat)/10" #[option "(cells:Rat)/10" "小格数乘一条边长", option "cells" "把小格当单位面积", option "cells*cellArea" "小格数乘每格面积"]
  ]
  (previous := some "refine ⟨0.12, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-17-3"
    title := "第 123 关 · 用面积解释分数乘法"
    upstreamTitle := some "17.3"
    intro := "长 3/4 米、宽 2/3 米的矩形，面积为几平方米？最后把图上的两个分数换成一般的分子、正分母，证明格数给出的乘积公式。"
    conclusion := "目标占 12 格中的 6 格。"
    prelude := classroom
    challenge := challenge% :
      ∃ wholeCells : Nat, (wholeCells=4*3) ∧
      ∃ shade : Nat, (shade=3*2) ∧
      ∃ area : Rat, (area=(shade:Rat)/wholeCells ∧ area=(3/4)*(2/3)) ∧
      (∀ (a c : Int) (b d : Nat), 0<b → 0<d → (Rat.divInt a b)*(Rat.divInt c d)=Rat.divInt (a*c) ((b:Int)*d)) := by
        pm_step wholeCells : Nat where wholeCells=4*3 using 12
        pm_step shade : Nat where shade=3*2 using 6
        pm_step area : Rat where area=(shade:Rat)/wholeCells ∧ area=(3/4)*(2/3) using 1/2
        intro a c b d _hb _hd
        exact Rat.divInt_mul_divInt a c
    hints := #[hint "在单位方格中分出 4 列、3 行。", correction "在单位方格中分出 4 列、3 行。"]
  } #[
    pick "把单位正方形分栏分行" "7" #[option "12", option "7", option "6"],
    pick "计算重叠的阴影格数" "5" #[option "5", option "12", option "6"],
    pick "写出阴影占整个方形的份额" "6/7" #[option "3/4", option "1/2", option "6/7"],
    fact "给横向和纵向的等分各自命名",
    fact "横纵份数分别相乘，得到阴影格数与总格数"
  ]
  (previous := some "refine ⟨1/2, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-17-4"
    title := "第 124 关 · 留下的是哪一份"
    upstreamTitle := some "17.4–17.5"
    intro := "水箱原有 15 升，取出原水量的 2/5，剩几升？"
    conclusion := "保留 3/5，乘小于 1 的正数会缩小。"
    prelude := classroom
    challenge := challenge% :
      ∃ kept : Rat, (kept+2/5=1) ∧
      ∃ water : Rat, water=15*kept := by
        pm_step kept : Rat where kept+2/5=1 using 3/5
        pm_finish water : Rat where water=15*kept using 15*kept
    hints := #[hint "先判断留下的比例，再乘原量。", correction "先判断留下的比例，再乘原量。"]
  } #[
    pick "先选留下的比例" "2/5" #[option "2/5", option "5/2", option "3/5"],
    pick "把留下的比例应用到原水量" "15*(1-kept)" #[option "15/kept" "用除法把量放大", option "15*kept" "用原量乘留下比例", option "15*(1-kept)" "求拿走的量"]
  ]
  (previous := some "refine ⟨9, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-17-5"
    title := "第 125 关 · 比原数多出多少"
    upstreamTitle := some "17.4"
    intro := "给正数 3/5 乘 4/3。结果比原数多几？"
    conclusion := "乘数比 1 大多少决定相对变化。"
    prelude := classroom
    challenge := challenge% :
      ∃ extra : Rat, (1+extra=4/3) ∧
      ∃ gain : Rat, gain=extra*(3/5) ∧ gain+3/5=(3/5)*(4/3) := by
        pm_step extra : Rat where 1+extra=4/3 using 1/3
        pm_finish gain : Rat where gain=extra*(3/5) ∧ gain+3/5=(3/5)*(4/3) using 1/5
    hints := #[hint "多出的部分是原量的三分之一。", correction "多出的部分是原量的三分之一。"]
  } #[
    pick "把倍率拆成一倍和多出的部分" "3/4" #[option "4/3", option "1/3", option "3/4"],
    pick "用多出的比例乘原量" "1/3" #[option "1/5", option "1/3", option "4/5"]
  ]
  (previous := some "refine ⟨1/5, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-17-6"
    title := "第 122A 关 · 零份、一份与先约后乘"
    upstreamTitle := some "17.1–17.2"
    intro := "一段长 7/12 米，先分别取它的零倍和一倍。再算它的 18/35 倍，这次先在两个分数之间约去公因子。"
    conclusion := "零倍给零，一倍保留原长。交叉约分把最后一个积化成 (1×3)/(2×5)，结果为 3/10。"
    prelude := classroom
    challenge := challenge%  :
      ∃ zero : Rat, (zero=0*(7/12)) ∧
      ∃ one : Rat, (one=1*(7/12)) ∧
      ∃ red : Nat × Nat, (red.1*6=18 ∧ red.2*6=12) ∧
      ∃ value : Nat × Nat, PMath.lowest value ((red.1:Rat)/(5*red.2)) ∧ PMath.lowest value (one*(18/35)) := by
        pm_step zero : Rat where zero=0*(7/12) using 0
        pm_step one : Rat where one=1*(7/12) using 7/12
        pm_step red : Nat × Nat where red.1*6=18 ∧ red.2*6=12 using (3,2)
        pm_finish value : Nat × Nat where PMath.lowest value ((red.1:Rat)/(5*red.2)) ∧ PMath.lowest value (one*(18/35)) using (3,10)
    hints := #[hint "把积写成 (7×18)/(12×35)。可将 7 和 35 同除以 7，再把 18 和 12 同除以 6。", correction "每次约去的因子要同时出现在总分子和总分母。保留各因子的上下位置。"]
  } #[
    pick "取零倍" "7/12" #[option "0", option "7/12", option "1"],
    pick "取一倍" "1" #[option "1", option "12/7", option "7/12"],
    pick "约掉十八和十二的公因子六" "(2,3)" #[option "(3,6)" "上三下六", option "(3,2)" "上三下二", option "(2,3)" "上二下三"],
    pick "合并剩下的因子并验算" "(3,7)" #[option "(3,10)" "3/10", option "(3,7)" "3/7", option "(9,30)" "9/30"]
  ]

def level07 : Level := withMoves {
    id := "pm-17-7"
    title := "第 123A 关 · 用小格推导分数乘积"
    upstreamTitle := some "17.1–17.3"
    intro := "宽 x＝a/b，长 y＝c/d。把一个单位正方形分成 b 列、d 行。用两条边记录的小格数，证明面积是 (a×c)/(b×d)。"
    conclusion := "分子相乘数出覆盖的小格，分母相乘决定每一格的面积。这也说明为什么能先在总分子与总分母之间约分。"
    prelude := classroom
    context := #["a b c d : Nat", "x y : Rat", "hx : PMath.Mark a b x", "hy : PMath.Mark c d y"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x*y = ((a*c : Nat) : Rat) / ((b*d : Nat) : Rat) := by
        apply PMath.readMark; refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
        simp only [Rat.natCast_mul]
        have grid : x*y*((b:Rat)*d)=(x*b)*(y*d) := PMath.groupRectangle _ _ _ _
        rw [grid, hx.2, hy.2]
    hints := #[hint "总共有 b×d 个单位小格。用它量面积时，把 x 与 b 放在一起，把 y 与 d 放在一起。", correction "阴影横向格数与纵向格数相乘。全部小格的个数也要相乘。"]
  } #[
    fact "用总小格数作面积的刻度",
    fact "拆开横向、纵向的格数",
    fact "把每个边长与自己的刻度配在一起",
    fact "读出两边各覆盖的格数"
  ] (wrongMoves := #[{id := "other", label := "把横纵小格数改成相加", code := "have rule : ((1/2)*(1/3):Rat)=2/5 := by decide +kernel"}])

def level08 : Level := withMoves {
    id := "pm-17-8"
    title := "第 124A 关 · 看出共同因数再巧算"
    upstreamTitle := some "17.2–17.3"
    intro := "两段丝带各长 7/11 米。取第一段的 5/8 和第二段的 3/8，接起来有多长？再试 4/9 × 7/8 × 9/4，自己寻找一对互为倒数的因数。"
    conclusion := "一题用分配律合并同样的长度，另一题用交换律和结合律先消去倒数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ factor : Rat, (factor=5/8+3/8) ∧
      ∃ sum : Rat, (sum=(7/11)*factor ∧ sum=(7/11)*(5/8)+(7/11)*(3/8)) ∧
      ∃ mid : Rat, (mid=(4/9)*(9/4)) ∧
      ∃ product : Rat, product=mid*(7/8) ∧ product=(4/9)*(7/8)*(9/4) := by
        pm_step factor : Rat where factor=5/8+3/8 using 1
        pm_step sum : Rat where sum=(7/11)*factor ∧ sum=(7/11)*(5/8)+(7/11)*(3/8) using 7/11
        pm_step mid : Rat where mid=(4/9)*(9/4) using 1
        pm_finish product : Rat where product=mid*(7/8) ∧ product=(4/9)*(7/8)*(9/4) using 7/8
    hints := #[hint "第一题把 7/11 当成相同的一段。第二题先让 4/9 和 9/4 放在一起。", correction "第一题相加的是两种份数，第二题相乘的是一对倒数。两种方法都能出现 1。"]
  } #[
    pick "合并相同长度的份数" "8/16" #[option "15/64", option "1", option "8/16"],
    pick "乘回共同的一段" "14/11" #[option "7/11", option "14/11", option "1"],
    pick "将第一和第三个因数配在一起" "0" #[option "0", option "16/81", option "1"],
    pick "用一倍还原中间因数" "1" #[option "8/7", option "7/8", option "1"]
  ]

def level09 : Level := withMoves {
    id := "pm-17-9"
    title := "第 124B 关 · 矩形转向与三因数分组"
    upstreamTitle := some "17.1–17.2"
    intro := "两条分数边围成的矩形转九十度，面积怎样变？再看三个分数相乘，证明两种括号写法也相等。"
    conclusion := "分数乘法的交换律、结合律继承了格数相乘的对应规律。"
    prelude := classroom
    context := #["x y z : Rat"]
    challenge := challenge% (x y z : Rat) :
      x*y=y*x ∧ (x*y)*z=x*(y*z) := by
        obtain ⟨q,a,b,c,_hq,rfl,rfl,rfl⟩ := PMath.threeOnOneGrid x y z
        constructor
        simp only [Rat.mkRat_mul_mkRat]
        rw [Int.mul_comm a b]
        simp only [Rat.mkRat_mul_mkRat]
        rw [Int.mul_assoc, Nat.mul_assoc]
    hints := #[hint "把三个数写在共同刻度上。每次相乘分别乘分子、分母，最后只需对整数因数换位或分组。", correction "面积用两个方向的小格数相乘。交换边长时，分子和分母都要按同一乘法公式处理。"]
  } #[
    fact "给任意三个数换成同一刻度",
    fact "分别说明转向和改变分组",
    fact "把矩形面积读成分子积和分母积",
    fact "交换整数格数的顺序",
    fact "把三因数乘积逐层展开",
    fact "分别对分子和分母重新分组"
  ] (wrongMoves := #[{id := "other", label := "让同分母乘法也保留原分母", code := "have rule : (2/5:Rat)*(3/5)=(2*3)/5 := by decide +kernel"}])

def level10 : Level := withMoves {
    id := "pm-17-10"
    title := "第 124C 关 · 切开矩形为什么得到分配律"
    upstreamTitle := some "17.1–17.3"
    intro := "用一道竖线把宽 y＋z 的矩形切成两块，两块的高同为 x。证明 x×(y＋z)＝x×y＋x×z 对任意分数都成立。"
    conclusion := "两个小矩形的格数相加，恰好是整张矩形的格数。倒着使用这条规律就能提取共同因数。"
    prelude := classroom
    context := #["x y z : Rat"]
    challenge := challenge% (x y z : Rat) :
      x*(y+z)=x*y+x*z := by
        obtain ⟨q,a,b,c,hq,rfl,rfl,rfl⟩ := PMath.threeOnOneGrid x y z
        rw [PMath.joinTicks b c hq]; simp only [Rat.mkRat_mul_mkRat]
        rw [PMath.joinTicks _ _ (Nat.mul_pos hq hq)]
        rw [Int.mul_add]
    hints := #[hint "选一个共同刻度 q。两块的面积都用 q×q 个小格作单位，比较它们的分子。", correction "切开后，两块都保留原来的高 x。第二块也要乘 x。"]
  } #[
    fact "把三条边放在一把共同尺上",
    fact "先拼宽，再对每个矩形算格数",
    fact "把两块面积按同样大小的小格合并",
    fact "用整数格数的分配律补完拼图"
  ] (wrongMoves := #[{id := "other", label := "让第二块丢掉共同的高", code := "have rule : (2/3 : Rat)*(1/4+1/2)=(2/3)*(1/4)+1/2 := by decide +kernel"}])

def level11 : Level := withMoves {
    id := "pm-17-11"
    title := "第 125A 关 · 乘积变大还是变小"
    upstreamTitle := some "17.4"
    intro := "把正长度 x 放大或缩小 k 倍。证明比较 x×k 与 x，等价于比较 k 与 1。想一想为什么长度为零时不能作严格比较。"
    conclusion := "对正量，乘小于一的正分数会缩小，乘大于一的数会放大，乘一不改变长度。"
    prelude := classroom
    context := #["x k : Rat", "positive : 0<x"]
    challenge := challenge% (x k : Rat) (positive : 0<x) :
      (x*k<x ↔ k<1) ∧ (x<x*k ↔ 1<k) ∧ x*1=x := by
        constructor
        simpa only [Rat.mul_one] using (Rat.mul_lt_mul_left (a:=k) (b:=1) positive)
        constructor
        simpa only [Rat.mul_one] using (Rat.mul_lt_mul_left (a:=1) (b:=k) positive)
        exact Rat.mul_one x
    hints := #[hint "把原长写成 x×1。在两端同时使用同一个正倍数会保留顺序，也可以把这个倍数消去。", correction "正长度的条件很重要。若 x＝0，无论 k 取多少，两边都是零。"]
  } #[
    fact "把缩小和放大分开",
    fact "用正长度消去共同倍数，检验缩小",
    fact "再分别检查大于一和等于一",
    fact "交换比较的两端，检验放大",
    fact "恢复一倍的原长"
  ] (wrongMoves := #[{id := "other", label := "对零长度也宣称只要乘二就严格变大", code := "have bigger : (0:Rat)<0*2 := by decide +kernel"}])

def level12 : Level := withMoves {
    id := "pm-17-12"
    title := "第 125B 关 · 为什么乘零得零、乘一保持原数"
    upstreamTitle := some "17.1–17.2"
    intro := "前面已经用 7/12 试过零倍和一倍。现在让 x 是任意分数。用分配律比较零份与两组零份，然后用分数乘积公式检查一份。"
    conclusion := "零和一在分数乘法中的作用由分配律、加法消去和分数乘积公式解释。"
    prelude := classroom
    context := #["x : Rat"]
    challenge := challenge% (x : Rat) :
      x*0=0 ∧ x*1=x := by
        have same : x*0+x*0=x*0 := by rw [← Rat.mul_add, Rat.zero_add]
        have zero : x*0=0 := Rat.add_left_cancel (x*0) (same.trans (Rat.add_zero _).symm)
        refine ⟨zero, ?_⟩
        rw [← Rat.mkRat_self x, show (1:Rat)=mkRat 1 1 by decide +kernel]
        rw [Rat.mkRat_mul_mkRat, Int.mul_one, Nat.mul_one]
    hints := #[hint "把两个 x×0 拼在一起，提出共同因数 x。若多拼一组仍得原量，那组的大小是多少？", correction "第一部分用等量消去法。第二部分把 1 写成 1/1，分子和分母都只乘了 1。"]
  } #[
    fact "两组零份相加仍是一组零份",
    fact "从两端拿走相同的一组",
    fact "交出零倍的证明，留下乘一的检验",
    fact "把 x 和一都换成分数牌",
    fact "分子、分母各乘一后保持原牌"
  ] (wrongMoves := #[{id := "other", label := "把加零的规律搬到乘零", code := "have wrong : (2/7*0:Rat)=2/7 := by decide +kernel"}])

private def concept17 : Reading where
  lang := "zh"
  title := "概念与例题 · 两种方向的等分"
  body := "求一个量的 c/d 表示把该量均分为 d 份再取 c 份。在单位方形上也可用两个方向的刻度表示乘法。\n\n**例**　把 1/2 米均分三份，每份 1/6 米。取两份有 1/3 米，因此 (1/2)×(2/3)＝1/3。"

def level13 : Level := withMoves {
    id := "pm-17-13"
    title := "第 121A 关 · 一个量的零倍和一半"
    upstreamTitle := some "17.1｜定义"
    intro := "有 3/8 米纸带。取两份同样大的半条应拼回原带，取零份应留下怎样的长度？"
    conclusion := "分数乘法也可描述从原量选取的比例。"
    prelude := classroom
    challenge := challenge%  :
      ∃ half : Rat, (half+half=3/8) ∧
      ∃ none : Rat, none=0*half := by
        pm_step half : Rat where half+half=3/8 using 3/16
        pm_finish none : Rat where none=0*half using 0
    hints := #[hint "用份数和每份量区别两种动作。", correction "用份数和每份量区别两种动作。"]
    readings := #[concept17]
  } #[
    pick "沿原带平分" "3/8" #[option "3/8", option "1/2", option "3/16"],
    pick "取零份" "3/16" #[option "1", option "0", option "3/16"]
  ]

def level14 : Level := withMoves {
    id := "pm-17-14"
    title := "第 123B 关 · 把一张面积图转过来"
    upstreamTitle := some "17.3｜例题"
    intro := "一个单位正方形划成 5 行 6 列，涂其中 2 行与 3 列的重叠部分。先求重叠格数，再读面积。"
    conclusion := "两个分数相乘可以同时用两种方向的等分来解释。"
    prelude := classroom
    challenge := challenge%  :
      ∃ shaded : Nat, (shaded=2*3) ∧
      ∃ size : Rat, size*30=shaded ∧ size=(2/5)*(3/6) := by
        pm_step shaded : Nat where shaded=2*3 using 6
        pm_finish size : Rat where size*30=shaded ∧ size=(2/5)*(3/6) using 1/5
    hints := #[hint "转动图纸不会改变已经涂过的面积。", correction "转动图纸不会改变已经涂过的面积。"]
    readings := #[concept17]
  } #[
    pick "数交叉覆盖的格子" "5" #[option "11", option "6", option "5"],
    pick "写占单位面积的比例" "1/6" #[option "1/5", option "1/6", option "2/3"]
  ]

def level15 : Level := withMoves {
    id := "pm-17-15"
    title := "第 125C 关 · 乘一个正数总会放大吗"
    upstreamTitle := some "17.4｜反例"
    intro := "把 6/7 分别乘 7/6 和 6/7，比较两次结果与原量。"
    conclusion := "选择倍率时要比较乘数与一。"
    prelude := classroom
    challenge := challenge%  :
      ∃ up : Rat, (up=(6/7)*(7/6) ∧ up>6/7) ∧
      ∃ down : Rat, down=(6/7)*(6/7) ∧ down<6/7 := by
        pm_step up : Rat where up=(6/7)*(7/6) ∧ up>6/7 using 1
        pm_finish down : Rat where down=(6/7)*(6/7) ∧ down<6/7 using 36/49
    hints := #[hint "先判断乘数在一的哪边。", correction "先判断乘数在一的哪边。"]
    readings := #[concept17]
  } #[
    pick "使用大于一的倍率" "36/49" #[option "1", option "36/49", option "6/7"],
    pick "使用小于一的倍率" "1" #[option "1", option "12/14", option "36/49"]
  ]

def level16 : Level := withMoves {
    id := "pm-17-16"
    title := "第 123C 关 · 把一个长方形再放大一倍"
    upstreamTitle := some "17.1–17.4｜性质"
    intro := "一边不动，另一边由 y 变成 y＋y。证明新面积等于两块旧面积之和。再用它核对“只多一条边长”的错法。"
    conclusion := "只放大一个方向，面积随这个方向同比改变。"
    prelude := classroom
    context := #["x y : Rat"]
    challenge := challenge% (x y : Rat) :
      x*(y+y)=x*y+x*y := by
        exact Rat.mul_add x y y
    hints := #[hint "沿放大后的中线切一刀。", correction "沿放大后的中线切一刀。"]
    readings := #[concept17]
  } #[
    fact "用沿宽度分开的两块面积核对"
  ] (wrongMoves := #[{id := "other", label := "面积只增加一个边长", code := "have bad : (3:Rat)*(2+2)=3*2+2 := by decide +kernel"}])

def world : World where
  id := "pm-17"
  title := "第17章　分数与小数乘法"
  group := "分数"
  description := "§17.1–17.5。先取一部分，再画面积，最后判断乘积范围。"
  prerequisites := #["pm-16"]
  levels := #[
    level01, level13, level02, level06, level03, level07, level14,
    level16, level04, level08, level09, level10, level05, level11,
    level12, level15
  ]

end PrimaryMath.C17
