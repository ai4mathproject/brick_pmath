import Game.Support

/-! 第12章　给分数一个位置 · §12.1–12.7。选定整体，等分单位，沿数轴数份数。 -/

namespace PrimaryMath.C12
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-12-1"
    title := "第 95 关 · 从单位绳取出三份"
    upstreamTitle := some "12.1–12.2"
    intro := "把单位绳均分为 5 段。取 3 段，取到几分之几？"
    conclusion := "写作 3/5；每一段都必须等长。"
    prelude := classroom
    challenge := challenge% :
      ∃ unit : Rat, (5*unit=1) ∧
      ∃ taken : Rat, taken=3*unit := by
        pm_step unit : Rat where 5*unit=1 using 1/5
        pm_finish taken : Rat where taken=3*unit using 3/5
    hints := #[hint "分母记单位分几份，分子记取几份。", correction "分母记单位分几份，分子记取几份。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "分数先要有一个单位整体。把从 0 到 1 的单位线段均分为 b 段，自零起走 a 段就到 a/b。b 要大于零，同样的步子也可以走过 1。"},
      {lang := "zh", title := "在图上试一试", body := "```\n0 ├──┼──┼──┼──┼──┤ 1\n```"}
    ]
  } #[
    pick "标出一小段占整绳多少" "1/3" #[option "5", option "1/5", option "1/3"],
    pick "在数轴上接上三小段" "3/8" #[option "3/5", option "3/8", option "5/3"]
  ]
  (previous := some "refine ⟨3/5, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-12-2"
    title := "第 96 关 · 百分位从哪里数"
    upstreamTitle := some "12.3"
    intro := "零点零七是几个百分之一？"
    conclusion := "0.07＝7/100。"
    prelude := classroom
    challenge := challenge% :
      ∃ unit : Rat, (100*unit=1) ∧
      ∃ count : Nat, count*unit=0.07 := by
        pm_step unit : Rat where 100*unit=1 using 1/100
        pm_finish count : Nat where count*unit=0.07 using 7
    hints := #[hint "看小数点后第二位。", correction "看小数点后第二位。"]
  } #[
    pick "把一单位分成一百份" "1/10" #[option "1/100", option "1/10", option "1/1000"],
    pick "数零点零七占多少份" "70" #[option "70", option "0", option "7"]
  ]
  (previous := some "refine ⟨7, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-12-3"
    title := "第 97 关 · 一半要看哪根绳"
    upstreamTitle := some "12.4"
    intro := "甲纸条长 12 格，取一半；乙长 20 格，取一半。乙比甲多取几格？"
    conclusion := "10－6＝4。同样的分数可以量不同的整体。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, (2*first=12) ∧
      ∃ second : Nat, (2*second=20) ∧
      ∃ gap : Nat, first+gap=second := by
        pm_step first : Nat where 2*first=12 using 6
        pm_step second : Nat where 2*second=20 using 10
        pm_finish gap : Nat where first+gap=second using second-first
    hints := #[hint "先确定这里各自的整体。", correction "先确定这里各自的整体。"]
  } #[
    pick "量甲绳的一半" "10" #[option "10", option "12", option "6"],
    pick "量乙绳的一半" "6" #[option "20", option "10", option "6"],
    pick "比较取下的实际长度" "20-12" #[option "second-first" "比较实际取走的长度", option "20-12" "直接比较两根原绳", option "0" "同样取一半就看作同长"]
  ]
  (previous := some "refine ⟨4, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-12-4"
    title := "第 98 关 · 用相等小格约到最简"
    upstreamTitle := some "12.5"
    intro := "一个长方形分成 3 行 4 列相等小格，涂 8 格。涂了整体的几分之几？用最小份数表示。"
    conclusion := "面积比较依靠等面积的小格。"
    prelude := classroom
    challenge := challenge% :
      ∃ allCells : Nat, (allCells=3*4) ∧
      ∃ fraction : Nat × Nat, PMath.lowest fraction ((8:Rat)/allCells) := by
        pm_step allCells : Nat where allCells=3*4 using 12
        pm_finish fraction : Nat × Nat where PMath.lowest fraction ((8:Rat)/allCells) using (2,3)
    hints := #[hint "把每一整行看成一份，重排涂色格。", correction "八格和十二格可以合并成更大的同样小组。最后的分子、分母要同时除尽公因子。"]
  } #[
    pick "确定分母对应的整体" "8" #[option "3", option "12", option "8"],
    pick "拼一张值相等的最简分数牌" "(8,12)" #[option "(2,3)" "2/3", option "(8,12)" "8/12", option "(3,2)" "3/2"]
  ]
  (previous := some "refine ⟨2/3, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-12-5"
    title := "第 99 关 · 数轴上的第七小步"
    upstreamTitle := some "12.6–12.7"
    intro := "数轴每小步为 1/4，从零走 7 步。写成分母为 4 的分数。"
    conclusion := "分数也可以大于 1。"
    prelude := classroom
    challenge := challenge% :
      ∃ whole : Nat, (4*whole≤7 ∧ 7<4*(whole+1)) ∧
      ∃ extra : Nat, (4*whole+extra=7) ∧
      ∃ written : Nat × Nat, written.2=4 ∧ (written.1:Rat)/written.2=whole+(extra:Rat)/4 := by
        pm_step whole : Nat where 4*whole≤7 ∧ 7<4*(whole+1) using 1
        pm_step extra : Nat where 4*whole+extra=7 using 3
        pm_finish written : Nat × Nat where written.2=4 ∧ (written.1:Rat)/written.2=whole+(extra:Rat)/4 using (7,4)
    hints := #[hint "越过 1 后继续数同样长的小步。", correction "越过 1 后继续数同样长的小步。"]
  } #[
    pick "数越过几个整单位" "2" #[option "1", option "2", option "0"],
    pick "数越过整数之后的小步" "7" #[option "7", option "4", option "3"],
    pick "按题目的四分之一刻度挂牌" "(3,4)" #[option "(4,7)" "4/7", option "(7,4)" "7/4", option "(3,4)" "3/4"]
  ]
  (previous := some "refine ⟨7/4, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-12-6"
    title := "第 100 关 · 五个标记有几段"
    upstreamTitle := some "12.2"
    intro := "一根单位绳上做了 5 个等距标记，包含两个端点。相邻两点间长几个单位？"
    conclusion := "5 个点分出 4 段。"
    prelude := classroom
    challenge := challenge% :
      ∃ gaps : Nat, (gaps+1=5) ∧
      ∃ unit : Rat, gaps*unit=1 := by
        pm_step gaps : Nat where gaps+1=5 using 4
        pm_finish unit : Rat where gaps*unit=1 using 1/4
    hints := #[hint "先数间隔，别把标记数当分母。", correction "先数间隔，别把标记数当分母。"]
  } #[
    pick "只数相邻点之间的空隙" "5" #[option "5", option "6", option "4"],
    pick "把一个单位平均分给这些间隔" "1/5" #[option "4", option "1/4", option "1/5"]
  ]
  (previous := some "refine ⟨1/4, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-12-7"
    title := "第 95A 关 · 零步、五步和走过一整条"
    upstreamTitle := some "12.2、12.6"
    intro := "单位线从 0 到 1 平均分成五格，过了 1 就照样接着画。给走零步、五步、七步的三个落点挂牌，再检查一张分母写成零的牌。"
    conclusion := "0/5 是零，5/5 是一，7/5 比一大。读数卡的两个条件是分母为正、按这个单位数出的格数正确。"
    prelude := classroom
    challenge := challenge%  :
      ∃ zeroPoint : Rat, (PMath.Mark 0 5 zeroPoint) ∧
      ∃ onePoint : Rat, (PMath.Mark 5 5 onePoint) ∧
      ∃ beyond : Rat, PMath.Mark 7 5 beyond ∧ onePoint < beyond ∧ ¬ PMath.Mark 7 0 beyond := by
        pm_step zeroPoint : Rat where PMath.Mark 0 5 zeroPoint using 0
        pm_step onePoint : Rat where PMath.Mark 5 5 onePoint using 1
        pm_finish beyond : Rat where PMath.Mark 7 5 beyond ∧ onePoint < beyond ∧ ¬ PMath.Mark 7 0 beyond using 7/5
    hints := #[hint "先标 0、1/5、2/5。格子的大小保持不变，分子只数从零起走了几格。", correction "分子为零表示还没迈步。分母为零则无法把单位线分成正数个等长小格。"]
  } #[
    pick "给零步挂牌" "1/5" #[option "1/5", option "5", option "0"],
    pick "给五步挂牌" "5" #[option "1/5", option "1", option "5"],
    pick "给七步挂牌并排除零分母" "5/7" #[option "7/5", option "5/7", option "2/5"]
  ]

def level08 : Level := withMoves {
    id := "pm-12-8"
    title := "第 99A 关 · 为什么分数在数轴上只有一个位置"
    upstreamTitle := some "12.2、12.6"
    intro := "单位线均分成 n 格，n 是正整数。先挑一小步的长度，再走 m 步。证明走到的点确实表示 m/n，并且按同一刻度数出 m 格的点只能在这里。"
    conclusion := "从 0 起走 m 个 1/n，就定义了分数 m/n。它既是数轴上的一点，也是 m 除以 n 的那个数。"
    prelude := classroom
    context := #["m n : Nat", "positive : 0 < n"]
    challenge := challenge% (m n : Nat) (positive : 0 < n) :
      ∃ u : Rat, u * n = 1 ∧ PMath.Mark m n (m*u) ∧ ∀ y, PMath.Mark m n y → y = m*u := by
        refine ⟨1/(n : Rat), ?_⟩
        have step : (1/(n : Rat))*n=1 := Rat.div_mul_cancel (PMath.nonzeroScale positive)
        have here : PMath.Mark m n ((m : Rat)*(1/n)) := ⟨positive, by rw [Rat.mul_assoc, step, Rat.mul_one]⟩
        refine ⟨step, here, ?_⟩; intro y other
        exact (PMath.readMark other).trans (PMath.readMark here).symm
    hints := #[hint "把一小步取为 1/n。每个单位含 n 小格，所以任一点 y 对应的格数是 y×n。", correction "m 可以为零或大于 n。必须为正的是分母 n。要证明位置唯一，可以把两份格数记录都读回 m/n。"]
  } #[
    fact "选择单位线的一小步",
    fact "用 n 小步验回一整个单位",
    fact "把 m 小步量回格数",
    fact "拿出步长和位置，再比较任意同刻度的点",
    fact "两边的格数证书都读成同一个商"
  ] (wrongMoves := #[{id := "other", label := "不论分几份都把一步定为一单位", code := "exact ⟨1, by rfl, by assumption, by assumption⟩"}])

def level09 : Level := withMoves {
    id := "pm-12-9"
    title := "第 99B 关 · 三张特殊分数牌和一张空尺"
    upstreamTitle := some "12.2、12.4"
    intro := "分母 q 大于零。证明零步总在零点，走满 q 步一定到一，而每单位只分一份时走 q 步就到 q。最后解释为什么任何分子 p 都不能配一把零格尺。"
    conclusion := "对任意正 q，0/q＝0，q/q＝1，q/1＝q。分母正的要求排除了所有 p/0，也包括 0/0。"
    prelude := classroom
    context := #["p q : Nat", "positive : 0<q"]
    challenge := challenge% (p q : Nat) (positive : 0<q) :
      PMath.Mark 0 q 0 ∧ PMath.Mark q q 1 ∧ PMath.Mark q 1 (q:Rat) ∧ ¬∃ x, PMath.Mark p 0 x := by
        refine ⟨⟨positive, Rat.zero_mul _⟩, ?_⟩
        refine ⟨⟨positive, Rat.one_mul _⟩, ?_⟩
        refine ⟨⟨by decide, Rat.mul_one _⟩, ?_⟩
        rintro ⟨_,bad⟩; exact (Nat.lt_irrefl 0) bad.1
    hints := #[hint "合法读数同时需要正的格数和正确的位置。每个等式都可以回到“位置 × 每单位格数＝步数”。", correction "分子为零时可以原地不动。给分母填零时，第一条“格数为正”已经无法成立。"]
  } #[
    fact "在合法尺上给零步挂牌",
    fact "走满整条单位线",
    fact "每格就是整条单位时重数步数",
    fact "假设零格尺仍有读数，检查分母条件"
  ] (wrongMoves := #[{id := "other", label := "把零步一律看成走了一整条", code := "have wrong : PMath.Mark 0 5 1 := by decide +kernel"}])

def level10 : Level := withMoves {
    id := "pm-12-10"
    title := "第 95B 关 · 切成四段，每段就一定是四分之一吗"
    upstreamTitle := some "12.2、12.4"
    intro := "同一根 8 厘米长的纸带有两种切法，四段长度分别是 2、2、2、2 和 1、1、1、5。选出每段都能叫作原纸带四分之一的切法，再给第二种切法里的最长一段挂牌。"
    conclusion := "均分同时规定份数和每份的大小。在第二种切法里，5 厘米那段占整条的 5/8。"
    prelude := classroom
    challenge := challenge%  :
      ∃ cut : List Nat, (cut.length=4 ∧ cut.sum=8 ∧ cut.all (fun n => n*4==8)) ∧
      ∃ share : Rat, share*8=5 ∧ share≠1/4 := by
        pm_step cut : List Nat where cut.length=4 ∧ cut.sum=8 ∧ cut.all (fun n => n*4==8) using [2,2,2,2]
        pm_finish share : Rat where share*8=5 ∧ share≠1/4 using 5/8
    hints := #[hint "先查总长度，再查每段是不是同样长。四分之一要量的是同一条 8 厘米纸带。", correction "数出四段只检查了段数。要给每段贴同一张四分之一的牌，还须检查每段的四倍都是 8 厘米。"]
  } #[
    pick "核验四段能否共用同一个单位分数" "[1,1,1,5]" #[option "[1,1,1,5]" "1、1、1、5", option "[2,2,2]" "2、2、2", option "[2,2,2,2]" "2、2、2、2"],
    pick "用原纸带作整体，量五厘米那段" "1/4" #[option "5/4", option "5/8", option "1/4"]
  ]

private def concept12 : Reading where
  lang := "zh"
  title := "概念与例题 · 单位分数"
  body := "把选定的单位整体等分为 q 份，每份是 1/q，q 必须为正。取 p 份就在数轴上走 p 个同长的步子。\n\n**例**　6 厘米作一单位，每份三分之一就是 2 厘米。两份是 4 厘米，四份是 8 厘米，已经走过 1。"

def level11 : Level := withMoves {
    id := "pm-12-11"
    title := "第 95C 关 · 先选单位再开走"
    upstreamTitle := some "12.1–12.2｜定义"
    intro := "一格长 2 厘米。若 10 厘米是一单位，三格是多少单位？若 6 厘米才是一单位，原来三格又怎样读？"
    conclusion := "换整体时同一段长度可以有不同的分数读法。"
    prelude := classroom
    challenge := challenge%  :
      ∃ cm : Nat, (cm=3*2) ∧
      ∃ a : Rat, (10*a=cm) ∧
      ∃ b : Rat, 6*b=cm := by
        pm_step cm : Nat where cm=3*2 using 6
        pm_step a : Rat where 10*a=cm using 3/5
        pm_finish b : Rat where 6*b=cm using 1
    hints := #[hint "先把格数还原成长度，再用各自的单位作分母。", correction "先把格数还原成长度，再用各自的单位作分母。"]
    readings := #[concept12]
  } #[
    pick "量三格的真实长度" "3" #[option "5", option "6", option "3"],
    pick "用十厘米作为一" "3/10" #[option "3/5", option "3/10", option "1"],
    pick "改用六厘米作为一" "3/5" #[option "3/5", option "6", option "1"]
  ]

def level12 : Level := withMoves {
    id := "pm-12-12"
    title := "第 96A 关 · 十分之一里面有几份千分之一"
    upstreamTitle := some "12.3｜例题"
    intro := "给 0.1 米换两次刻度，先换成百分之一米，再换成千分之一米。"
    conclusion := "换单位的同时，端点始终不动。"
    prelude := classroom
    challenge := challenge%  :
      ∃ hundred : Nat, ((hundred:Rat)/100=0.1) ∧
      ∃ thousand : Nat, (thousand:Rat)/1000=0.1 ∧ thousand=10*hundred := by
        pm_step hundred : Nat where (hundred:Rat)/100=0.1 using 10
        pm_finish thousand : Nat where (thousand:Rat)/1000=0.1 ∧ thousand=10*hundred using 100
    hints := #[hint "每往右一栏，同一长度占的格数乘十。", correction "每往右一栏，同一长度占的格数乘十。"]
    readings := #[concept12]
  } #[
    pick "数百分位的格" "1" #[option "10", option "1", option "100"],
    pick "数千分位的格" "10" #[option "10", option "1000", option "100"]
  ]

def level13 : Level := withMoves {
    id := "pm-12-13"
    title := "第 98A 关 · 不同大小的格子能直接数吗"
    upstreamTitle := some "12.4–12.5｜反例"
    intro := "纸上有两格，面积分别为 1 和 3 平方厘米。只涂大格。核对“涂了一半”的说法。"
    conclusion := "面积模型用各部分的面积衡量份额。"
    prelude := classroom
    challenge := challenge%  :
      ∃ whole : Nat, (whole=1+3) ∧
      ∃ part : Rat, part*whole=3 ∧ part≠1/2 := by
        pm_step whole : Nat where whole=1+3 using 4
        pm_finish part : Rat where part*whole=3 ∧ part≠1/2 using 3/4
    hints := #[hint "这里两格的面积不相同。", correction "这里两格的面积不相同。"]
    readings := #[concept12]
  } #[
    pick "量整张纸的面积" "2" #[option "2", option "3", option "4"],
    pick "用面积确定涂色份额" "1/2" #[option "1/3", option "3/4", option "1/2"]
  ]

def level14 : Level := withMoves {
    id := "pm-12-14"
    title := "第 99C 关 · 从一个刻度倒推整条单位"
    upstreamTitle := some "12.6｜应用"
    intro := "数轴上一段长 12 厘米，对应 3/4。先找到 1/4 的长度，再推断单位长度。"
    conclusion := "已知若干份，可以反推一份和整体。"
    prelude := classroom
    challenge := challenge%  :
      ∃ one : Nat, (3*one=12) ∧
      ∃ whole : Nat, whole=4*one ∧ 3*whole=4*12 := by
        pm_step one : Nat where 3*one=12 using 4
        pm_finish whole : Nat where whole=4*one ∧ 3*whole=4*12 using 16
    hints := #[hint "三个同长的小段共长十二厘米。", correction "三个同长的小段共长十二厘米。"]
    readings := #[concept12]
  } #[
    pick "求一小格的长" "3" #[option "9", option "4", option "3"],
    pick "拼回单位线" "12" #[option "16", option "12", option "48"]
  ]

def level15 : Level := withMoves {
    id := "pm-12-15"
    title := "第 96B 关 · 零点二与五分之二"
    upstreamTitle := some "12.2–12.3｜反例"
    intro := "同伴把 0.2 标在 2/5。先把 0.2 换成五等份，再把 2/5 换成十分位。"
    conclusion := "符号 2 所在的位置决定一份的大小。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, (PMath.Mark a 5 0.2) ∧
      ∃ b : Nat, PMath.Mark b 10 (2/5) ∧ b≠2 := by
        pm_step a : Nat where PMath.Mark a 5 0.2 using 1
        pm_finish b : Nat where PMath.Mark b 10 (2/5) ∧ b≠2 using 4
    hints := #[hint "十分位上的 2 是两份十分之一。", correction "十分位上的 2 是两份十分之一。"]
    readings := #[concept12]
  } #[
    pick "给零点二换到五分位" "2" #[option "1", option "2", option "5"],
    pick "把五分之二换到十分位" "2" #[option "2", option "5", option "4"]
  ]

def level16 : Level := withMoves {
    id := "pm-12-16"
    title := "第 96C 关 · 步长可从一个单位验出来"
    upstreamTitle := some "12.2｜定理"
    intro := "一把尺把一个单位均分 q 份。若步长 u、v 都能走 q 步回到一，证明两步长相同。"
    conclusion := "“每份相等”还使步长由整体和份数唯一确定。"
    prelude := classroom
    context := #["q : Nat", "pos : 0<q", "u v : Rat", "a : u*q=1", "b : v*q=1"]
    challenge := challenge% (q : Nat) (pos : 0<q) (u v : Rat) (a : u*q=1) (b : v*q=1) :
      u=v := by
        have same := a.trans b.symm
        have divided := congrArg (fun x : Rat => x/q) same
        simpa only [Rat.mul_div_cancel (PMath.nonzeroScale pos)] using divided
    hints := #[hint "两边同除合法的正份数。", correction "两边同除合法的正份数。"]
    readings := #[concept12]
  } #[
    fact "先把两个 q 步的长度相等写出来",
    fact "再给两端同时除以 q",
    fact "消去正的份数"
  ] (wrongMoves := #[{id := "other", label := "允许零份也能量出一单位", code := "have bad : (0:Rat)*0=1 := by decide +kernel"}])

def world : World where
  id := "pm-12"
  title := "第12章　给分数一个位置"
  group := "分数"
  description := "§12.1–12.7。选定整体，等分单位，沿数轴数份数。"
  prerequisites := #["pm-11"]
  levels := #[
    level01, level07, level10, level11, level02, level12, level15,
    level16, level03, level04, level13, level05, level08, level09,
    level14, level06
  ]

end PrimaryMath.C12
