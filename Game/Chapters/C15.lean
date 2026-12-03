import Game.Support
import Game.Chapters.C13

/-! 第15章　分数的不同读法 · §15.1–15.4。从均分到商、比较与“一个量的几分之几”。 -/

namespace PrimaryMath.C15
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-15-1"
    title := "第 114 关 · 三张饼四个人"
    upstreamTitle := some "15.1–15.2"
    intro := "3 张同样大的饼均分给 4 人，每人几张？"
    conclusion := "3÷4 与数轴上的 3/4 表示同一个数。"
    prelude := classroom
    challenge := challenge% :
      ∃ fromOne : Rat, (4*fromOne=1) ∧
      ∃ share : Rat, share=3*fromOne ∧ 4*share=3 := by
        pm_step fromOne : Rat where 4*fromOne=1 using 1/4
        pm_finish share : Rat where share=3*fromOne ∧ 4*share=3 using 3/4
    hints := #[hint "每张都切成四等份。", correction "每张都切成四等份。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "把一张纸均分给三人，每份是 1/3 张。把两张纸均分给三人，每人可从每张各取三分之一。这给出 2÷3 和 2/3 的联系。"}
    ]
  } #[
    pick "先分一张饼" "1/3" #[option "1/4", option "1/3", option "4"],
    pick "把每张饼分到的份额合起来" "4/3" #[option "4/3", option "1/4", option "3/4"]
  ]
  (previous := some "refine ⟨3/4, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-15-2"
    title := "第 115 关 · 换共同分母再比大小"
    upstreamTitle := some "15.3"
    intro := "5/8 和 2/3 中哪个更大？填较大的分数。如果把数轴的每个单位都放大同一个正倍数，刚才判断出的先后次序还保留吗？"
    conclusion := "16/24 大于 15/24。"
    prelude := classroom
    challenge := challenge% :
      ∃ leftMark : Nat, (8*leftMark=24*5) ∧
      ∃ rightMark : Nat, (3*rightMark=24*2) ∧
      ∃ larger : Rat, (larger=(max leftMark rightMark:Nat)/ (24:Rat)) ∧
      (∀ a b unit : Rat, a<b → 0<unit → a*unit<b*unit) := by
        pm_step leftMark : Nat where 8*leftMark=24*5 using 15
        pm_step rightMark : Nat where 3*rightMark=24*2 using 16
        pm_step larger : Rat where larger=(max leftMark rightMark:Nat)/ (24:Rat) using 2/3
        intro a b unit order positive
        exact Rat.mul_lt_mul_of_pos_right order positive
    hints := #[hint "都换成二十四分之几。", correction "都换成二十四分之几。"]
  } #[
    pick "在二十四格的尺上标八分之五" "16" #[option "16", option "13", option "15"],
    pick "在同一尺上标三分之二" "15" #[option "8", option "16", option "15"],
    pick "读出靠右那个点代表的分数" "5/8" #[option "2/3", option "5/8", option "1/24"],
    fact "拿到原来的顺序和单位长度为正的凭证",
    fact "按同一正单位放大两段"
  ]
  (previous := some "refine ⟨2/3, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-15-3"
    title := "第 116 关 · 一段绳的三分之二"
    upstreamTitle := some "15.4"
    intro := "3/4 米绳的三分之二有几米？"
    conclusion := "每份 1/4 米，两份 1/2 米。"
    prelude := classroom
    challenge := challenge% :
      ∃ onePart : Rat, (3*onePart=3/4) ∧
      ∃ answer : Rat, answer=2*onePart := by
        pm_step onePart : Rat where 3*onePart=3/4 using 1/4
        pm_finish answer : Rat where answer=2*onePart using 2*onePart
    hints := #[hint "把这段 3/4 米绳分成三份，取两份。", correction "把这段 3/4 米绳分成三份，取两份。"]
  } #[
    pick "把四分之三米这段绳均分三份" "1/3" #[option "1/12", option "1/4", option "1/3"],
    pick "只拿其中两份" "3*onePart" #[option "2*onePart" "只拿三份中的两份", option "3*onePart" "拿回全部三份", option "onePart/2" "把一份再对半切"]
  ]
  (previous := some "refine ⟨1/2, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-15-4"
    title := "第 117 关 · 两点之间差一小格"
    upstreamTitle := some "15.3"
    intro := "给 7/12 和 5/8 找同一个分母 24。两点在数轴上相距几份二十四分之一？"
    conclusion := "两数只差 1/24。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, (12*first=7*24) ∧
      ∃ second : Nat, (8*second=5*24) ∧
      ∃ distance : Nat, first+distance=second := by
        pm_step first : Nat where 12*first=7*24 using 14
        pm_step second : Nat where 8*second=5*24 using 15
        pm_finish distance : Nat where first+distance=second using 1
    hints := #[hint "分子变成 14 与 15。", correction "分子变成 14 与 15。"]
  } #[
    pick "把十二分之七换成二十四分之几" "7" #[option "14", option "7", option "15"],
    pick "把八分之五换成二十四分之几" "14" #[option "14", option "5", option "15"],
    pick "只数两个标记之间的格子" "29" #[option "2", option "1", option "29"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-15-5"
    title := "第 115A 关 · 分子相同，哪一份更长"
    upstreamTitle := some "15.3"
    intro := "两根同长纸条，一根均分三份，另一根均分五份。各取两份，哪边较长？再试试两边都取零份。"
    conclusion := "同一个单位整体取相同的正份数时，每份较长的一边总长较大。两边都取零份时一样长。"
    prelude := classroom
    challenge := challenge%  :
      ∃ wide : Nat, (wide*3=2*15) ∧
      ∃ narrow : Nat, (narrow*5=2*15 ∧ narrow<wide) ∧
      ∃ empty : Rat, PMath.Mark 0 3 empty ∧ PMath.Mark 0 5 empty := by
        pm_step wide : Nat where wide*3=2*15 using 10
        pm_step narrow : Nat where narrow*5=2*15 ∧ narrow<wide using 6
        pm_finish empty : Rat where PMath.Mark 0 3 empty ∧ PMath.Mark 0 5 empty using 0
    hints := #[hint "把两根纸条都划成十五小格。先数每根实际拿到的小格。", correction "分母越大，每份越小。这一比较用的是同一个整体。取零份时，两边都回到零。"]
  } #[
    pick "把三分之二换成小格数" "6" #[option "5", option "10", option "6"],
    pick "同尺比较五分之二" "10" #[option "6", option "10", option "2"],
    pick "把两边都改成零份" "1/3" #[option "1/3", option "1/5", option "0"]
  ]

def level06 : Level := withMoves {
    id := "pm-15-6"
    title := "第 115B 关 · 一般分数为什么可以交叉比大小"
    upstreamTitle := some "15.3"
    intro := "比较 x＝a/b 与 y＝c/d，证明 x<y 与 a×d<c×b 完全等价。这里的两个分母都为正。"
    conclusion := "共同分母为正，所以只需比较两边的交叉乘积。同分母比较分子的办法也包含在这条规则中。"
    prelude := C13.gridEnv
    context := #["a b c d : Nat", "x y : Rat", "hx : PMath.Mark a b x", "hy : PMath.Mark c d y"]
    challenge := challenge% {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x<y ↔ a*d<c*b := by
        obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
        have pos := PMath.positiveScale left.1
        rw [← Rat.mul_lt_mul_right (a:=x) (b:=y) pos, left.2, right.2]
        exact Rat.natCast_lt_natCast
    hints := #[hint "两边同时乘共同的正刻度 b×d，保留数轴上的左右次序，再把两边读成整数格数。", correction "判等只问位置相同，判大小还需要保证放大倍数为正。"]
  } #[
    fact "先取已经证明的两张同尺读数卡",
    fact "确认共同的放大倍数为正",
    fact "把比较改成比较同尺格数",
    fact "读成自然数刻度上的严格大小"
  ] (wrongMoves := #[{id := "other", label := "交叉时让每个分子乘自己的分母", code := "have test : ((1/2:Rat)<2/5) ↔ 1*2<2*5 := by decide +kernel"}])

def level07 : Level := withMoves {
    id := "pm-15-7"
    title := "第 115C 关 · 同分子比较为什么要提到零"
    upstreamTitle := some "15.3"
    intro := "同一个分子 p 配两个正分母 b、d，且 b<d。证明 p>0 时 p/d 比 p/b 小，p＝0 时两者相等。先前试过的零份正好检验了第二种情形。"
    conclusion := "同正分子时，分母越大，分数越小。零分子的所有合法写法都给同一个零。"
    prelude := C13.gridEnv
    context := #["p b d : Nat", "x y : Rat", "hx : PMath.Mark p b x", "hy : PMath.Mark p d y", "denOrder : b<d"]
    challenge := challenge% {p b d : Nat} {x y : Rat} (hx : PMath.Mark p b x) (hy : PMath.Mark p d y) (denOrder : b<d) :
      (0<p → y<x) ∧ (p=0 → y=x) := by
        obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
        constructor
        intro pos; have h := Nat.mul_lt_mul_of_pos_left denOrder pos
        apply (Rat.mul_lt_mul_right (PMath.positiveScale left.1)).mp; rw [left.2, right.2]; exact Rat.natCast_lt_natCast.mpr h
        intro zero; rw [PMath.readMark right, PMath.readMark left, zero, Nat.zero_mul, Nat.zero_mul]
    hints := #[hint "在共同尺上，两个分子分别是 p×d、p×b。乘正数保留严格大小，乘零得到两个相同的读数。", correction "“分母大反而小”需要相同的正分子。只有读数相同的零点才能通过第二种情形。"]
  } #[
    fact "取两把尺的共同刻度",
    fact "分别考虑取正份数和零份",
    fact "用相同的正分子比较格数",
    fact "消去正刻度，按格数判定方向",
    fact "零份时将两个点都读回零"
  ] (wrongMoves := #[{id := "other", label := "分子为零时也坚持严格小于", code := "have wrong : (0/5:Rat)<0/3 := by decide +kernel"}])

private def concept15 : Reading where
  lang := "zh"
  title := "概念与例题 · 同一分数的几种读法"
  body := "a/b 可以是数轴上走 a 个单位分数的位置，也可以是把 a 个整体均分给 b 人时每人得到的量。\n\n**例**　两张饼分给三人，每张都分成三份，每人从两张各取一份，总共 2/3 张。"

def level08 : Level := withMoves {
    id := "pm-15-8"
    title := "第 114A 关 · 两种平均分法落在同一点"
    upstreamTitle := some "15.1–15.2｜定义"
    intro := "五张饼分给八人。先每张切八份，再看把每人所得份数合回去能否凑足五张。"
    conclusion := "分数 5/8 既是均分结果，也是数轴上的五个八分之一。"
    prelude := classroom
    challenge := challenge%  :
      ∃ pieces : Nat, (pieces=5*8) ∧
      ∃ share : Rat, 8*share=5 ∧ share=5*(1/8) := by
        pm_step pieces : Nat where pieces=5*8 using 40
        pm_finish share : Rat where 8*share=5 ∧ share=5*(1/8) using 5/8
    hints := #[hint "每人从每张饼取一小块。", correction "每人从每张饼取一小块。"]
    readings := #[concept15]
  } #[
    pick "数所有小块" "13" #[option "8", option "40", option "13"],
    pick "按饼作单位记录每人所得" "8/5" #[option "5/8", option "8/5", option "5/40"]
  ]

def level09 : Level := withMoves {
    id := "pm-15-9"
    title := "第 116A 关 · 整体中的部分再取部分"
    upstreamTitle := some "15.4｜应用"
    intro := "水桶装满的 3/5 是 12 升。先还原整桶，再取整桶的 1/4。"
    conclusion := "“几分之几”依赖于被选作整体的量。"
    prelude := classroom
    challenge := challenge%  :
      ∃ whole : Rat, (whole*(3/5)=12) ∧
      ∃ portion : Rat, portion*4=whole := by
        pm_step whole : Rat where whole*(3/5)=12 using 20
        pm_finish portion : Rat where portion*4=whole using 5
    hints := #[hint "先弄清第二次所说的整体。", correction "先弄清第二次所说的整体。"]
    readings := #[concept15]
  } #[
    pick "由已知部分还原整桶" "7.2" #[option "20", option "7.2", option "15"],
    pick "取整桶四分之一" "3" #[option "3", option "4", option "5"]
  ]

def level10 : Level := withMoves {
    id := "pm-15-10"
    title := "第 116B 关 · 取一份再拼回原段"
    upstreamTitle := some "15.4｜定理"
    intro := "从长为 w 的绳取其四分之一。证明把这段乘回四能恢复 w，再说明两份的长度等于半条。"
    conclusion := "同一个整体上取份数和重组份数可以互相验算。"
    prelude := classroom
    context := #["w : Rat"]
    challenge := challenge% (w : Rat) :
      (w/4)*4=w ∧ w/4+w/4=w/2 := by
        constructor
        exact Rat.div_mul_cancel (by decide)
        grind
    hints := #[hint "用四非零来消去除法，或将两端都乘四。", correction "用四非零来消去除法，或将两端都乘四。"]
    readings := #[concept15]
  } #[
    fact "分别验证四份和两份",
    fact "用非零的四恢复长度",
    fact "用两个相同的小段拼成半段"
  ] (wrongMoves := #[{id := "other", label := "一份四分之一已经等于一半", code := "have bad : (1/4:Rat)=1/2 := by decide +kernel"}])

private def cardstrategies : Reading where
  lang := "zh"
  title := "概念与例题 · 同一个问题的不同算法"
  body := "可以改变中间步骤，只要每一步都保持题目给出的数量关系。先选一种方法独立走通，再比较另一种方法省掉了哪一步。\n\n**例**　19×6 可按 10 排和 9 排分开数，得到 60＋54。也可以先数 20 排再退 1 排，得到 120−6。两次都得 114。"

def level11 : Level := withMethods (withMoves {
    id := "pm-15-11"
    title := "第 115D 关 · 两个分数，通分还是看半数"
    upstreamTitle := some "15.3｜应用"
    intro := "两张分数牌分别是 5/12 和 7/13。证明前一张的位置在后一张左边。既可以用一把 156 格的尺，也可以只在数轴上先标出一半。"
    conclusion := "通分得到 65/156 与 84/156。借助一半，则有 5/12＜1/2＜7/13。"
    prelude := classroom
    context := #["x y : Rat", "left : PMath.Mark 5 12 x", "right : PMath.Mark 7 13 y"]
    challenge := challenge% (x y : Rat) (left : PMath.Mark 5 12 x) (right : PMath.Mark 7 13 y) :
      x<y := by
        have a : x*156=65 := PMath.moreTicks left 13
        have b : y*156=84 := PMath.moreTicks right 12
        apply (Rat.mul_lt_mul_right (c:=156) (by decide : (0:Rat)<156)).mp
        rw [a,b]; decide +kernel
    hints := #[hint "第一种方法求两个整数格数，第二种方法找一个恰好夹在中间的已知点。", correction "只说两数都接近一半还不够。要说清各自落在一半的哪一侧。"]
    readings := #[cardstrategies]
  } #[
    fact "在一百五十六格尺上读第一张卡",
    fact "同尺读第二张卡",
    fact "把比较搬到相同的正刻度",
    fact "核对六十五与八十四的顺序"
  ] (wrongMoves := #[{id := "other", label := "只按分母的大小来判断", code := "have wrong : (5/12:Rat)>7/13 := by decide +kernel"}])) "通分" "每单位一百五十六格，直接数出两个分子。" #[
    {
      name := "用一半作标记"
      tip := "十二格的一半是六格，十三格的一半是六格半。"
      steps := #[
        ("前一张比六个十二分之一小", "have low : x<1/2 := by apply (Rat.mul_lt_mul_right (c:=12) (by decide : (0:Rat)<12)).mp; rw [show x*12=5 from left.2]; decide +kernel"),
        ("后一张比六个半十三分之一大", "have high : (1/2:Rat)<y := by apply (Rat.mul_lt_mul_right (c:=13) (by decide : (0:Rat)<13)).mp; rw [show y*13=7 from right.2]; decide +kernel"),
        ("将两个严格不等式接起来", "exact Std.lt_trans low high")
      ]
    }
  ]

def world : World where
  id := "pm-15"
  title := "第15章　分数的不同读法"
  group := "分数"
  description := "§15.1–15.4。从均分到商、比较与“一个量的几分之几”。"
  prerequisites := #["pm-14"]
  levels := #[
    level01, level08, level02, level05, level06, level07, level11,
    level03, level09, level10, level04
  ]

end PrimaryMath.C15
