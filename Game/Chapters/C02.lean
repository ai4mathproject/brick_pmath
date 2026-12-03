import Game.Support

/-! 第2章　运算定律与巧算 · §2.1–2.6；拓展高斯求和。先移动加数与括号，再找相等的配对。 -/

namespace PrimaryMath.C02
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-02-1"
    title := "第 22 关 · 加数为什么可以换位"
    upstreamTitle := some "2.1–2.2"
    intro := "左盘有 17 颗、右盘有 8 颗，交换后合起来还是同一批珠子。把两盘数量换成任意 a 和 b，选择解释总数保持相同的积木。"
    conclusion := "两盘换了位置，所有珠子仍各数一次。用字母写出来，就同时说明了所有这类换位。"
    prelude := classroom
    context := #["a b : Nat"]
    challenge := challenge% (a b : Nat) :
      a+b=b+a := by
        exact Nat.add_comm a b
    hints := #[hint "动的是两个加数的位置。加法交换律允许把 a＋b 写成 b＋a。", correction "动的是两个加数的位置。加法交换律允许把 a＋b 写成 b＋a。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "等号表示左右是同一个数。把 2＋3 写成 3＋2，是换位置；把 (2＋3)＋4 写成 2＋(3＋4)，是换分组。把一排 7 个黑点和 2 个白点各复制三行，则能沿颜色把乘积分成两块。"}
    ]
  } #[
    fact "交换两盘的左右位置"
  ] (wrongMoves := #[{id := "other", label := "只交换括号里的分组", code := "apply Nat.add_assoc"}])
  (previous := some "refine ⟨8, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-02-2"
    title := "第 23 关 · 先合并成一个百"
    upstreamTitle := some "2.3"
    intro := "4×(25×7)＝(4×25)×7，先合成哪一个整百数？把 7 换成任意箱数 k，再解释提前合成一百为什么保持总量。"
    conclusion := "括号改变分组；交换因数对应转动点阵。"
    prelude := classroom
    challenge := challenge% :
      ∃ hundred : Nat, (hundred=4*25) ∧
      ∃ result : Nat, (result=hundred*7 ∧ result=4*(25*7)) ∧
      (∀ k : Nat, 4*(25*k)=100*k) := by
        pm_step hundred : Nat where hundred=4*25 using 100
        pm_step result : Nat where result=hundred*7 ∧ result=4*(25*7) using 700
        intro k
        exact (Nat.mul_assoc 4 25 k).symm
    hints := #[hint "把四袋各二十五件看作一箱。", correction "把四袋各二十五件看作一箱。"]
  } #[
    pick "把四组二十五合成一箱" "29" #[option "75", option "100", option "29"],
    pick "按新分组完成乘法" "107" #[option "700", option "107", option "175"],
    fact "允许箱数随意改变",
    fact "先把四与二十五分成同一组"
  ]
  (previous := some "refine ⟨100, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-02-3"
    title := "第 24 关 · 把十二列分两块"
    upstreamTitle := some "2.4"
    intro := "用 7×(10＋2) 算 7×12。第二块点阵有几个点？如果行数换成 n，沿第十列切开是否照样成立？"
    conclusion := "70＋14＝84，这就是分配律。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, (first=7*10) ∧
      ∃ second : Nat, (second=7*2 ∧ first+second=7*12) ∧
      (∀ n : Nat, n*12=n*10+n*2) := by
        pm_step first : Nat where first=7*10 using 7*10
        pm_step second : Nat where second=7*2 ∧ first+second=7*12 using 14
        intro n
        pm_rewrite (12 : Nat) using (10+2)
        exact Nat.mul_add n 10 2
    hints := #[hint "沿十列和两列切开。", correction "沿十列和两列切开。"]
  } #[
    pick "数十列的点" "7+10" #[option "7*10" "七行各十列", option "7+10" "把行数和列数相加", option "10*12" "按十二行画"],
    pick "数两列并合回去" "2" #[option "2", option "84", option "14"],
    fact "给行数命名",
    pick "在乘法里把十二列拆成两块" "(10+12)" #[option "(10+12)" "十列和十二列", option "(10+1)" "十列和一列", option "(10+2)" "十列和两列"],
    fact "把行数分配到两块点阵"
  ]
  (previous := some "refine ⟨14, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-02-4"
    title := "第 25 关 · 换位凑整百"
    upstreamTitle := some "2.5–2.6"
    intro := "把 38＋17＋62 重排并分组，和是多少？"
    conclusion := "38＋62＝100；多加 17 得到的数大于 100。"
    prelude := classroom
    challenge := challenge% :
      ∃ partner : Nat, ((partner=17 ∨ partner=62) ∧ 38+partner=100) ∧
      ∃ total : Nat, total=(38+partner)+17 ∧ total=38+17+62 := by
        pm_step partner : Nat where (partner=17 ∨ partner=62) ∧ 38+partner=100 using 62
        pm_finish total : Nat where total=(38+partner)+17 ∧ total=38+17+62 using (38+partner)+17
    hints := #[hint "先把能凑 100 的两项放一起。", correction "先把能凑 100 的两项放一起。"]
  } #[
    pick "挑一个与三十八配对" "17" #[option "17", option "38", option "62"],
    pick "先凑百再加剩余项" "38+partner" #[option "38+17+17" "把同一项用两次", option "(38+partner)+17" "先合成整百，再加十七", option "38+partner" "只取整百"]
  ]
  (previous := some "refine ⟨117, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-02-5"
    title := "第 26 关 · 十张数卡首尾配"
    upstreamTitle := some "游戏拓展"
    intro := "1 到 10 首尾相配，每对和是 11。共有几对？"
    conclusion := "五对共 55。"
    prelude := classroom
    challenge := challenge% :
      ∃ pair : Nat, (pair=1+10 ∧ pair=2+9) ∧
      ∃ pairs : Nat, (2*pairs=10) ∧
      ∃ total : Nat, total=pairs*pair ∧ total=(List.range' 1 10).sum := by
        pm_step pair : Nat where pair=1+10 ∧ pair=2+9 using 11
        pm_step pairs : Nat where 2*pairs=10 using 5
        pm_finish total : Nat where total=pairs*pair ∧ total=(List.range' 1 10).sum using pair*pairs
    hints := #[hint "每一对用掉两张不同的数卡。", correction "每一对用掉两张不同的数卡。"]
  } #[
    pick "求每一对的和" "10" #[option "9", option "11", option "10"],
    pick "每两张卡算一对" "10" #[option "5", option "10", option "11"],
    pick "由每对和求总和" "pair*10" #[option "pair*10" "每对的和乘卡片总数", option "pair+pairs" "把每对的和加对数", option "pair*pairs" "每对的和乘对数"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-02-6"
    title := "第 27 关 · 落单的中间数"
    upstreamTitle := some "游戏拓展"
    intro := "1 到 9 首尾相配，最后落单的是几？"
    conclusion := "四对 10 加中间的 5，共 45。"
    prelude := classroom
    challenge := challenge% :
      ∃ middle : Nat, (2*middle=1+9) ∧
      ∃ pairs : Nat, (2*pairs+1=9) ∧
      ∃ total : Nat, total=pairs*(1+9)+middle ∧ total=(List.range' 1 9).sum := by
        pm_step middle : Nat where 2*middle=1+9 using 5
        pm_step pairs : Nat where 2*pairs+1=9 using 4
        pm_finish total : Nat where total=pairs*(1+9)+middle ∧ total=(List.range' 1 9).sum using pairs*(1+9)+middle
    hints := #[hint "去掉 1 和 9，再去掉 2 和 8。", correction "去掉 1 和 9，再去掉 2 和 8。"]
  } #[
    pick "找首尾正中的一张卡" "4" #[option "5", option "4", option "10"],
    pick "把中间卡放在一旁再配对" "5" #[option "5", option "9", option "4"],
    pick "把落单的卡加回去" "pairs*(1+9)" #[option "(pairs+1)*(1+9)" "把中间卡看成完整一对", option "pairs*(1+9)+middle" "配对部分加回中间卡", option "pairs*(1+9)" "只算配对部分"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-02-7"
    title := "第 28 关 · 正排倒排两行"
    upstreamTitle := some "游戏拓展"
    intro := "把 1 到 100 正排和倒排各写一行。每列和 101，两行总和 10100。单行和呢？"
    conclusion := "一般地，两行 n 列每列 n＋1，单行和是 n(n＋1)/2。"
    prelude := classroom
    challenge := challenge% :
      ∃ column : Nat, (column=1+100 ∧ column=2+99) ∧
      ∃ both : Nat, (both=100*column) ∧
      ∃ one : Nat, 2*one=both ∧ one=(List.range' 1 100).sum := by
        pm_step column : Nat where column=1+100 ∧ column=2+99 using 101
        pm_step both : Nat where both=100*column using 10100
        pm_finish one : Nat where 2*one=both ∧ one=(List.range' 1 100).sum using both/2
    hints := #[hint "每个数出现了两次。", correction "每个数出现了两次。"]
  } #[
    pick "找一列的和" "100" #[option "100", option "99", option "101"],
    pick "数清两行的全部数字" "5050" #[option "10000", option "10100", option "5050"],
    pick "把重复算的那一份去掉" "both" #[option "both/2" "两行合计再均分", option "both" "直接取两行的合计", option "both*2" "再抄一遍两行"]
  ]
  (previous := some "refine ⟨5050, ?_⟩\ndecide +kernel")

def level08 : Level := withMoves {
    id := "pm-02-8"
    title := "第 29 关 · 五个等差项怎样配"
    upstreamTitle := some "游戏拓展"
    intro := "4、7、10、13、16 的和是多少？"
    conclusion := "相邻项等差保证对称的两项之和相同。"
    prelude := classroom
    challenge := challenge% :
      ∃ pair : Nat, (pair=4+16 ∧ pair=7+13) ∧
      ∃ middle : Nat, (2*middle=pair) ∧
      ∃ sum : Nat, sum=2*pair+middle ∧ sum=(List.range' 4 5 3).sum := by
        pm_step pair : Nat where pair=4+16 ∧ pair=7+13 using 20
        pm_step middle : Nat where 2*middle=pair using 10
        pm_finish sum : Nat where sum=2*pair+middle ∧ sum=(List.range' 4 5 3).sum using 2*pair+middle
    hints := #[hint "先配首尾，再检查中间一项。", correction "先配首尾，再检查中间一项。"]
  } #[
    pick "配出相同的首尾和" "17" #[option "23", option "20", option "17"],
    pick "找到没有配对的一项" "7" #[option "10", option "7", option "13"],
    pick "两对加中间项" "2*pair" #[option "2*pair" "只取两对", option "3*pair" "把中间项也加成一对", option "2*pair+middle" "两对的和加中间项"]
  ]
  (previous := some "refine ⟨50, ?_⟩\ndecide +kernel")

def level09 : Level := withMoves {
    id := "pm-02-9"
    title := "第 30 关 · 端点也要入列"
    upstreamTitle := some "2.6；拓展"
    intro := "连续整数从 38 到 62 首尾配对。包括两端，共几项？"
    conclusion := "中项是 50，故总和为 25×50＝1250。"
    prelude := classroom
    challenge := challenge% :
      ∃ count : Nat, (38+count=62+1) ∧
      ∃ avg : Nat, (2*avg=38+62) ∧
      ∃ total : Nat, total=count*avg ∧ total=(List.range' 38 count).sum := by
        pm_step count : Nat where 38+count=62+1 using 25
        pm_step avg : Nat where 2*avg=38+62 using 50
        pm_finish total : Nat where total=count*avg ∧ total=(List.range' 38 count).sum using count*avg
    hints := #[hint "先数间隔再加第一个数。", correction "先数间隔再加第一个数。"]
  } #[
    pick "连两端一起数项数" "24" #[option "25", option "24", option "26"],
    pick "找这列数的中间值" "49" #[option "49", option "100", option "50"],
    pick "用中间值代表平均每项" "(count-1)*avg" #[option "count+avg" "把项数加平均值", option "count*avg" "用项数乘平均值", option "(count-1)*avg" "用间隔数乘平均值"]
  ]
  (previous := some "refine ⟨25, ?_⟩\ndecide +kernel")

def level10 : Level := withMethods (withMoves {
    id := "pm-02-10"
    title := "第 31 关 · 把配对法写成任意项数的规律"
    upstreamTitle := some "2.6；拓展高斯求和"
    intro := "用积木证明从 0 到 n 的自然数之和的两倍是 n(n＋1)。新添一项时，两行各多出这一项。"
    conclusion := "配对说明了公式怎样发现，逐项延长说明它对每个自然数成立。"
    prelude := classroom
    context := #["n : Nat"]
    challenge := challenge% (n : Nat) :
      2*(List.range (n+1)).sum=n*(n+1) := by
        induction n
        rfl
        rename_i k shorter
        rw [List.range_succ, List.sum_append]
        rw [show ([k+1] : List Nat).sum=k+1 by rfl, Nat.mul_add, shorter]
        rw [Nat.mul_succ (k+1) (k+1), Nat.succ_mul k (k+1)]
        omega
    hints := #[hint "从空和开始；跨一步时使用缩短一项的结论。", correction "两行各有 n 个非零加数；记得每个数出现两次。"]
    studyQuestion := [("zh", "从空和开始；跨一步时使用缩短一项的结论。")]
  } #[
    fact "按数列长度从零往后延长",
    fact "起点的和是零",
    fact "给较短数列的结论命名",
    fact "拆出新添的末项",
    fact "用两份新项和较短结论替换",
    fact "把下一行点阵拆回旧长方形",
    fact "核对两个新增边条"
  ] (wrongMoves := #[{id := "other", label := "把单行的和直接当作双行的总和", code := "have both : (List.range (n+1)).sum=n*(n+1) := by omega"}])) "逐项归纳" "从空和开始，每一次接好最后一项。" #[
    {
      name := "正排倒排配对"
      tip := "把从 0 到 n 的整排倒转，得到一张总和相同的卡单。再把上下两排按列相加。"
      steps := #[
        ("用倒排卡列配上每个数的搭档", "have backwards := PMath.backwardsRow n"),
        ("倒排以后单行的总和保持原值", "have same := (congrArg List.sum backwards).symm.trans (List.sum_reverse_nat _)"),
        ("把两排的和挪到每一列中", "have columns := PMath.addRowSums (List.range (n+1)) (fun i => n-i)"),
        ("每一列都是一个 n，一共有 n＋1 列", "have equalCols : (List.range (n+1)).map (fun i => i+(n-i))=List.replicate (List.range (n+1)).length n := List.map_eq_replicate_iff.mpr (by intro i hi; have bound := List.mem_range.mp hi; omega)"),
        ("清点整张矩形，还原成两份原和", "rw [same, equalCols, List.length_range, List.sum_replicate_nat] at columns; exact (Nat.two_mul _).trans (columns.trans (Nat.mul_comm _ _))")
      ]
    }
  ]

private def concept2 : Reading where
  lang := "zh"
  title := "概念与例题 · 重排、分组与分配"
  body := "交换律改变两项的次序，结合律改变先合并哪两项。分配律把乘一整个和改成分别乘再相加。\n\n**例**　算 16×7，可把 16 排拆成 10 排和 6 排。先数 70 个点，再数 42 个点，整图有 112 个点。"

private def concept2G : Reading where
  lang := "zh"
  title := "概念与例题 · 高斯配对"
  body := "按相同步长排列的数，从首尾往里配，每对的和相同。先数项数，再检查是否有中间项。\n\n**例**　算 3＋6＋9＋12＋15。两对各是 18，中间留下 9，所以总数是 2×18＋9＝45。"

def level11 : Level := withMoves {
    id := "pm-02-11"
    title := "第 23A 关 · 把点阵横切或竖切"
    upstreamTitle := some "2.4｜例题"
    intro := "6 行 15 列的点阵，可以在第 10 列后切开，也可以在第 2 行后切开。两次各有多少点在第二块？"
    conclusion := "同一乘积能有多种分配法。"
    prelude := classroom
    challenge := challenge%  :
      ∃ columns : Nat, (6*10+columns=6*15) ∧
      ∃ rows : Nat, 2*15+rows=6*15 := by
        pm_step columns : Nat where 6*10+columns=6*15 using 30
        pm_finish rows : Nat where 2*15+rows=6*15 using 60
    hints := #[hint "保留整张点阵的另一条边。", correction "保留整张点阵的另一条边。"]
    readings := #[concept2]
  } #[
    pick "竖切后数右块" "5" #[option "60", option "30", option "5"],
    pick "横切后数下块" "30" #[option "60", option "30", option "4"]
  ]

def level12 : Level := withMoves {
    id := "pm-02-12"
    title := "第 25A 关 · 凑整百还要补多少"
    upstreamTitle := some "2.2、2.6｜性质"
    intro := "把 97＋46 改成 100＋□。从 46 搬几颗过去？新的右加数是多少？"
    conclusion := "移动加数的一部分可以保持总和。"
    prelude := classroom
    challenge := challenge%  :
      ∃ move : Nat, (97+move=100) ∧
      ∃ rest : Nat, move+rest=46 ∧ 100+rest=97+46 := by
        pm_step move : Nat where 97+move=100 using 3
        pm_finish rest : Nat where move+rest=46 ∧ 100+rest=97+46 using 43
    hints := #[hint "一边多出的量要从另一边拿走。", correction "一边多出的量要从另一边拿走。"]
    readings := #[concept2]
  } #[
    pick "补满左边" "7" #[option "3", option "7", option "0"],
    pick "留给右边" "49" #[option "49", option "46", option "43"]
  ]

def level13 : Level := withMoves {
    id := "pm-02-13"
    title := "第 28A 关 · 首尾相等还要查中间"
    upstreamTitle := some "2.6；拓展｜反例"
    intro := "有人想给 2、5、11、17 配成同和的两对。比较外对与内对，检查能否用第一对代替第二对。"
    conclusion := "等差排列保证首尾配对等和，不规则排列需要重新检查。"
    prelude := classroom
    challenge := challenge%  :
      ∃ outside : Nat, (outside=2+17) ∧
      ∃ inside : Nat, inside=5+11 ∧ inside≠outside := by
        pm_step outside : Nat where outside=2+17 using 19
        pm_finish inside : Nat where inside=5+11 ∧ inside≠outside using 16
    hints := #[hint "配对法必须核验每一对的和。", correction "配对法必须核验每一对的和。"]
    readings := #[concept2G]
  } #[
    pick "算首尾的一对" "16" #[option "16", option "14", option "19"],
    pick "检查剩下的一对" "19" #[option "22", option "16", option "19"]
  ]

def level14 : Level := withMoves {
    id := "pm-02-14"
    title := "第 30A 关 · 数三角形座位"
    upstreamTitle := some "2.6；拓展｜应用"
    intro := "剧场第一排 1 座，以后每排多一座，共 12 排。将两个相同剧场倒过来拼，求矩形宽度与一座剧场的座数。"
    conclusion := "三角数是相应矩形点阵的一半。"
    prelude := classroom
    challenge := challenge%  :
      ∃ width : Nat, (width=1+12 ∧ width=6+7) ∧
      ∃ seats : Nat, 2*seats=12*width ∧ seats=(List.range' 1 12).sum := by
        pm_step width : Nat where width=1+12 ∧ width=6+7 using 13
        pm_finish seats : Nat where 2*seats=12*width ∧ seats=(List.range' 1 12).sum using 78
    hints := #[hint "每列由两排互补。", correction "每列由两排互补。"]
    readings := #[concept2G]
  } #[
    pick "拼成长方形的一列" "12" #[option "14", option "13", option "12"],
    pick "恢复半张座位图" "156" #[option "78", option "156", option "72"]
  ]

def level15 : Level := withMoves {
    id := "pm-02-15"
    title := "第 27A 关 · 围绕中间数平均分"
    upstreamTitle := some "2.6；高斯求和拓展｜应用"
    intro := "展柜从 11 到 19 编号。把首尾两张卡的数都换成同一个平均值，要求总和不变。再求全排编号之和。"
    conclusion := "奇数项时中间卡原本就是这个平均数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ avg : Nat, (2*avg=11+19 ∧ 2*avg=12+18) ∧
      ∃ total : Nat, total=9*avg ∧ total=(List.range' 11 9).sum := by
        pm_step avg : Nat where 2*avg=11+19 ∧ 2*avg=12+18 using 15
        pm_finish total : Nat where total=9*avg ∧ total=(List.range' 11 9).sum using 135
    hints := #[hint "等差的对称两项平均数总在中间。", correction "等差的对称两项平均数总在中间。"]
    readings := #[concept2G]
  } #[
    pick "求能替代一对数卡的值" "14" #[option "15", option "14", option "16"],
    pick "把整排换成九个平均数" "120" #[option "120", option "150", option "135"]
  ]

def level16 : Level := withMoves {
    id := "pm-02-16"
    title := "第 24A 关 · 分配律也可以倒着用"
    upstreamTitle := some "2.4｜定理"
    intro := "两堆同宽点阵已经分别数成 a×k 与 b×k。证明先各加一排宽 k 再合并，与给原来的总排数增加两排相同。"
    conclusion := "提公因数能把面积计算还原为数排。"
    prelude := classroom
    context := #["a b k : Nat"]
    challenge := challenge% (a b k : Nat) :
      (a+1)*k+(b+1)*k=(a+b+2)*k := by
        rw [← Nat.add_mul]
        congr 1; omega
    hints := #[hint "把两块各自的公共宽度提出来。", correction "把两块各自的公共宽度提出来。"]
    readings := #[concept2]
  } #[
    fact "合并宽度相同的两块",
    fact "检查总排数多了两排"
  ] (wrongMoves := #[{id := "other", label := "把两堆的宽也加倍", code := "have bad : (2+1)*4+(3+1)*4=(2+3+2)*8 := by decide"}])

def level17 : Level := withMoves {
    id := "pm-02-17"
    title := "第 29A 关 · 首尾配对为什么保持等和"
    upstreamTitle := some "2.6；拓展｜定理"
    intro := "一对数卡原来和为 s。给小卡加 d，同时从大卡取走 d，证明新对的和仍为 s。"
    conclusion := "等差数列每向内移一对，等量一增一减，所以对称和不变。"
    prelude := classroom
    context := #["a b d s : Nat", "enough : d≤b", "h : a+b=s"]
    challenge := challenge% (a b d s : Nat) (enough : d≤b) (h : a+b=s) :
      (a+d)+(b-d)=s := by
        rw [← h]
        omega
    hints := #[hint "要先确认大卡上够取 d。", correction "要先确认大卡上够取 d。"]
    readings := #[concept2G]
  } #[
    fact "把原来的和放回右边",
    fact "将取下的一段移到另一端"
  ] (wrongMoves := #[{id := "other", label := "两张卡都加同样的数", code := "have bad : (1+1)+(9+1)=1+9 := by decide"}])

private def cardstrategies : Reading where
  lang := "zh"
  title := "概念与例题 · 同一个问题的不同算法"
  body := "可以改变中间步骤，只要每一步都保持题目给出的数量关系。先选一种方法独立走通，再比较另一种方法省掉了哪一步。\n\n**例**　19×6 可按 10 排和 9 排分开数，得到 60＋54。也可以先数 20 排再退 1 排，得到 120−6。两次都得 114。"

def level18 : Level := withMethods (withMoves {
    id := "pm-02-18"
    title := "第 29B 关 · 五张连续号码牌，怎样巧算"
    upstreamTitle := some "2.6；求和拓展｜应用"
    intro := "五张号码牌从 a 开始，每张比前一张大 1。证明总和等于五个中间数。选首尾配对，或者先数每张卡上都有的 a。"
    conclusion := "例如 11 至 15 的和是 5×13＝65。首尾和与按共同部分拆开，算的是同一列数。"
    prelude := classroom
    context := #["a : Nat"]
    challenge := challenge% (a : Nat) :
      a+(a+1)+(a+2)+(a+3)+(a+4)=5*(a+2) := by
        have outer : a+(a+4)=2*(a+2) := by omega
        have inner : (a+1)+(a+3)=2*(a+2) := by omega
        have pair : a+(a+1)+(a+2)+(a+3)+(a+4)=(a+(a+4))+((a+1)+(a+3))+(a+2) := by ac_rfl
        exact pair.trans (by omega)
    hints := #[hint "配对时别漏中间一张。拆共同底数时，要把偏移量 0、1、2、3、4 都算进去。", correction "“五个平均数”的结论依赖这列数等差。不能直接套到任意五张卡。"]
    readings := #[cardstrategies]
  } #[
    fact "配最外的两张",
    fact "配靠里的两张",
    fact "把两对和中间的一张排到一起",
    fact "用两对等和加回中间项"
  ] (wrongMoves := #[{id := "other", label := "把中间那张也算成一整对", code := "have wrong : 1+2+3+4+5=3*(1+5) := by decide"}])) "首尾配对" "两对各等于两个中间数，另有一张落单。" #[
    {
      name := "拆共同底数"
      tip := "每张都有 a，再把五张卡多出来的部分相加。"
      steps := #[
        ("数出多出来的十", "have extras : 0+1+2+3+4=5*2 := by decide"),
        ("从五张牌中提出共有的 a", "have parts : a+(a+1)+(a+2)+(a+3)+(a+4)=5*a+(0+1+2+3+4) := by omega"),
        ("用整数分配律反向合并", "exact parts.trans ((congrArg (fun n => 5*a+n) extras).trans (Nat.mul_add 5 a 2).symm)")
      ]
    }
  ]

def world : World where
  id := "pm-02"
  title := "第2章　运算定律与巧算"
  group := "自然数"
  description := "§2.1–2.6；拓展高斯求和。先移动加数与括号，再找相等的配对。"
  prerequisites := #["pm-01"]
  levels := #[
    level01, level02, level11, level03, level16, level04, level12,
    level05, level06, level15, level07, level13, level08, level17,
    level18, level09, level14, level10
  ]

end PrimaryMath.C02
