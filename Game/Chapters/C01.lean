import Game.Chapters.PlaceValue
import Game.Chapters.Decimal

/-! 第1章　位值制 · §1.1–1.8。先把散珠装盒，再用数位、展开式和数轴表示同一个数。 -/

namespace PrimaryMath.C01
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-01-1"
    title := "第 1 关 · 把十格盒装满"
    upstreamTitle := some "1.1"
    intro := "盒里有九颗珠子，盒外还有一颗。怎样让十格盒刚好装满？"
    conclusion := "十颗换一盒，数量保持相等。"
    prelude := classroom
    challenge := challenge% :
      ∃ gap : Nat, (9+gap=10) ∧
      ∃ full : Nat, full=9+gap := by
        pm_step gap : Nat where 9+gap=10 using 1
        pm_finish full : Nat where full=9+gap using 10
    hints := #[hint "一盒有十格，数一数还空几格。", correction "一盒有十格，数一数还空几格。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "先从左到右数珠子，每碰一颗就报下一个数。一排十颗可收进一个盒子。你可以用同样多的散珠换回盒子。一格放一颗，空几格就还能放几颗。"},
      {lang := "zh", title := "在图上试一试", body := "```\n● ● ● ● ●\n● ● ● ● □   + ●\n```"}
    ]
  } #[
    pick "补上空格" "9" #[option "9", option "0", option "1"],
    pick "数装满后的珠子" "9" #[option "11", option "10", option "9"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-01-2"
    title := "第 2 关 · 十三颗怎样装盒"
    upstreamTitle := some "1.2"
    intro := "13 颗装满一盒后，还散着几颗？"
    conclusion := "一个十和三个一写成 13。"
    prelude := classroom
    challenge := challenge% :
      ∃ boxes : Nat, (boxes*10≤13 ∧ 13<(boxes+1)*10) ∧
      ∃ loose : Nat, 10*boxes+loose=13 ∧ loose<10 := by
        pm_step boxes : Nat where boxes*10≤13 ∧ 13<(boxes+1)*10 using 1
        pm_finish loose : Nat where 10*boxes+loose=13 ∧ loose<10 using 3
    hints := #[hint "先拿走装进盒子的十颗。", correction "先拿走装进盒子的十颗。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n十位       个位\n[满盒]     ● ● ●\n```"}
    ]
  } #[
    pick "圈出满盒数" "2" #[option "0", option "1", option "2"],
    pick "数盒外的散珠" "13" #[option "3", option "13", option "2"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-01-3"
    title := "第 3 关 · 哪一桌有两盒"
    upstreamTitle := some "1.2"
    intro := "12 和 21 中，哪一个有两满盒？"
    conclusion := "21 是两个十加一个一。"
    prelude := classroom
    challenge := challenge% :
      ∃ ones : Nat, (2*10+ones=21 ∧ ones<10) ∧
      ∃ digits : List Nat, PMath.readsAs 10 digits (2*10+ones) := by
        pm_step ones : Nat where 2*10+ones=21 ∧ ones<10 using 1
        pm_finish digits : List Nat where PMath.readsAs 10 digits (2*10+ones) using [2,1]
    hints := #[hint "从右边数第二位表示十的个数。", correction "从右边数第二位表示十的个数。"]
  } #[
    pick "读出两盒旁的散珠数" "2" #[option "1", option "2", option "10"],
    pick "把盒数和散珠数按位排好" "[1,2]" #[option "[1,2]" "12", option "[2,0]" "20", option "[2,1]" "21"]
  ]
  (previous := some "refine ⟨21, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-01-4"
    title := "第 4 关 · 空栏挂哪张牌"
    upstreamTitle := some "1.7"
    intro := "两满盒、零颗散珠，号码牌怎样写？"
    conclusion := "0 占着个位。"
    prelude := classroom
    challenge := challenge% :
      ∃ loose : Nat, (2*10+loose=20 ∧ loose<10) ∧
      ∃ digits : List Nat, PMath.readsAs 10 digits (2*10+loose) := by
        pm_step loose : Nat where 2*10+loose=20 ∧ loose<10 using 0
        pm_finish digits : List Nat where PMath.readsAs 10 digits (2*10+loose) using [2,0]
    hints := #[hint "左边记盒数，右边也要挂牌。", correction "左边记盒数，右边也要挂牌。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n十位              个位\n[满盒] [满盒]       □\n```"}
    ]
  } #[
    pick "给空的个位挂牌" "2" #[option "2", option "10", option "0"],
    pick "拼出十进制号码" "[2]" #[option "[0,2]" "02", option "[2,0]" "20", option "[2]" "2"]
  ]
  (previous := some "refine ⟨20, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-01-5"
    title := "第 5 关 · 十一颗散珠再换盒"
    upstreamTitle := some "1.2"
    intro := "一满盒和 11 颗散珠，一共几颗？"
    conclusion := "两盒一颗和一盒十一颗一样多。"
    prelude := classroom
    challenge := challenge% :
      ∃ packed : Nat, (packed*10≤11 ∧ 11<(packed+1)*10) ∧
      ∃ leftover : Nat, (packed*10+leftover=11) ∧
      ∃ total : Nat, total=(1+packed)*10+leftover := by
        pm_step packed : Nat where packed*10≤11 ∧ 11<(packed+1)*10 using 1
        pm_step leftover : Nat where packed*10+leftover=11 using 1
        pm_finish total : Nat where total=(1+packed)*10+leftover using (1+packed)*10+leftover
    hints := #[hint "再圈出十颗，换成一盒。", correction "再圈出十颗，换成一盒。"]
  } #[
    pick "把散珠再装满几盒" "0" #[option "2", option "1", option "0"],
    pick "留下未满一盒的珠子" "10" #[option "1", option "10", option "11"],
    pick "合并原盒和新盒" "1+packed+leftover" #[option "1+packed+leftover" "只加盒数与散珠数", option "10+leftover" "只算原来的一盒", option "(1+packed)*10+leftover" "两盒的量加散珠"]
  ]
  (previous := some "refine ⟨21, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-01-6"
    title := "第 6 关 · 九加四先凑十"
    upstreamTitle := some "1.3"
    intro := "盒里有九颗，盒外有四颗。先凑满一盒，再数剩下的。盒外剩得更多时，为什么还能用这个办法？"
    conclusion := "9＋4＝(9＋1)＋3。"
    prelude := classroom
    challenge := challenge% :
      ∃ move : Nat, (9+move=10) ∧
      ∃ rest : Nat, (move+rest=4) ∧
      ∃ total : Nat, (total=10+rest) ∧
      (∀ r : Nat, 9+(1+r)=10+r) := by
        pm_step move : Nat where 9+move=10 using 1
        pm_step rest : Nat where move+rest=4 using 3
        pm_step total : Nat where total=10+rest using 10+rest
        intro r
        pm_rewrite (10 : Nat) using (9+1)
        exact (Nat.add_assoc 9 1 r).symm
    hints := #[hint "等号两边要一样多。", correction "从四颗里移走的那一份既要把九补成十，也要算在原来的四颗里。若又把四颗全加上，就重复数了。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n● ● ● ● ●    ● ● ● ● □\n另一堆：● ● ● ●\n```"}
    ]
  } #[
    pick "选从四颗中移出的数量" "4" #[option "1", option "4", option "3"],
    pick "拆出四颗的另一份" "2" #[option "2", option "4", option "3"],
    pick "数整盒和剩余的珠子" "9+rest" #[option "10+4" "满盒再加原来的四颗", option "10+rest" "一满盒加余珠", option "9+rest" "九颗加余珠"],
    fact "给剩下的那堆珠子命名",
    pick "把一盒拆成九颗和补入的颗数" "(9+2)" #[option "(9+2)" "九加二", option "(9+3)" "九加三", option "(9+1)" "九加一"],
    fact "移动括号先装满一盒"
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-01-7"
    title := "第 7 关 · 换个数也能凑十"
    upstreamTitle := some "1.3"
    intro := "8＋7。你给 8 移去几颗就刚好满盒？"
    conclusion := "7 拆成 2 和 5，所以答案是 15。"
    prelude := classroom
    challenge := challenge% :
      ∃ move : Nat, (8+move=10) ∧
      ∃ rest : Nat, (move+rest=7) ∧
      ∃ total : Nat, total=10+rest := by
        pm_step move : Nat where 8+move=10 using 2
        pm_step rest : Nat where move+rest=7 using 5
        pm_finish total : Nat where total=10+rest using 15
    hints := #[hint "先算盒里的空格。", correction "先算盒里的空格。"]
  } #[
    pick "给八颗补足一盒" "1" #[option "1", option "5", option "2"],
    pick "找七颗中剩下的一份" "7" #[option "3", option "5", option "7"],
    pick "把满盒与余珠相加" "17" #[option "15", option "17", option "12"]
  ]
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level08 : Level := withMoves {
    id := "pm-01-8"
    title := "第 8 关 · 进的一个十"
    upstreamTitle := some "1.6"
    intro := "27＋5 换盒后得到几个十？"
    conclusion := "2×10＋12＝3×10＋2，得 32。"
    prelude := classroom
    challenge := challenge% :
      ∃ carry : Nat, (carry=(7+5)/10) ∧
      ∃ tens : Nat, (tens=2+carry) ∧
      ∃ ones : Nat, ones<10 ∧ tens*10+ones=27+5 := by
        pm_step carry : Nat where carry=(7+5)/10 using 1
        pm_step tens : Nat where tens=2+carry using 2+carry
        pm_finish ones : Nat where ones<10 ∧ tens*10+ones=27+5 using 2
    hints := #[hint "个位凑出一盒，把它移到左栏。", correction "进到十位的 1 表示一捆。先在个位圈出十颗，再给原来的两捆加一捆。"]
  } #[
    pick "把满十的一组送到左栏" "2" #[option "12", option "1", option "2"],
    pick "数现在共有几个十" "2+10*carry" #[option "2+carry" "原十位加进位", option "2+10*carry" "原十位加十倍进位", option "carry" "只留下新盒"],
    pick "给个位挂牌" "12" #[option "12", option "5", option "2"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level09 : Level := withMoves {
    id := "pm-01-9"
    title := "第 9 关 · 打开一盒再减"
    upstreamTitle := some "1.2"
    intro := "从 32 拿走 5。先打开一盒，拿走前有几颗散珠？"
    conclusion := "2 个十和 12 个一还是 32；送出后剩 27。"
    prelude := classroom
    challenge := challenge% :
      ∃ boxes : Nat, (boxes+1=3) ∧
      ∃ singles : Nat, (10*boxes+singles=32) ∧
      ∃ result : Nat, result=10*boxes+(singles-5) := by
        pm_step boxes : Nat where boxes+1=3 using 2
        pm_step singles : Nat where 10*boxes+singles=32 using 12
        pm_finish result : Nat where result=10*boxes+(singles-5) using 10*boxes+(singles-5)
    hints := #[hint "原有两颗，盒里又倒出十颗。", correction "原有两颗，盒里又倒出十颗。"]
  } #[
    pick "打开一盒后数满盒" "3" #[option "2", option "3", option "1"],
    pick "在拿走前数散珠" "2" #[option "2", option "7", option "12"],
    pick "送出五颗再合计" "10*(boxes+1)+(singles-5)" #[option "10*boxes+singles" "全都算回去", option "10*boxes+(singles-5)" "先从散珠拿走五颗，再加满盒", option "10*(boxes+1)+(singles-5)" "保留拆掉的盒再算散珠"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level10 : Level := withMoves {
    id := "pm-01-10"
    title := "第 10 关 · 修正四十五"
    upstreamTitle := some "1.2"
    intro := "小禾把 41－6 算成 45。改好后的答案呢？"
    conclusion := "3 个十和 11 个一，拿去 6 个一，剩 35。"
    prelude := classroom
    challenge := challenge% :
      ∃ tens : Nat, (10*tens+11=41) ∧
      ∃ ones : Nat, (ones+6=11) ∧
      ∃ result : Nat, result=10*tens+ones ∧ result+6=41 := by
        pm_step tens : Nat where 10*tens+11=41 using 3
        pm_step ones : Nat where ones+6=11 using 5
        pm_finish result : Nat where result=10*tens+ones ∧ result+6=41 using 10*tens+ones
    hints := #[hint "打开一盒后，桌上还剩几个满盒？", correction "拿走六颗只改变散珠，开盒已经让十位少了一盒。改好结果后加回六颗核对。"]
  } #[
    pick "检查打开一盒后的十位" "4" #[option "4", option "2", option "3"],
    pick "在散珠栏完成减法" "7" #[option "6", option "5", option "7"],
    pick "合栏并用加法验算" "10*4+ones" #[option "10*tens+ones" "按十位和个位复原", option "10*4+ones" "仍用原十位的四盒", option "tens+ones" "只加两栏数字"]
  ]
  (previous := some "refine ⟨35, ?_⟩\ndecide +kernel")

def level11 : Level := withMoves {
    id := "pm-01-11"
    title := "第 11 关 · 给数轴定刻度"
    upstreamTitle := some "1.4–1.5"
    intro := "数轴从 30 到 40 分五个相等的小格，从 30 向右走三格到哪？"
    conclusion := "每格 2；36 在 35 的右边，所以更大。"
    prelude := classroom
    challenge := challenge% :
      ∃ stride : Nat, (5*stride=40-30) ∧
      ∃ point : Nat, point=30+3*stride := by
        pm_step stride : Nat where 5*stride=40-30 using 2
        pm_finish point : Nat where point=30+3*stride using 30+3*stride
    hints := #[hint "先求每格代表多少，再比较新点和 35。", correction "先求每格代表多少，再比较新点和 35。"]
  } #[
    pick "求一个小格的长度" "5" #[option "10", option "2", option "5"],
    pick "从三十向右走三格" "30+3" #[option "30+3*stride" "起点加三格的长度", option "30+3" "起点只加格数", option "3*stride" "忽略起点"]
  ]
  (previous := some "refine ⟨36, ?_⟩\ndecide +kernel")

def level12 : Level := withMoves {
    id := "pm-01-12"
    title := "第 12 关 · 读出空十位"
    upstreamTitle := some "1.6–1.8"
    intro := "读一张阿拉伯数字牌：4×100＋0×10＋6 写成什么数？"
    conclusion := "相同十个数字借助位置可记录任意自然数。"
    prelude := classroom
    challenge := challenge% :
      ∃ digits : List Nat, (digits=[4,0,6]) ∧
      ∃ number : Nat, PMath.readIn 10 digits=number := by
        pm_step digits : List Nat where digits=[4,0,6] using [4,0,6]
        pm_finish number : Nat where PMath.readIn 10 digits=number using 406
    hints := #[hint "把百、十、个三栏各填一位。", correction "把百、十、个三栏各填一位。"]
  } #[
    pick "按百、十、个放数字牌" "[4,6]" #[option "[4,0,6]" "百4 十0 个6", option "[4,6]" "十4 个6", option "[4,6,0]" "百4 十6 个0"],
    pick "按位置读出总数" "46" #[option "46", option "460", option "406"]
  ]
  (previous := some "refine ⟨406, ?_⟩\ndecide +kernel")

def level13 : Level := withMoves {
    id := "pm-01-13"
    title := "第 13 关 · 十个十再换一百"
    upstreamTitle := some "1.2"
    intro := "十位可以放 12 颗“十珠”吗？把 12 个十重新打包后，百位填几？"
    conclusion := "余下两个十，120 得到标准写法。"
    prelude := classroom
    challenge := challenge% :
      ∃ hundreds : Nat, (hundreds=12/10) ∧
      ∃ tens : Nat, hundreds*10+tens=12 ∧ tens<10 := by
        pm_step hundreds : Nat where hundreds=12/10 using 1
        pm_finish tens : Nat where hundreds*10+tens=12 ∧ tens<10 using 2
    hints := #[hint "十个十再换一百。", correction "十个十再换一百。"]
  } #[
    pick "把十二个十重新打包" "10" #[option "10", option "12", option "1"],
    pick "保留还没有成百的十" "12" #[option "0", option "2", option "12"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level14 : Level := withMoves {
    id := "pm-01-14"
    title := "第 14 关 · 同一个五移一栏"
    upstreamTitle := some "1.6"
    intro := "5070 中的 5 与 507 中的 5，前者的数值是后者的多少倍？"
    conclusion := "数字相同，数位每向左一栏值增十倍。"
    prelude := classroom
    challenge := challenge% :
      ∃ before : Nat, (before=5*100) ∧
      ∃ factor : Nat, before*factor=5*1000 := by
        pm_step before : Nat where before=5*100 using 500
        pm_finish factor : Nat where before*factor=5*1000 using 10
    hints := #[hint "前者在千位，后者在百位。", correction "前者在千位，后者在百位。"]
  } #[
    pick "读 507 中五的数值" "5" #[option "50", option "500", option "5"],
    pick "算千位比百位大几倍" "100" #[option "10", option "100", option "1"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level15 : Level := withMoves {
    id := "pm-01-15"
    title := "第 15 关 · 擦掉中间的零"
    upstreamTitle := some "1.7"
    intro := "把 406 中间的零擦掉得到 46，数值减少多少？"
    conclusion := "百位的 400 变成十位的 40。"
    prelude := classroom
    challenge := challenge% :
      ∃ newValue : Nat, (PMath.readIn 10 [4,6]=newValue) ∧
      ∃ loss : Nat, newValue+loss=PMath.readIn 10 [4,0,6] := by
        pm_step newValue : Nat where PMath.readIn 10 [4,6]=newValue using 46
        pm_finish loss : Nat where newValue+loss=PMath.readIn 10 [4,0,6] using 360
    hints := #[hint "比较 4 所在的数位。", correction "比较 4 所在的数位。"]
  } #[
    pick "读擦掉零后的号码" "406" #[option "46", option "406", option "460"],
    pick "量被擦去的数值差" "0" #[option "0", option "36", option "360"]
  ]
  (previous := some "refine ⟨360, ?_⟩\ndecide +kernel")

def level16 : Level := withMoves {
    id := "pm-01-16"
    title := "第 16 关 · 三个数字记九百九十九"
    upstreamTitle := some "1.1、1.8"
    intro := "记数史里的难题：若每个数都画同样多道刻痕，记 999 需 999 道。用位值制写 999，只需写几个数字？"
    conclusion := "印度发展、经阿拉伯数学家传播的十进位记数，让有限的符号表示任意大的数。"
    prelude := classroom
    challenge := challenge% :
      ∃ cards : List Nat, (PMath.readsAs 10 cards 999) ∧
      ∃ count : Nat, count=cards.length := by
        pm_step cards : List Nat where PMath.readsAs 10 cards 999 using [9,9,9]
        pm_finish count : Nat where count=cards.length using 3
    hints := #[hint "同一个 9 在三处分别表示多少？", correction "同一个 9 在三处分别表示多少？"]
  } #[
    pick "选够用的位值牌" "[9,9]" #[option "[9,9]" "99", option "[9,0,9]" "909", option "[9,9,9]" "999"],
    pick "数用掉的数字牌" "9" #[option "999", option "3", option "9"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level17 : Level := withMoves {
    id := "pm-01-17"
    title := "第 17 关 · 十个一换一十"
    upstreamTitle := some "1.1–1.2"
    intro := "把十位已有的盒数叫 t，散珠中另外十颗已圈好，其余叫 u。证明换盒前后一样多。"
    conclusion := "左栏加一盒，右栏少十颗，两次变化抵消。"
    prelude := classroom
    context := #["t u : Nat"]
    challenge := challenge% (t u : Nat) :
      10*(t+1)+u=10*t+(10+u) := by
        rw [Nat.mul_add]
        rw [Nat.mul_one]
        rw [Nat.add_assoc]
    hints := #[hint "先打开“多一盒”的括号，再按十位、个位重排。", correction "一盒含十颗；给盒数加一后，右边要多出十颗。"]
  } #[
    fact "把新增的一盒展开",
    fact "把一盒读成十颗",
    fact "把散珠重新分组"
  ] (wrongMoves := #[{id := "other", label := "把新增一盒记作加一", code := "have byOne : 10*(t+1)=10*t+1 := by omega"}])

def level18 : Level := withMoves {
    id := "pm-01-18"
    title := "第 18 关 · 每向左一位为什么乘十"
    upstreamTitle := some "1.2"
    intro := "用“十个小包扎成一个大包”证明，任意第 k 位的十份都能换成左邻位的一份。个位编号为零。"
    conclusion := "每一列的单位由前一列的十份构成。"
    prelude := classroom
    context := #["k : Nat"]
    challenge := challenge% (k : Nat) :
      10^k*10=10^(k+1) := by
        exact (Nat.pow_succ 10 k).symm
    hints := #[hint "10 的下一次幂定义为原幂再乘 10。", correction "可试个位的单位 1。十份应当得到 10。"]
  } #[
    fact "把左邻位按幂的定义展开"
  ] (wrongMoves := #[{id := "other", label := "把左邻位写成原位加十", code := "have plus : 10^(k+1)=10^k+10 := by omega"}])

def level19 : Level := withMoves {
    id := "pm-01-19"
    title := "第 19 关 · 读出三栏"
    upstreamTitle := some "1.3、1.6"
    intro := "用 h、t、u 分别记百、十、个。有人先拼百十两栏，再接个位。证明它等于按三栏相加。"
    conclusion := "逐位读入相当于把已有值乘十再加新位。"
    prelude := classroom
    context := #["h t u : Nat"]
    challenge := challenge% (h t u : Nat) :
      (h*10+t)*10+u=h*100+t*10+u := by
        rw [Nat.add_mul]
        rw [Nat.mul_assoc]
    hints := #[hint "先把最外层的十倍分到里面。", correction "每个已有数位都会随新添的一位左移。"]
  } #[
    fact "把十倍分给两项",
    fact "把两次乘十合起来"
  ] (wrongMoves := #[{id := "other", label := "只把十位左移", code := "have skip : (h*10+t)*10=h*10+t*10 := by omega"}])

def level20 : Level := withMoves {
    id := "pm-01-20"
    title := "第 20 关 · 中间的零占哪一栏"
    upstreamTitle := some "1.6–1.7"
    intro := "百位为 h，十位为零，个位为 u。为什么读数时要给中间的空位留位置？"
    conclusion := "漏去中间的一次乘十会把百位误作十位。"
    prelude := classroom
    context := #["h u : Nat"]
    challenge := challenge% (h u : Nat) :
      (h*10+0)*10+u=h*100+u := by
        rw [Nat.add_zero]
        rw [Nat.mul_assoc]
    hints := #[hint "把三栏读数式展开；空的是十位。", correction "空的是十位，百位依旧需要连续乘两次十。"]
  } #[
    fact "空十位贡献为零",
    fact "两次向左移合成百位"
  ] (wrongMoves := #[{id := "other", label := "擦掉中间的零和它的位置", code := "have skip : (h*10+0)*10=h*10 := by omega"}])

def level21 : Level := withMoves {
    id := "pm-01-21"
    title := "第 21 关 · 高位为何先比"
    upstreamTitle := some "1.5"
    intro := "两本数册，第一本有 t 捆和 u 支笔，第二本多一捆，即使没有散笔，证明第二本也更多。"
    conclusion := "比较同长度的整数时，第一处不同的高位决定大小。"
    prelude := classroom
    context := #["t u : Nat", "hu : u<10"]
    challenge := challenge% (t u : Nat) (hu : u<10) :
      10*t+u<10*(t+1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left hu _
    hints := #[hint "检查 u 少于十这个条件；一捆足以超过全部散笔。", correction "少一整盒和不足十颗的散珠必须一起比较。"]
  } #[
    fact "把多的一捆展开",
    fact "相同的整盒数加到不等式两边"
  ] (wrongMoves := #[{id := "other", label := "只比较两栏的散珠数", code := "exact hu"}])
  (previous := some "rw [Nat.mul_add]\nomega")

private def concept1 : Reading where
  lang := "zh"
  title := "概念与例题 · 十进位值"
  body := "十个一捆成一个十，十个十又捆成一个百。一个数字的值等于它乘所在数位的单位。\n\n**例**　在 204 中，2 数百，0 数十，4 数一。展开是 2×100＋0×10＋4。读回原数时，十位的空栏也要保留。"

def level22 : Level := withMoves {
    id := "pm-01-22"
    title := "第 2A 关 · 一捆作为一个计数单位"
    upstreamTitle := some "1.1–1.2｜定义"
    intro := "装满十根才扎一捆。桌上有十七根，先扎捆，再把散根写到个位。"
    conclusion := "十位数捆，个位数单根。"
    prelude := classroom
    challenge := challenge%  :
      ∃ bundles : Nat, (10*bundles≤17 ∧ 17<10*(bundles+1)) ∧
      ∃ loose : Nat, bundles*10+loose=17 := by
        pm_step bundles : Nat where 10*bundles≤17 ∧ 17<10*(bundles+1) using 1
        pm_finish loose : Nat where bundles*10+loose=17 using 7
    hints := #[hint "先问最多能扎几捆，再查剩下的根数少不少于十。", correction "先问最多能扎几捆，再查剩下的根数少不少于十。"]
    readings := #[concept1]
  } #[
    pick "扎尽满捆" "2" #[option "2", option "0", option "1"],
    pick "给散根挂牌" "17" #[option "1", option "7", option "17"]
  ]

def level23 : Level := withMoves {
    id := "pm-01-23"
    title := "第 4A 关 · 号码牌上的零能擦在哪里"
    upstreamTitle := some "1.7–1.8｜反例"
    intro := "读 302 和 320，分别算擦掉零后少了多少。"
    conclusion := "移动中间的零与删掉末尾的零会影响不同数位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, (32+a=PMath.readIn 10 [3,0,2]) ∧
      ∃ b : Nat, 32+b=PMath.readIn 10 [3,2,0] := by
        pm_step a : Nat where 32+a=PMath.readIn 10 [3,0,2] using 270
        pm_finish b : Nat where 32+b=PMath.readIn 10 [3,2,0] using 288
    hints := #[hint "先按位置读原数，再读同一张 32 号牌。", correction "先按位置读原数，再读同一张 32 号牌。"]
    readings := #[concept1]
  } #[
    pick "量中间零的影响" "0" #[option "27", option "270", option "0"],
    pick "量末尾零的影响" "270" #[option "288", option "270", option "0"]
  ]

def level24 : Level := withMoves {
    id := "pm-01-24"
    title := "第 11A 关 · 断掉的尺还可以量长度吗"
    upstreamTitle := some "1.4–1.5｜例题"
    intro := "尺上左端标 17，右端标 32。若把尺上所有刻度都加 8，木片还长多少？"
    conclusion := "整体平移后长度相同。"
    prelude := classroom
    challenge := challenge%  :
      ∃ gap : Nat, (17+gap=32) ∧
      ∃ moved : Nat, 17+8+moved=32+8 ∧ moved=gap := by
        pm_step gap : Nat where 17+gap=32 using 15
        pm_finish moved : Nat where 17+8+moved=32+8 ∧ moved=gap using 15
    hints := #[hint "量的是两端之间的间隔数。", correction "量的是两端之间的间隔数。"]
    readings := #[concept1]
  } #[
    pick "数原有的间隔" "16" #[option "15", option "16", option "49"],
    pick "平移后再测" "23" #[option "23", option "7", option "15"]
  ]

def level25 : Level := withMoves {
    id := "pm-01-25"
    title := "第 15A 关 · 三位号码的缺位"
    upstreamTitle := some "1.6｜应用"
    intro := "一本书的页码为 7□4，比 754 少 30。先还原页码，再拆出十位。"
    conclusion := "位值展开可以倒着用来找数字。"
    prelude := classroom
    challenge := challenge%  :
      ∃ page : Nat, (page+30=754) ∧
      ∃ digit : Nat, 700+10*digit+4=page := by
        pm_step page : Nat where page+30=754 using 724
        pm_finish digit : Nat where 700+10*digit+4=page using 2
    hints := #[hint "先恢复整个数，再拿掉 7 个百和 4 个一。", correction "先恢复整个数，再拿掉 7 个百和 4 个一。"]
    readings := #[concept1]
  } #[
    pick "补回数量关系" "784" #[option "784", option "734", option "724"],
    pick "恢复十位" "20" #[option "7", option "2", option "20"]
  ]

def level26 : Level := withMoves {
    id := "pm-01-26"
    title := "第 5A 关 · 一只盒子与一颗珠子同叫一吗"
    upstreamTitle := some "1.1–1.2｜反例"
    intro := "第一桌有一盒加一颗，第二桌只有两颗。先求两桌的总数差，再找要在第二桌添几颗才能一样多。"
    conclusion := "数量比较一定要先把各栏统一成同样的单位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Nat, (first=10+1) ∧
      ∃ need : Nat, 2+need=first := by
        pm_step first : Nat where first=10+1 using 11
        pm_finish need : Nat where 2+need=first using 9
    hints := #[hint "数字前的单位决定它值多少。", correction "数字前的单位决定它值多少。"]
    readings := #[concept1]
  } #[
    pick "把第一桌全换成散珠" "2" #[option "10", option "11", option "2"],
    pick "补足第二桌" "10" #[option "9", option "10", option "0"]
  ]

def level27 : Level := withMoves {
    id := "pm-01-27"
    title := "第 12A 关 · 倒着读三位展开式"
    upstreamTitle := some "1.6–1.7｜应用"
    intro := "已知 100a＋10b＋c＝508，a、b、c 都是数字。先求个位，再用剥去个位后的数读十位。"
    conclusion := "每个标准数位都可以从总数恢复。"
    prelude := classroom
    challenge := challenge%  :
      ∃ c : Nat, (c=508%10) ∧
      ∃ b : Nat, b=(508/10)%10 := by
        pm_step c : Nat where c=508%10 using 8
        pm_finish b : Nat where b=(508/10)%10 using 0
    hints := #[hint "除十取余后，剩余部分还可以再按十拆分。", correction "除十取余后，剩余部分还可以再按十拆分。"]
    readings := #[concept1]
  } #[
    pick "取第一次余数" "0" #[option "8", option "0", option "5"],
    pick "从剩下的五十中取余" "5" #[option "5", option "8", option "0"]
  ]

def level28 : Level := withMoves {
    id := "pm-01-28"
    title := "第 13A 关 · 读入两位等于先读十位再添个位"
    upstreamTitle := some "1.6｜定理"
    intro := "前面已有数 p，再接上数字 a、b。证明一次接两位与逐位接入的值相同。"
    conclusion := "位值展开可以从左至右累积。"
    prelude := classroom
    context := #["p a b : Nat"]
    challenge := challenge% (p a b : Nat) :
      (10*p+a)*10+b=100*p+10*a+b := by
        rw [Nat.add_mul]
        grind
    hints := #[hint "把第二次乘十先分配给两项。", correction "把第二次乘十先分配给两项。"]
    readings := #[concept1]
  } #[
    fact "打开乘十的括号",
    fact "重排十与数字的因子"
  ] (wrongMoves := #[{id := "other", label := "每添一位只给原数加十", code := "have bad : (3*10+2)*10+1=3+20+2+1 := by decide"}])

def level29 : Level := withMoves {
    id := "pm-01-29"
    title := "第 20A 关 · 高位相同时只比低位"
    upstreamTitle := some "1.5｜性质"
    intro := "两数十位完全相同。已知左个位较小，说明整个数也较小，再从整体的顺序还原个位的顺序。"
    conclusion := "同高位时，个位比较与整数比较等价。"
    prelude := classroom
    context := #["t a b : Nat"]
    challenge := challenge% (t a b : Nat) :
      10*t+a<10*t+b ↔ a<b := by
        constructor
        intro h; omega
        intro h; exact Nat.add_lt_add_left h _
    hints := #[hint "从两端同时移走相同的整捆。", correction "从两端同时移走相同的整捆。"]
    readings := #[concept1]
  } #[
    fact "分开去掉整捆和加回整捆",
    fact "从整体比较消去相同部分",
    fact "在个位顺序上加回同数整捆"
  ] (wrongMoves := #[{id := "other", label := "仅凭十位相同断定两数相同", code := "have bad : 31=38 := by decide"}])

def world : World where
  id := "pm-01"
  title := "第1章　位值制"
  group := "自然数"
  description := "§1.1–1.8。先把散珠装盒，再用数位、展开式和数轴表示同一个数。"
  prerequisites := #[]
  levels := #[
    level01, PlaceValue.regroup, PlaceValue.standardCard, PlaceValue.swapDigits,
    Decimal.grouping, Decimal.readBack, Decimal.expansion,
    level02, level22, level03, level04, level23, level05,
    level26, level06, level07, level08, level09, level10, level11,
    level24, level12, level27, level13, level28, level14, level15,
    level25, level16, level17, level18, level19, level20, level29,
    level21
  ]

end PrimaryMath.C01
