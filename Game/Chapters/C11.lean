import Game.Chapters.PlaceValue

/-! 第11章　换进制 · §11.1–11.4。改变装满一盒的门槛，再迁移展开与进位。 -/

namespace PrimaryMath.C11
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-11-1"
    title := "第 89 关 · 七颗就要进位"
    upstreamTitle := some "11.1"
    intro := "七颗换一盒。十进制的 7，写成七进制是什么？"
    conclusion := "七进制每一位只用 0 到 6。"
    prelude := classroom
    challenge := challenge% :
      ∃ boxes : Nat, (boxes=7/7) ∧
      ∃ digits : List Nat, PMath.readsAs 7 digits 7 ∧ digits.head?=some boxes := by
        pm_step boxes : Nat where boxes=7/7 using 1
        pm_finish digits : List Nat where PMath.readsAs 7 digits 7 ∧ digits.head?=some boxes using [1,0]
    hints := #[hint "一满盒、零散颗。", correction "一满盒、零散颗。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "现在改变装盒的规则。在七进制中每七颗进一；在二进制中每两颗进一。每一位能写的数字都小于装满一盒所需的颗数。"}
    ]
  } #[
    pick "每七颗换一盒" "0" #[option "7", option "1", option "0"],
    pick "把盒数与余数写成七进制" "[7]" #[option "[1,0]" "10₇", option "[7]" "7₇", option "[0,1]" "01₇"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-11-2"
    title := "第 90 关 · 展开七进制位值"
    upstreamTitle := some "11.2"
    intro := "七进制 203 对应十进制几？"
    conclusion := "2×49＋0×7＋3＝101。"
    prelude := classroom
    challenge := challenge% :
      ∃ place : Nat, (place=7^2) ∧
      ∃ value : Nat, value=2*place+3 ∧ PMath.readsAs 7 [2,0,3] value := by
        pm_step place : Nat where place=7^2 using 49
        pm_finish value : Nat where value=2*place+3 ∧ PMath.readsAs 7 [2,0,3] value using 2*place+3
    hints := #[hint "两盒大盒，每大盒有 7×7 颗，再加 3。", correction "两盒大盒，每大盒有 7×7 颗，再加 3。"]
  } #[
    pick "给左栏标一份的数量" "100" #[option "49", option "100", option "14"],
    pick "读出两大盒和三散颗" "2*100+3" #[option "2*100+3" "沿用十进制的百位", option "2*7+3" "漏掉中间的零位", option "2*place+3" "两个高位单位加三个一"]
  ]
  (previous := some "refine ⟨101, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-11-3"
    title := "第 91 关 · 七进制从十六数下一位"
    upstreamTitle := some "11.3"
    intro := "七进制 16 加 1，结果用七进制写。"
    conclusion := "两盒各七。"
    prelude := classroom
    challenge := challenge% :
      ∃ carry : Nat, (6+1=7*carry) ∧
      ∃ digits : List Nat, PMath.readsAs 7 digits (PMath.readIn 7 [1,6]+1) ∧ digits.head?=some (1+carry) := by
        pm_step carry : Nat where 6+1=7*carry using 1
        pm_finish digits : List Nat where PMath.readsAs 7 digits (PMath.readIn 7 [1,6]+1) ∧ digits.head?=some (1+carry) using [2,0]
    hints := #[hint "个位的六再来一个要进位。", correction "个位的六再来一个要进位。"]
  } #[
    pick "在个位满七时换盒" "0" #[option "0", option "7", option "1"],
    pick "填写结果的七进制数位" "[1,7]" #[option "[1,0]" "10₇", option "[2,0]" "20₇", option "[1,7]" "17₇"]
  ]
  (previous := some "refine ⟨20, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-11-4"
    title := "第 92 关 · 二进制连续进位"
    upstreamTitle := some "11.4"
    intro := "二进制 101 加 11，结果用二进制写。"
    conclusion := "十进制验算 5＋3＝8。"
    prelude := classroom
    challenge := challenge% :
      ∃ sum : Nat, (sum=PMath.readIn 2 [1,0,1]+PMath.readIn 2 [1,1]) ∧
      ∃ digits : List Nat, PMath.readsAs 2 digits sum := by
        pm_step sum : Nat where sum=PMath.readIn 2 [1,0,1]+PMath.readIn 2 [1,1] using 8
        pm_finish digits : List Nat where PMath.readsAs 2 digits sum using [1,0,0,0]
    hints := #[hint "从右往左，每满二就进一。", correction "二进制的每栏只能放 0 或 1。再按八、四、二、一的单位把所选数串读一遍。"]
  } #[
    pick "把两排二进制积木的量合并" "6" #[option "1000", option "8", option "6"],
    pick "按满二进一写出数字串" "[1,1,0]" #[option "[1,0,0,0]" "1000₂", option "[1,1,0]" "110₂", option "[2,0,0]" "200₂"]
  ]
  (previous := some "refine ⟨1000, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-11-5"
    title := "第 93 关 · 二的整组与个位"
    upstreamTitle := some "11.4"
    intro := "二进制 1011 的末位与十进制的哪个余数有关？求它表示的数除以二的余数。"
    conclusion := "11＝2×5＋1；二进制的末位由除二余数恢复。"
    prelude := classroom
    challenge := challenge% :
      ∃ groups : Nat, (groups=PMath.readIn 2 [1,0,1]) ∧
      ∃ last : Nat, 2*groups+last=PMath.readIn 2 [1,0,1,1] ∧ last<2 := by
        pm_step groups : Nat where groups=PMath.readIn 2 [1,0,1] using 5
        pm_finish last : Nat where 2*groups+last=PMath.readIn 2 [1,0,1,1] ∧ last<2 using 1
    hints := #[hint "所有更高位都含因数二。", correction "所有更高位都含因数二。"]
  } #[
    pick "先读末位左边的前缀" "10" #[option "5", option "10", option "3"],
    pick "用除二余数恢复末位" "0" #[option "0", option "2", option "1"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-11-6"
    title := "第 94 关 · 换个底数还能打包吗"
    upstreamTitle := some "11.1–11.2"
    intro := "一盒改装 b 颗。照原样证明多一盒就是多 b 颗。"
    conclusion := "进位的结构保留，换的是底数；记数进制约定 b 至少为二。"
    prelude := classroom
    context := #["b q r : Nat"]
    challenge := challenge% (b q r : Nat) :
      b*(q+1)+r=b*q+(b+r) := by
        rw [Nat.mul_add, Nat.mul_one]
        rw [Nat.add_assoc]
    hints := #[hint "沿用十进制的分配与分组。", correction "每盒的容量已经换成 b，展开一盒应贡献 b。"]
  } #[
    fact "打开多出的一盒",
    fact "把余下的散颗归在一起"
  ] (wrongMoves := #[{id := "other", label := "改进制后仍按十颗装盒", code := "have decimal : b*(q+1)=b*q+10 := by omega"}])

private def concept11 : Reading where
  lang := "zh"
  title := "概念与例题 · 底数与进位"
  body := "b 进制每满 b 份进一，合法数位是 0 至 b−1。从右往左单位是 1、b、b²……\n\n**例**　四进制的 13 表示一个四和三个一，共七。再加一，个位满四，写成四进制 20。"

def level07 : Level := withMoves {
    id := "pm-11-7"
    title := "第 89A 关 · 五进制的数字表"
    upstreamTitle := some "11.1｜定义"
    intro := "五个一换一捆。在一栏中选最大的合法数字，再给它加一，写新号码。"
    conclusion := "任一进制都在本栏装满时向左进一。"
    prelude := classroom
    challenge := challenge%  :
      ∃ digit : Nat, (digit+1=5) ∧
      ∃ nextDigits : List Nat, PMath.readsAs 5 nextDigits (digit+1) := by
        pm_step digit : Nat where digit+1=5 using 4
        pm_finish nextDigits : List Nat where PMath.readsAs 5 nextDigits (digit+1) using [1,0]
    hints := #[hint "数位要比底数小。", correction "数位要比底数小。"]
    readings := #[concept11]
  } #[
    pick "挑最大数位" "5" #[option "5", option "9", option "4"],
    pick "把进位写出来" "[5]" #[option "[0,1]" "01₅", option "[1,0]" "10₅", option "[5]" "5₅"]
  ]

def level08 : Level := withMoves {
    id := "pm-11-8"
    title := "第 91A 关 · 七进制退位一次值多少"
    upstreamTitle := some "11.3｜例题"
    intro := "从七进制 30 中减去 4。先打开一个七捆，再将剩余量写成七进制。"
    conclusion := "换了底数，退位时兑换的散颗数也跟着变。"
    prelude := classroom
    challenge := challenge%  :
      ∃ singles : Nat, (2*7+singles=PMath.readIn 7 [3,0]) ∧
      ∃ digits : List Nat, PMath.readsAs 7 digits (2*7+singles-4) := by
        pm_step singles : Nat where 2*7+singles=PMath.readIn 7 [3,0] using 7
        pm_finish digits : List Nat where PMath.readsAs 7 digits (2*7+singles-4) using [2,3]
    hints := #[hint "打开一捆只得到七个一。", correction "打开一捆只得到七个一。"]
    readings := #[concept11]
  } #[
    pick "记录打开后的散颗" "10" #[option "3", option "7", option "10"],
    pick "写出剩余量" "[2,6]" #[option "[2,3]" "23₇", option "[2,6]" "26₇", option "[3,3]" "33₇"]
  ]

def level09 : Level := withMoves {
    id := "pm-11-9"
    title := "第 93A 关 · 把计数器从十进制译回二进制"
    upstreamTitle := some "11.4｜应用"
    intro := "计数器给出十进制 13。先判断个位，再用 8、4、2、1 四栏写出结果。"
    conclusion := "分栏的权值与反复除二的余数相互核对。"
    prelude := classroom
    challenge := challenge%  :
      ∃ last : Nat, (last=13%2) ∧
      ∃ code : List Nat, PMath.readsAs 2 code 13 ∧ code.getLast?=some last := by
        pm_step last : Nat where last=13%2 using 1
        pm_finish code : List Nat where PMath.readsAs 2 code 13 ∧ code.getLast?=some last using [1,1,0,1]
    hints := #[hint "奇数的最低二进制位为一。", correction "奇数的最低二进制位为一。"]
    readings := #[concept11]
  } #[
    pick "取最低位" "0" #[option "1", option "0", option "2"],
    pick "拼四栏权值" "[1,0,1,1]" #[option "[1,0,1,1]" "1011₂", option "[1,1,1,0]" "1110₂", option "[1,1,0,1]" "1101₂"]
  ]

def level10 : Level := withMoves {
    id := "pm-11-10"
    title := "第 90A 关 · 底数决定可用的刻度"
    upstreamTitle := some "11.1–11.2｜定义"
    intro := "同一张字符牌 100 可以用二进制读，也可以用五进制读。算出两次数值。"
    conclusion := "没有说明进制时，单凭字符并不能唯一决定数值。"
    prelude := classroom
    challenge := challenge%  :
      ∃ two : Nat, (PMath.readsAs 2 [1,0,0] two) ∧
      ∃ five : Nat, PMath.readsAs 5 [1,0,0] five := by
        pm_step two : Nat where PMath.readsAs 2 [1,0,0] two using 4
        pm_finish five : Nat where PMath.readsAs 5 [1,0,0] five using 25
    hints := #[hint "最左边是一份底数的平方。", correction "最左边是一份底数的平方。"]
    readings := #[concept11]
  } #[
    pick "用二进制读" "100" #[option "100", option "2", option "4"],
    pick "用五进制读" "5" #[option "100", option "25", option "5"]
  ]

def level11 : Level := withMoves {
    id := "pm-11-11"
    title := "第 92A 关 · 二进制左移一位为什么翻倍"
    upstreamTitle := some "11.2、11.4｜定理"
    intro := "已读的二进制部分值为 q，末位为 u。再接零得到多少？证明原来两部分都翻倍。"
    conclusion := "接零改变已有各位的单位，原总值乘底数。"
    prelude := classroom
    context := #["q u : Nat"]
    challenge := challenge% (q u : Nat) :
      (2*q+u)*2+0=2*q*2+u*2 := by
        rw [Nat.add_zero]
        exact Nat.add_mul _ _ _
    hints := #[hint "把最外层的两倍分配给两项。", correction "把最外层的两倍分配给两项。"]
    readings := #[concept11]
  } #[
    fact "零位本身没有新增散颗",
    fact "将翻倍分给整组和零头"
  ] (wrongMoves := #[{id := "other", label := "接零只把数加二", code := "have bad : (2*3+1)*2=2*3+1+2 := by decide"}])

def world : World where
  id := "pm-11"
  title := "第11章　换进制"
  group := "自然数"
  description := "§11.1–11.4。改变装满一盒的门槛，再迁移展开与进位。"
  prerequisites := #["pm-10"]
  levels := #[
    level01, level07, level02, level10, level03, level08, level04,
    level11, level05, level09, level06, PlaceValue.anyBase, PlaceValue.baseTransfer
  ]

end PrimaryMath.C11
