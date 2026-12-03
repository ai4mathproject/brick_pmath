import Game.Support

/-! Problems connecting regrouping, written algorithms and standard positional notation. -/

namespace PrimaryMath.PlaceValue
open Lean4Bricks

def regroupNote : Reading := {
  lang := "zh", title := "概念与例题 · 换单位时什么不变"
  body := "同一笔数量可以换单位来记。交换时要从旧的一栏拿走一份，再把它拆成新的一栏的十份。\n例如 301 − 146。先把 3 百 0 十 1 一改成 2 百 10 十 1 一，再改成 2 百 9 十 11 一。两张记录都值 301。第二次交换的那个十已经进了个位。"
}

def regroup : Level := withMoves {
  id := "pm-01-30", title := "第 1A 关 · 402 退位时，那个十去了哪里"
  upstreamTitle := some "1.2、5.3｜例题"
  intro := "算 402 − 178，小禾把 402 拆成了 3 个百、10 个十和 12 个一。把两次换单位分开，找出他在哪一步多记了什么。"
  conclusion := "402 先变成 3 百 10 十 2 一，再变成 3 百 9 十 12 一。小禾把给个位的那个十也留在了十位，所以他的记录值 412。"
  prelude := classroom
  challenge := challenge% :
    ∃ opened : Nat × Nat, (opened.1 + 1 = 4 ∧ 100*opened.1 + 10*opened.2 + 2 = 402) ∧
    ∃ loose : Nat × Nat, (loose.1 + 1 = opened.2 ∧ loose.2 = 2 + 10 ∧
      100*opened.1 + 10*loose.1 + loose.2 = 402) ∧
    ∃ extra : Nat, 402 + extra = 100*opened.1 + 10*opened.2 + loose.2 := by
      pm_step opened : Nat × Nat where opened.1 + 1 = 4 ∧ 100*opened.1 + 10*opened.2 + 2 = 402 using (3,10)
      pm_step loose : Nat × Nat where loose.1 + 1 = opened.2 ∧ loose.2 = 2 + 10 ∧ 100*opened.1 + 10*loose.1 + loose.2 = 402 using (9,12)
      pm_finish extra : Nat where 402 + extra = 100*opened.1 + 10*opened.2 + loose.2 using 10
  hints := #[hint "一次只换一栏。把一百放进十位后，个位应当还是原来的数。",
    correction "先算这张记录里的百、十、个一共值多少。换单位的前后，两边都应该值 402。"]
  readings := #[regroupNote]
} #[
  pick "先只打开一个百。哪张记录仍值 402？" "(4,10)"
    #[option "(4,10)" "4 百　10 十　2 一", option "(3,10)" "3 百　10 十　2 一",
      option "(3,1)" "3 百　1 十　2 一"],
  pick "再把一个十给个位。十位和个位各留下多少？" "(10,12)"
    #[option "(10,12)" "10 十　12 一", option "(9,2)" "9 十　2 一", option "(9,12)" "9 十　12 一"],
  pick "小禾多记了哪一份？" "100"
    #[option "1" "个位原有的一个一", option "10" "已经拆给个位的一个十",
      option "100" "最先打开的一个百"]
]

def standardCard : Level := withMoves {
  id := "pm-01-31", title := "第 1B 关 · 好几种拆法，几种写法"
  upstreamTitle := some "1.6–1.8｜定义"
  intro := "一张表每栏可以临时放十几份。写成十进制数字时，每栏却只占一个位置。请替 402 做一张临时记录、一张标准数牌，再替零做一张数牌。"
  conclusion := "3 百 9 十 12 一与 402 等值。标准数牌的每位都在 0 到 9 之间，正数从非零位写起。中间的零要保留，零本身写作 0。"
  prelude := classroom
  challenge := challenge% :
    ∃ ledger : List Nat, (ledger.head? ≠ some 0 ∧ PMath.readIn 10 ledger = 402 ∧
      ¬ PMath.readsAs 10 ledger 402) ∧
    ∃ digits : List Nat, (PMath.readsAs 10 digits (PMath.readIn 10 ledger)) ∧
    ∃ zero : List Nat, PMath.readsAs 10 zero 0 := by
      pm_step ledger : List Nat where ledger.head? ≠ some 0 ∧ PMath.readIn 10 ledger = 402 ∧ ¬ PMath.readsAs 10 ledger 402 using [3,9,12]
      pm_step digits : List Nat where PMath.readsAs 10 digits (PMath.readIn 10 ledger) using [4,0,2]
      pm_finish zero : List Nat where PMath.readsAs 10 zero 0 using [0]
  hints := #[hint "把每栏的份数乘上它的单位。一张表可以总数正确，却有一栏超过九份。",
    correction "一张标准数牌要同时通过三项检查：总值正确，每栏一位，开头不添多余的零。"]
  readings := #[regroupNote]
} #[
  pick "哪张记录值 402、首栏非零，却有一栏超过九份？" "[3,10,12]"
    #[option "[4,0,2]" "4 百　0 十　2 一", option "[3,10,12]" "3 百　10 十　12 一",
      option "[3,9,12]" "3 百　9 十　12 一"],
  pick "选出同一个数的标准数牌" "[0,4,0,2]"
    #[option "[0,4,0,2]" "0402", option "[4,0,2]" "402", option "[4,2]" "42"],
  pick "用同样的约定记录零" "[]"
    #[option "[]" "一位也不写", option "[0]" "0", option "[0,0]" "00"]
]

def swapDigits : Level := withMoves {
  id := "pm-01-32", title := "第 1C 关 · 对调两位，差里为什么有九"
  upstreamTitle := some "1.2、1.6｜性质"
  intro := "52 和 25 用了相同的两个数字。先在两边划去相同的十和一，再解释差为什么恰好是几个 9。最后让较小的数字叫 b，两数字相差 d，把理由推广。"
  conclusion := "每剩下一对，一个十和一个一就相差九。两位相差 d，对调前后的大数与小数便相差 9×d。"
  prelude := classroom
  challenge := challenge% :
    ∃ pairs : Nat, (pairs + 2 = 5) ∧
    ∃ gap : Nat, (52 = 25 + gap ∧ gap = pairs*9) ∧
    ∀ b d : Nat, 10*(b+d)+b = 10*b+(b+d)+9*d := by
      pm_step pairs : Nat where pairs + 2 = 5 using 3
      pm_step gap : Nat where 52 = 25 + gap ∧ gap = pairs*9 using pairs*9
      intro b d
      rw [Nat.mul_add]
      omega
  hints := #[hint "划掉两边共同的两捆和两根。把一边剩下的每捆同另一边的一根配成一对。",
    correction "对调时，一个十变成一个一，这一次相差九。数一数这样的配对有几次。"]
  readings := #[{lang := "zh", title := "看另一对数", body :=
    "比较 41 和 14。划掉共同的一捆十和一根一，留下三捆对三根。每对差九，总共差二十七。"}]
} #[
  pick "划掉共同部分后，能配成几对「一个十和一个一」？" "5"
    #[option "2", option "5", option "3"],
  pick "哪种算法正好算出这个差？" "pairs*10"
    #[option "pairs*10" "每对都算一整个十", option "pairs*9" "每对只算十和一的差",
      option "pairs" "只数配对的个数"],
  fact "把较小的数字叫 b，两位的差叫 d",
  fact "把较大数字的十份拆成 b 个十和 d 个十",
  fact "抵去相同部分，每对留下九个一"
] (wrongMoves := #[{id := "other", label := "把每对的差算作十", code := "have bad : 52 = 25 + 3*10 := by decide"}])

def anyBase : Level := withMoves {
  id := "pm-11-12", title := "第 94A 关 · 换一个底数，还能找回最后一位吗"
  upstreamTitle := some "11.1–11.4｜定理"
  intro := "每满 b 个就换一组，b 至少是 2。把 q 个整组和末位 u 合成一个数，末位比 b 小。从合好的数恢复 u 和 q，再说明对任意正数 n 重复拆位都会停。"
  conclusion := "对 b 取余找回末位，对 b 取商找回其余位。每次对正数取商都会变小，降到零就结束。十进制的逐位推理也适用于这样的底数。"
  prelude := classroom
  context := #["b q u n : Nat", "base : 2 ≤ b", "digit : u < b", "pos : 0 < n"]
  challenge := challenge% (b q u n : Nat) (base : 2 ≤ b) (digit : u < b) (pos : 0 < n) :
    (b*q+u)%b = u ∧ (b*q+u)/b = q ∧ n/b < n := by
      have hb : 0 < b := by omega
      have last : (b*q+u)%b = u := by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt digit]
      have left : (b*q+u)/b = q := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt digit, Nat.add_zero]
      exact ⟨last, left, Nat.div_lt_self pos (by omega)⟩
  hints := #[hint "整组正好是底数的倍数。末位不够另成一组。",
    correction "末位小于底数，因此它要全部留下作余数，不能再给商贡献一组。"]
  readings := #[{lang := "zh", title := "七进制的例子", body :=
    "七进制 34 表示三组七和四个一。25 ÷ 7 商 3 余 4，两个数字都能恢复。再除一次，商降为零。"}]
} #[
  fact "底数至少为二，所以可以拿它作除数",
  fact "整组除尽，取余时只留下末位",
  fact "末位不够一组，取商时只数整组",
  fact "正数除以至少二，整商变小，拆位终会停"
] (wrongMoves := #[{id := "other", label := "换底后仍统一除以十", code := "have bad : (5*3+2)%10 = 2 := by decide"}])

def baseTransfer : Level := withMoves {
  id := "pm-11-13", title := "第 94B 关 · 把跨零退位搬到五进制"
  upstreamTitle := some "5.3、11.4｜应用"
  intro := "在五进制里算 302₅ − 134₅。三栏的单位从左到右是二十五、五、一。请先给个位腾出足够的散份，再写标准答案，最后用加法验回去。临时记录的份数用十进数读。"
  conclusion := "一份二十五换成五份五，再把一份五换成五个一。临时记录是 2、4、7，逐栏相减得到 113₅。用 113₅ ＋ 134₅ 可以还原 302₅。"
  prelude := classroom
  challenge := challenge% :
    ∃ counts : Nat × Nat, (counts.1+1 = 5 ∧ counts.2 = 2+5 ∧
      2*25 + 5*counts.1 + counts.2 = PMath.readIn 5 [3,0,2]) ∧
    ∃ result : List Nat, (PMath.readsAs 5 result (25*(2-1)+5*(counts.1-3)+(counts.2-4))) ∧
    ∃ checkDigits : List Nat, PMath.readsAs 5 checkDigits
      (PMath.readIn 5 result + PMath.readIn 5 [1,3,4]) := by
      pm_step counts : Nat × Nat where counts.1+1 = 5 ∧ counts.2 = 2+5 ∧ 2*25 + 5*counts.1 + counts.2 = PMath.readIn 5 [3,0,2] using (4,7)
      pm_step result : List Nat where PMath.readsAs 5 result (25*(2-1)+5*(counts.1-3)+(counts.2-4)) using [1,1,3]
      pm_finish checkDigits : List Nat where PMath.readsAs 5 checkDigits (PMath.readIn 5 result + PMath.readIn 5 [1,3,4]) using [3,0,2]
  hints := #[hint "先想一份二十五能换几份五，再想个位收到的一份五从哪一栏拿走。",
    correction "按 25、5、1 核对各栏的总值。一次交换恰好换五份。写回标准数牌时每位最大是 4。"]
  readings := #[{lang := "zh", title := "先试一次七进制退位", body :=
    "在七进制中，20₇ − 1₇ 可以先换成一组七和七个一。拿走一个一，剩下一组七和六个一，写成 16₇。"}]
} #[
  pick "左栏剩两份二十五。中栏和右栏各有多少份？" "(5,7)"
    #[option "(5,7)" "5 份五、7 个一", option "(4,7)" "4 份五、7 个一",
      option "(9,12)" "9 份五、12 个一"],
  pick "从三栏拿走 1 份二十五、3 份五和 4 个一。怎样写剩下的数？" "[1,2,3]"
    #[option "[1,2,3]" "123₅", option "[1,1,8]" "118₅", option "[1,1,3]" "113₅"],
  pick "将刚求的数与 134₅ 相加，选出验算的数牌" "[2,5,2]"
    #[option "[3,0,2]" "302₅", option "[2,5,2]" "252₅", option "[2,4,2]" "242₅"]
]

end PrimaryMath.PlaceValue
