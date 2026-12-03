import Game.Support

/-! 第4章　竖式加法 · §4.1–4.3。从拆位到连续进位，再估算验错。 -/

namespace PrimaryMath.C04
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-04-1"
    title := "第 35 关 · 同位的份量"
    upstreamTitle := some "4.1"
    intro := "拆开 34＋25，两个十位合起来值多少？"
    conclusion := "4＋5＝9，合得 59。"
    prelude := classroom
    challenge := challenge% :
      ∃ tens : Nat, (tens=34/10+25/10) ∧
      ∃ weight : Nat, weight=10*tens := by
        pm_step tens : Nat where tens=34/10+25/10 using 5
        pm_finish weight : Nat where weight=10*tens using 10*tens
    hints := #[hint "30 加 20。", correction "30 加 20。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "一支笔的单位是“一”，一捆的单位是“十”。竖式的同一列必须数同样大的单位。每一列暂时超过九都没关系，把十份换到左一栏即可。"},
      {lang := "zh", title := "在图上试一试", body := "```\n  十 个\n   3 4\n + 2 5\n ─────\n```"}
    ]
  } #[
    pick "先数一共有几捆" "50" #[option "9", option "5", option "50"],
    pick "换回十位合计的实际数值" "tens" #[option "10*tens" "捆数乘每捆十支", option "tens" "只报捆数", option "100*tens" "换成百位单位"]
  ]
  (previous := some "refine ⟨50, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-04-2"
    title := "第 36 关 · 为什么同位对齐"
    upstreamTitle := some "4.1–4.2"
    intro := "左数 a 个十 b 个一，右数 c 个十 d 个一。请按单位把两堆合在一起。"
    conclusion := "个位和个位相加时单位一致，十位同理。"
    prelude := classroom
    context := #["a b c d : Nat"]
    challenge := challenge% (a b c d : Nat) :
      (10*a+b)+(10*c+d)=10*(a+c)+(b+d) := by
        rw [Nat.mul_add]
        ac_rfl
    hints := #[hint "先把目标里的十位总量分配开，再重排加数。", correction "单位相同的数量才能先合并。"]
  } #[
    fact "把两组十展开",
    fact "只移动和重组加数"
  ] (wrongMoves := #[{id := "other", label := "把右数的十位加进左数的个位", code := "have mix : 10*a+b+(10*c+d)=10*(a+b)+(c+d) := by omega"}])

def level03 : Level := withMoves {
    id := "pm-04-3"
    title := "第 37 关 · 两栏都有进位"
    upstreamTitle := some "4.2"
    intro := "58＋67，个位和是 15。十位连进位合起来有几个十？"
    conclusion := "12 个十和 5 个一等于 125。"
    prelude := classroom
    challenge := challenge% :
      ∃ carry : Nat, (10*carry+5=8+7) ∧
      ∃ next : Nat, (next=5+6+carry) ∧
      ∃ hundreds : Nat, 10*hundreds+2=next ∧ 100*hundreds+25=58+67 := by
        pm_step carry : Nat where 10*carry+5=8+7 using 1
        pm_step next : Nat where next=5+6+carry using 5+6+carry
        pm_finish hundreds : Nat where 10*hundreds+2=next ∧ 100*hundreds+25=58+67 using 1
    hints := #[hint "把新的一盒也加入。", correction "个位送去的是一捆。十位合计十二捆时，还要再换一百，十位只留下两捆。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n  十 个\n   5 8\n + 6 7\n ─────\n```"}
    ]
  } #[
    pick "个位写五，送出几捆" "5" #[option "5", option "10", option "1"],
    pick "合并十位和收到的进位" "5+6" #[option "5+6+10" "十位多加十捆", option "5+6+carry" "十位两项连同进位", option "5+6" "把个位进位留下"],
    pick "十位再满十时向百位进位" "0" #[option "1", option "0", option "2"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-04-4"
    title := "第 38 关 · 进位要写到哪"
    upstreamTitle := some "4.2"
    intro := "两栏个位合起来有十加 r 颗。证明新产生的一捆恰好进入十位。"
    conclusion := "进位的小 1 代表一个十。"
    prelude := classroom
    context := #["t u v r : Nat", "h : u+v=10+r"]
    challenge := challenge% (t u v r : Nat) (h : u+v=10+r) :
      10*t+(u+v)=10*(t+1)+r := by
        rw [h]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    hints := #[hint "先换用个位和的凭证，再展开十位。", correction "一整盒是十个一，r 是装盒之后的散珠。"]
  } #[
    fact "代入个位换盒凭证",
    fact "打开十位新添的一盒并按同一方式分组"
  ] (wrongMoves := #[{id := "other", label := "将满十后剩下的零头也送入十位", code := "have high : u+v=10*r := by omega"}])
  (previous := some "rw [h]\nomega")

def level05 : Level := withMoves {
    id := "pm-04-5"
    title := "第 39 关 · 连续换两次盒"
    upstreamTitle := some "4.2–4.3"
    intro := "算 398＋206。连续换盒后写什么数？"
    conclusion := "个位、十位都发生了进位。"
    prelude := classroom
    challenge := challenge% :
      ∃ carry₁ : Nat, (10*carry₁+4=8+6) ∧
      ∃ carry₂ : Nat, (10*carry₂=9+0+carry₁) ∧
      ∃ total : Nat, total=100*(3+2+carry₂)+4 ∧ total=398+206 := by
        pm_step carry₁ : Nat where 10*carry₁+4=8+6 using 1
        pm_step carry₂ : Nat where 10*carry₂=9+0+carry₁ using 1
        pm_finish total : Nat where total=100*(3+2+carry₂)+4 ∧ total=398+206 using 100*(3+2+carry₂)+4
    hints := #[hint "8＋6 进一；9 个十再加一个十。", correction "8＋6 进一；9 个十再加一个十。"]
  } #[
    pick "把个位的进位交给十位" "0" #[option "1", option "0", option "4"],
    pick "把十位的进位交给百位" "0" #[option "0", option "10", option "1"],
    pick "合并百、十、个" "100*(3+2)+4" #[option "100*(3+2+carry₂)+14" "再加一次已送出的十", option "100*(3+2+carry₂)+4" "百位计入第二次进位并添个位", option "100*(3+2)+4" "只写原百位的和"]
  ]
  (previous := some "refine ⟨604, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-04-6"
    title := "第 40 关 · 连续进位也不丢量"
    upstreamTitle := some "4.3"
    intro := "末两位都是 9，再来一颗。证明无论百位原来有多少，都正好多一个百。"
    conclusion := "每一栏只在满十时向左送一份。"
    prelude := classroom
    context := #["h : Nat"]
    challenge := challenge% (h : Nat) :
      100*h+99+1=100*(h+1) := by
        rw [Nat.add_assoc]
        rw [Nat.mul_add, Nat.mul_one]
    hints := #[hint "把 99 和 1 先合在一起。", correction "此处已是百位，进的是一百个一。"]
  } #[
    fact "先合末两位和新增的一颗",
    fact "展开多出来的一个百"
  ] (wrongMoves := #[{id := "other", label := "把一次进位记成加一颗", code := "have addition : 100*(h+1)=100*h+1 := by omega"}])
  (previous := some "rw [Nat.add_assoc]\nomega")

def level07 : Level := withMoves {
    id := "pm-04-7"
    title := "第 41 关 · 把八十六放在哪两栏"
    upstreamTitle := some "4.2"
    intro := "在 405＋86 的竖式中，6 下方要写哪个结果数字？"
    conclusion := "5＋6＝11，个位写 1 并进 1。"
    prelude := classroom
    challenge := challenge% :
      ∃ ones : Nat, (ones=(405%10+86%10)%10) ∧
      ∃ tens : Nat, tens=0+8+(5+6)/10 ∧ 400+10*tens+ones=405+86 := by
        pm_step ones : Nat where ones=(405%10+86%10)%10 using 1
        pm_finish tens : Nat where tens=0+8+(5+6)/10 ∧ 400+10*tens+ones=405+86 using 9
    hints := #[hint "先比较 6 的单位与 405 哪一位相同。", correction "先比较 6 的单位与 405 哪一位相同。"]
  } #[
    pick "在六的正下方写个位" "6" #[option "9", option "1", option "6"],
    pick "把新的一捆送到十位" "8" #[option "9", option "8", option "0"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level08 : Level := withMoves {
    id := "pm-04-8"
    title := "第 42 关 · 查出漏掉的百"
    upstreamTitle := some "4.3"
    intro := "有人算出 786＋329＝1015。正确答案是什么？"
    conclusion := "十位的 8＋2＋1 又产生一个百。"
    prelude := classroom
    challenge := challenge% :
      ∃ tenPile : Nat, (tenPile=8+2+(6+9)/10) ∧
      ∃ total : Nat, total=100*(7+3+tenPile/10)+10*(tenPile%10)+(6+9)%10 ∧ total=786+329 := by
        pm_step tenPile : Nat where tenPile=8+2+(6+9)/10 using 11
        pm_finish total : Nat where total=100*(7+3+tenPile/10)+10*(tenPile%10)+(6+9)%10 ∧ total=786+329 using 100*(7+3+tenPile/10)+10*(tenPile%10)+5
    hints := #[hint "先估 800＋300，再逐列查进位。", correction "先估 800＋300，再逐列查进位。"]
  } #[
    pick "把个位进位算进十位" "10" #[option "11", option "10", option "1"],
    pick "把两次进位还原成结果" "100*(7+3)+10*(tenPile%10)+5" #[option "100*(7+3)+10*(tenPile%10)+5" "只保留十位零头", option "100*(7+3+tenPile/10)+10*tenPile+5" "把进位算两次", option "100*(7+3+tenPile/10)+10*(tenPile%10)+5" "十位满十送百位，留下余数"]
  ]
  (previous := some "refine ⟨1115, ?_⟩\ndecide +kernel")

private def concept4 : Reading where
  lang := "zh"
  title := "概念与例题 · 加法的进位"
  body := "同一列数同一种单位。一列积满十份，可以从该列拿走十，再向左列送一份。\n\n**例**　48＋35 的个位有 13 个一，写 3 送 1。十位有 4＋3＋1＝8 个十，结果 83。"

def level09 : Level := withMoves {
    id := "pm-04-9"
    title := "第 37A 关 · 三项连加时能进二吗"
    upstreamTitle := some "4.2｜例题"
    intro := "三袋各有 18、27、39 粒。先把三个个位合在一起，再算新增加的十。"
    conclusion := "加三个数时，一栏可能产生不止一捆。"
    prelude := classroom
    challenge := challenge%  :
      ∃ pile : Nat, (pile=8+7+9) ∧
      ∃ carry : Nat, 10*carry+4=pile := by
        pm_step pile : Nat where pile=8+7+9 using 24
        pm_finish carry : Nat where 10*carry+4=pile using 2
    hints := #[hint "不要默认进位只能是 1。", correction "不要默认进位只能是 1。"]
    readings := #[concept4]
  } #[
    pick "先数个位的堆" "14" #[option "24", option "14", option "64"],
    pick "给十位送捆" "1" #[option "1", option "4", option "2"]
  ]

def level10 : Level := withMoves {
    id := "pm-04-10"
    title := "第 41A 关 · 用减法倒查遗漏的加数"
    upstreamTitle := some "4.3｜应用"
    intro := "总数 702，一项是 468。先找另一项的个位，再求整项并用加法验算。"
    conclusion := "总数反过来限制每一列的选择。"
    prelude := classroom
    challenge := challenge%  :
      ∃ ones : Nat, (ones<10 ∧ (8+ones)%10=2) ∧
      ∃ missing : Nat, 468+missing=702 ∧ missing%10=ones := by
        pm_step ones : Nat where ones<10 ∧ (8+ones)%10=2 using 4
        pm_finish missing : Nat where 468+missing=702 ∧ missing%10=ones using 234
    hints := #[hint "8 加几能使个位留下 2？", correction "8 加几能使个位留下 2？"]
    readings := #[concept4]
  } #[
    pick "推断个位" "6" #[option "6", option "2", option "4"],
    pick "还原丢失的加数" "244" #[option "334", option "234", option "244"]
  ]

def level11 : Level := withMoves {
    id := "pm-04-11"
    title := "第 39A 关 · 逐列相加的进位链"
    upstreamTitle := some "4.2｜定义"
    intro := "9、99、999 中哪个数加一正好进出三个旧数位？写出加前、加后两张数牌并核验位数。"
    conclusion := "相邻高位抵达非九或新数位才会停止进位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ n : Nat, (n+1=10^3) ∧
      ∃ digits : List Nat, PMath.readsAs 10 digits (n+1) ∧ digits.length=4 := by
        pm_step n : Nat where n+1=10^3 using 999
        pm_finish digits : List Nat where PMath.readsAs 10 digits (n+1) ∧ digits.length=4 using [1,0,0,0]
    hints := #[hint "每个末尾连续的 9 都会向左传一次。", correction "每个末尾连续的 9 都会向左传一次。"]
    readings := #[concept4]
  } #[
    pick "确定原来的三位数" "99" #[option "1000", option "999", option "99"],
    pick "拼出新数位表" "[1,0,0]" #[option "[1,0,0,0]" "1000", option "[1,0,0]" "100", option "[0,0,0,1]" "0001"]
  ]

def level12 : Level := withMoves {
    id := "pm-04-12"
    title := "第 38A 关 · 任意个位和最多进一"
    upstreamTitle := some "4.2–4.3｜定理"
    intro := "只加两个十进制数位。用两位都小于十的条件，证明送出的整捆最多一个。"
    conclusion := "换成三个加数，结论就可能失效。"
    prelude := classroom
    context := #["u v : Nat", "hu : u<10", "hv : v<10"]
    challenge := challenge% (u v : Nat) (hu : u<10) (hv : v<10) :
      (u+v)/10≤1 := by
        have top : u+v<20 := by omega
        omega
    hints := #[hint "和最多十八个一。题意只有两个加数。", correction "和最多十八个一。题意只有两个加数。"]
    readings := #[concept4]
  } #[
    fact "先界定两个数位之和",
    fact "按十取商后读出上界"
  ] (wrongMoves := #[{id := "other", label := "任何数量的个位相加都最多进一", code := "have bad : (9+9+9)/10≤1 := by decide"}])

def world : World where
  id := "pm-04"
  title := "第4章　竖式加法"
  group := "自然数"
  description := "§4.1–4.3。从拆位到连续进位，再估算验错。"
  prerequisites := #["pm-03"]
  levels := #[
    level01, level02, level03, level09, level04, level12, level05,
    level11, level06, level07, level10, level08
  ]

end PrimaryMath.C04
