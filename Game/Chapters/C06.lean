import Game.Support

/-! 第6章　乘法竖式 · §6.1–6.2。点阵分割对应每一行部分积，再合计。 -/

namespace PrimaryMath.C06
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-06-1"
    title := "第 52 关 · 把二十三捆拆开数"
    upstreamTitle := some "6.1"
    intro := "23 捆，每捆 4 枝。一共几枝？"
    conclusion := "80＋12＝92。"
    prelude := classroom
    challenge := challenge% :
      ∃ big : Nat, (big=20*4) ∧
      ∃ total : Nat, total=big+3*4 ∧ total=23*4 := by
        pm_step big : Nat where big=20*4 using 80
        pm_finish total : Nat where total=big+3*4 ∧ total=23*4 using big+3*4
    hints := #[hint "拆成 20 捆与 3 捆。", correction "拆成 20 捆与 3 捆。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "把乘法看成一张长方形点阵。要数 13 行，可先数十行，再数三行。沿分界线切开，所有点都各数一次，合起来就是原点阵。"}
    ]
  } #[
    pick "数二十捆的枝数" "20" #[option "20", option "8", option "80"],
    pick "加上最后三捆" "big+3" #[option "big+23*4" "把整批再数一遍", option "big+3*4" "补上剩余三捆的枝数", option "big+3" "把三捆当作三枝"]
  ]
  (previous := some "refine ⟨92, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-06-2"
    title := "第 53 关 · 乘十位的一行在哪里"
    upstreamTitle := some "6.2"
    intro := "23×14 的竖式中，乘十位 1 的那行实际代表多少？"
    conclusion := "移一位记录十倍，另一行是 92。"
    prelude := classroom
    challenge := challenge% :
      ∃ weight : Nat, (weight=10*(14/10)) ∧
      ∃ subTotal : Nat, subTotal=23*weight ∧ subTotal+23*4=23*14 := by
        pm_step weight : Nat where weight=10*(14/10) using 10
        pm_finish subTotal : Nat where subTotal=23*weight ∧ subTotal+23*4=23*14 using 23*weight
    hints := #[hint "14 拆成十和四。", correction "14 的左位虽然写作 1，表示的是 10 排。把这一行和个位的四排拼回十四排检查。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n      23\n   ×  14\n   ─────\n      92   ← 4 排\n   +   □   ← 10 排\n```"}
    ]
  } #[
    pick "读乘数十位的单位" "1" #[option "100", option "10", option "1"],
    pick "记录十排的部分积" "23*(weight/10)" #[option "23*weight" "二十三乘十位实际代表的排数", option "23*(weight/10)" "只乘十位的数字", option "23+weight" "把每排数和排数相加"]
  ]
  (previous := some "refine ⟨230, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-06-3"
    title := "第 54 关 · 第二行为什么错开一格"
    upstreamTitle := some "6.1–6.2"
    intro := "一排有 a 件，有十位 t 和个位 u 那么多排。请把总件数拆成两个部分积。"
    conclusion := "乘十位的 t 所得部分积要按十作单位记录。"
    prelude := classroom
    context := #["a t u : Nat"]
    challenge := challenge% (a t u : Nat) :
      a*(t*10+u)=(a*t)*10+a*u := by
        rw [Nat.mul_add]
        rw [Nat.mul_assoc]
    hints := #[hint "先用分配律，再把十放到第一项外面。", correction "一个十位单位等于十个一，部分积也要乘十。"]
  } #[
    fact "把点阵切成十位与个位两块",
    fact "把十倍放在整块外面"
  ] (wrongMoves := #[{id := "other", label := "直接把十位因数当个位", code := "have miss : a*(t*10+u)=a*t+a*u := by omega"}])

def level04 : Level := withMoves {
    id := "pm-06-4"
    title := "第 55 关 · 两行为什么相加"
    upstreamTitle := some "6.2"
    intro := "已算出十位部分积为 p、个位部分积为 q。用这两条凭证拼合整张点阵。"
    conclusion := "两行分别数互不重叠的部分，求和还原整张点阵。"
    prelude := classroom
    context := #["a t u p q : Nat", "hp : a*(10*t)=p", "hq : a*u=q"]
    challenge := challenge% (a t u p q : Nat) (hp : a*(10*t)=p) (hq : a*u=q) :
      a*(10*t+u)=p+q := by
        rw [Nat.mul_add]
        rw [hp]
        rw [hq]
    hints := #[hint "两块没有重叠，也没有漏掉任何一列。", correction "两块点阵拼在一起，面积相加。"]
  } #[
    fact "沿列分割",
    fact "换入第一行的值",
    fact "换入第二行的值"
  ] (wrongMoves := #[{id := "other", label := "把两个部分积相乘", code := "have all : a*(10*t+u)=p*q := by omega"}])

def level05 : Level := withMoves {
    id := "pm-06-5"
    title := "第 56 关 · 修好错位的部分积"
    upstreamTitle := some "6.1"
    intro := "有人把 32×14 的两行写成 128 和 32。第二行漏乘了几？"
    conclusion := "128＋320＝448，估算也应超过 320。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (scale*1=10*(14/10)) ∧
      ∃ result : Nat, result=128+32*scale ∧ result=32*14 := by
        pm_step scale : Nat where scale*1=10*(14/10) using 10
        pm_finish result : Nat where result=128+32*scale ∧ result=32*14 using 448
    hints := #[hint "1 在十位，表示十排。", correction "1 在十位，表示十排。"]
  } #[
    pick "找漏掉的位值倍数" "1" #[option "100", option "10", option "1"],
    pick "用改正的一行重算" "160" #[option "448", option "160", option "4480"]
  ]
  (previous := some "refine ⟨10, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-06-6"
    title := "第 57 关 · 多算一排再退还"
    upstreamTitle := some "6.2"
    intro := "不用竖式算 19×21：20×21 再减几？"
    conclusion := "420－21＝399。"
    prelude := classroom
    challenge := challenge% :
      ∃ rectangle : Nat, (rectangle=20*21) ∧
      ∃ extra : Nat, extra+19*21=rectangle := by
        pm_step rectangle : Nat where rectangle=20*21 using 420
        pm_finish extra : Nat where extra+19*21=rectangle using rectangle-19*21
    hints := #[hint "19 排比 20 排少一整排。", correction "19 排比 20 排少一整排。"]
  } #[
    pick "先数二十排" "400" #[option "420", option "400", option "441"],
    pick "撤掉多算的一排" "rectangle-19" #[option "rectangle-19" "只扣掉十九个点", option "20" "取排数当一排的面积", option "rectangle-19*21" "从二十排中去掉十九排"]
  ]
  (previous := some "refine ⟨21, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-06-7"
    title := "第 58 关 · 两行合成一箱书"
    upstreamTitle := some "6.1–6.2"
    intro := "商店 32 箱各 24 本，合计几本？"
    conclusion := "640＋128＝768。"
    prelude := classroom
    challenge := challenge% :
      ∃ tens : Nat, (tens=32*(24/10*10)) ∧
      ∃ ones : Nat, (ones=32*(24%10)) ∧
      ∃ total : Nat, total=tens+ones ∧ total=32*24 := by
        pm_step tens : Nat where tens=32*(24/10*10) using 640
        pm_step ones : Nat where ones=32*(24%10) using 128
        pm_finish total : Nat where total=tens+ones ∧ total=32*24 using 768
    hints := #[hint "用 32×20 和 32×4 两行验算。", correction "用 32×20 和 32×4 两行验算。"]
  } #[
    pick "先数整十排" "64" #[option "64", option "320", option "640"],
    pick "再数剩余的排" "8" #[option "96", option "128", option "8"],
    pick "按两块点阵合计" "192" #[option "768", option "192", option "748"]
  ]
  (previous := some "refine ⟨768, ?_⟩\ndecide +kernel")

private def concept6 : Reading where
  lang := "zh"
  title := "概念与例题 · 部分积"
  body := "把一个因数按数位分开，每一块产生一个部分积。所有块恰好覆盖原点阵。\n\n**例**　31×12 可拆作 31×10＋31×2。两个部分积是 310、62，合得 372。"

def level08 : Level := withMoves {
    id := "pm-06-8"
    title := "第 53A 关 · 三位乘数的空十位"
    upstreamTitle := some "6.1–6.2｜例题"
    intro := "算 24×103，找出百位和个位两个部分积。"
    conclusion := "百位的部分积要按一百倍记录。"
    prelude := classroom
    challenge := challenge%  :
      ∃ hundred : Nat, (hundred=24*100) ∧
      ∃ loose : Nat, loose=24*3 ∧ hundred+loose=24*103 := by
        pm_step hundred : Nat where hundred=24*100 using 2400
        pm_finish loose : Nat where loose=24*3 ∧ hundred+loose=24*103 using 72
    hints := #[hint "103 的十位没有整排可数。", correction "103 的十位没有整排可数。"]
    readings := #[concept6]
  } #[
    pick "数一百排" "240" #[option "24", option "2400", option "240"],
    pick "接上三排" "720" #[option "72", option "720", option "27"]
  ]

def level09 : Level := withMoves {
    id := "pm-06-9"
    title := "第 57A 关 · 接近一百的两条边"
    upstreamTitle := some "6.2；速算｜应用"
    intro := "用 100×99 作底图算 101×99。再用 10000 减一个小缺口验算。"
    conclusion := "相邻于整百的两个因数可形成平方差。"
    prelude := classroom
    challenge := challenge%  :
      ∃ product : Nat, (product=100*99+99 ∧ product=101*99) ∧
      ∃ hole : Nat, product+hole=100^2 := by
        pm_step product : Nat where product=100*99+99 ∧ product=101*99 using 9999
        pm_finish hole : Nat where product+hole=100^2 using 1
    hints := #[hint "先多添一排，再观察两个结果与一万的差。", correction "先多添一排，再观察两个结果与一万的差。"]
    readings := #[concept6]
  } #[
    pick "补上一排" "9901" #[option "9999", option "9901", option "10001"],
    pick "找与整平方的差" "99" #[option "99", option "101", option "1"]
  ]

def level10 : Level := withMoves {
    id := "pm-06-10"
    title := "第 56A 关 · 两个两位数为什么有四块面积"
    upstreamTitle := some "6.2｜定理"
    intro := "把两条边分别拆成 a＋b 和 c＋d。证明整张点阵恰好是四块部分积的和。"
    conclusion := "四个部分积逐项覆盖整个矩形。"
    prelude := classroom
    context := #["a b c d : Nat"]
    challenge := challenge% (a b c d : Nat) :
      (a+b)*(c+d)=(a*c+a*d)+(b*c+b*d) := by
        rw [Nat.add_mul]
        rw [Nat.mul_add, Nat.mul_add]
    hints := #[hint "先横切，再对上下两块作同样的竖切。", correction "先横切，再对上下两块作同样的竖切。"]
    readings := #[concept6]
  } #[
    fact "沿第一条分界线切开",
    fact "两块都沿另一条边切开"
  ] (wrongMoves := #[{id := "other", label := "只留对角上的两块", code := "have bad : (2+3)*(4+1)=2*4+3*1 := by decide"}])

def world : World where
  id := "pm-06"
  title := "第6章　乘法竖式"
  group := "自然数"
  description := "§6.1–6.2。点阵分割对应每一行部分积，再合计。"
  prerequisites := #["pm-05"]
  levels := #[
    level01, level02, level08, level03, level04, level05, level10,
    level06, level09, level07
  ]

end PrimaryMath.C06
