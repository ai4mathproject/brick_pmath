import Game.Support

/-! 第3章　什么是算法 · 原书第3章。用同一组规则处理不同输入，并检查每步有没有指明位置。 -/

namespace PrimaryMath.C03
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-03-1"
    title := "第 32 关 · 给同位数贴标签"
    upstreamTitle := some "3"
    intro := "计算 32＋45，先合并个位，得到几个一？"
    conclusion := "同一列的数共用一个单位。"
    prelude := classroom
    challenge := challenge% :
      ∃ ones : Nat, (ones=32%10+45%10) ∧
      ∃ tens : Nat, tens=32/10+45/10 ∧ 10*tens+ones=32+45 := by
        pm_step ones : Nat where ones=32%10+45%10 using 7
        pm_finish tens : Nat where tens=32/10+45/10 ∧ 10*tens+ones=32+45 using 7
    hints := #[hint "两张位值表要按列对齐。", correction "两张位值表要按列对齐。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "算法是能反复执行的一套明确步骤。试一试用同一个方法算两道输入不同的题：如果步骤写着“上下对齐”，还要说清按哪一位对齐。"}
    ]
  } #[
    pick "合并个位上的两个数" "5" #[option "77", option "7", option "5"],
    pick "合并十位并检查全数" "77" #[option "7", option "77", option "4"]
  ]
  (previous := some "refine ⟨7, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-03-2"
    title := "第 33 关 · 同一规则遇到进位"
    upstreamTitle := some "3"
    intro := "同一套步骤算 42＋8，个位栏应记录什么数字？"
    conclusion := "适用于上一题的算法也必须处理进位。"
    prelude := classroom
    challenge := challenge% :
      ∃ pile : Nat, (pile=42%10+8) ∧
      ∃ digit : Nat, (digit=pile%10) ∧
      ∃ tens : Nat, tens=42/10+pile/10 ∧ 10*tens+digit=42+8 := by
        pm_step pile : Nat where pile=42%10+8 using 10
        pm_step digit : Nat where digit=pile%10 using 0
        pm_finish tens : Nat where tens=42/10+pile/10 ∧ 10*tens+digit=42+8 using 42/10+pile/10
    hints := #[hint "十个一换成一个十。", correction "十个一换成一个十。"]
  } #[
    pick "先算个位一共有几个一" "6" #[option "10", option "6", option "50"],
    pick "装满后只把余数写在个位" "1" #[option "1", option "10", option "0"],
    pick "将新盒加进左栏" "42/10+pile%10" #[option "42/10" "保持十位不变", option "42/10+pile/10" "原十位加上个位整商", option "42/10+pile%10" "把个位余数送到十位"]
  ]
  (previous := some "refine ⟨0, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-03-3"
    title := "第 34 关 · 对齐错了会加多少"
    upstreamTitle := some "3"
    intro := "有人按左端对齐，把 5 写在 43 的十位下。他实际加了多少？"
    conclusion := "算法需要规定按单位对齐，而非按纸边对齐。"
    prelude := classroom
    challenge := challenge% :
      ∃ wrongValue : Nat, (wrongValue=PMath.readIn 10 [5,0]) ∧
      ∃ sum : Nat, sum=43+5 ∧ sum≠43+wrongValue := by
        pm_step wrongValue : Nat where wrongValue=PMath.readIn 10 [5,0] using 50
        pm_finish sum : Nat where sum=43+5 ∧ sum≠43+wrongValue using 48
    hints := #[hint "写在十位的 5 表示五个十。", correction "写在十位的 5 表示五个十。"]
  } #[
    pick "读出错放在十位的五" "5" #[option "5", option "500", option "50"],
    pick "纠正对齐后重算" "93" #[option "53", option "48", option "93"]
  ]
  (previous := some "refine ⟨50, ?_⟩\ndecide +kernel")

private def concept3 : Reading where
  lang := "zh"
  title := "概念与例题 · 算法与反例"
  body := "算法需要写清输入、能反复执行的步骤以及输出。声称方法适用于所有输入时，一组不合规则的合法输入就足以推翻它。\n\n**例**　“个位相加把和直接抄在个位”可以算 2＋3。遇到 7＋6，13 占了两位，步骤还得告诉人把十送到哪里。"

def level04 : Level := withMoves {
    id := "pm-03-4"
    title := "第 33A 关 · 算法的一步要留下什么"
    upstreamTitle := some "3｜定义"
    intro := "收银员先把 26 与 37 的个位合并。要让下一位继续工作，分别写下本位与进位。"
    conclusion := "每一步的输出既包括记录下的数字，也包括交给下一步的进位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ written : Nat, (written=(6+7)%10) ∧
      ∃ carry : Nat, 10*carry+written=6+7 := by
        pm_step written : Nat where written=(6+7)%10 using 3
        pm_finish carry : Nat where 10*carry+written=6+7 using 1
    hints := #[hint "将个位和除以十，分别取余数与商。", correction "将个位和除以十，分别取余数与商。"]
    readings := #[concept3]
  } #[
    pick "记录本位" "1" #[option "1", option "13", option "3"],
    pick "传递信息" "3" #[option "13", option "1", option "3"]
  ]

def level05 : Level := withMoves {
    id := "pm-03-5"
    title := "第 34A 关 · 只挑顺手的输入够吗"
    upstreamTitle := some "3｜反例"
    intro := "一套加法办法直接拼接各栏的和。先查 21＋32 的个位，再用 28＋37 找到它第一次需要改规则的地方。"
    conclusion := "检验算法要主动构造进位等边界输入。"
    prelude := classroom
    challenge := challenge%  :
      ∃ easy : Nat, (easy=1+2 ∧ easy<10) ∧
      ∃ hard : Nat, hard=8+7 ∧ 10≤hard := by
        pm_step easy : Nat where easy=1+2 ∧ easy<10 using 3
        pm_finish hard : Nat where hard=8+7 ∧ 10≤hard using 15
    hints := #[hint "比较两次个位和与 10。", correction "比较两次个位和与 10。"]
    readings := #[concept3]
  } #[
    pick "验证普通栏" "5" #[option "53", option "3", option "5"],
    pick "指出超出一栏的数" "5" #[option "15", option "5", option "1"]
  ]

def level06 : Level := withMoves {
    id := "pm-03-6"
    title := "第 34B 关 · 一个反例能否推翻算法"
    upstreamTitle := some "3｜性质"
    intro := "小禾声称任何两个个位数相加，进位必为零。用两个都小于十的自然数构造一张反例牌。"
    conclusion := "一个合格反例就能推翻“所有输入都行”。"
    prelude := classroom
    challenge := challenge%  :
      ¬∀ a b : Nat, a<10 → b<10 → (a+b)/10=0 := by
        intro always
        have test := always 9 9 (by decide) (by decide)
        exact (by decide : (9+9)/10≠0) test
    hints := #[hint "反例既要符合输入条件，也要让输出条件失效。", correction "反例既要符合输入条件，也要让输出条件失效。"]
    readings := #[concept3]
  } #[
    fact "假设这条规则适用于所有个位数",
    fact "把两个九交给规则",
    fact "检查十八的十位"
  ] (wrongMoves := #[{id := "other", label := "拿十和十作个位数反例", code := "have bad : 10<10 := by decide"}])

def world : World where
  id := "pm-03"
  title := "第3章　什么是算法"
  group := "自然数"
  description := "原书第3章。用同一组规则处理不同输入，并检查每步有没有指明位置。"
  prerequisites := #["pm-02"]
  levels := #[
    level01, level02, level04, level03, level05, level06
  ]

end PrimaryMath.C03
