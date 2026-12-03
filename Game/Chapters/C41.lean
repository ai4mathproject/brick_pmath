import Game.Support

/-! 第41章　无限小数与循环 · §41.1–41.3。观察长除法余数，区分截断与无限展开。 -/

namespace PrimaryMath.C41
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-41-1"
    title := "第 249 关 · 重复余数会怎样"
    upstreamTitle := some "41.1"
    intro := "1÷3，添一个 0 得 10，取商 3 后还余几？"
    conclusion := "同一余数会引起相同的下一步。"
    prelude := classroom
    challenge := challenge% :
      ∃ digit : Nat, (10/3=digit) ∧
      ∃ rest : Nat, 10=3*digit+rest ∧ rest<3 ∧ rest=1%3 := by
        pm_step digit : Nat where 10/3=digit using 3
        pm_finish rest : Nat where 10=3*digit+rest ∧ rest<3 ∧ rest=1%3 using 1
    hints := #[hint "10－3×3。", correction "10－3×3。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "做长除法时，如果余数不为零，就换成更小单位接着分。相同余数遇到同样的下一步，商的数字也相同，后面的整段于是会重复。"}
    ]
  } #[
    pick "在十分位试商" "1" #[option "3", option "1", option "0"],
    pick "把余数与上一轮比较" "0" #[option "0", option "3", option "1"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-41-2"
    title := "第 250 关 · 截断时保留哪些位"
    upstreamTitle := some "41.2"
    intro := "0.123456… 截到千分位是多少？"
    conclusion := "截断值与无限展开的数是两个概念。"
    prelude := classroom
    challenge := challenge% :
      ∃ firstDigits : List Nat, (firstDigits=([1,2,3,4,5,6]:List Nat).take 3) ∧
      ∃ result : Rat, result=(PMath.readIn 10 firstDigits:Rat)/10^firstDigits.length := by
        pm_step firstDigits : List Nat where firstDigits=([1,2,3,4,5,6]:List Nat).take 3 using [1,2,3]
        pm_finish result : Rat where result=(PMath.readIn 10 firstDigits:Rat)/10^firstDigits.length using 0.123
    hints := #[hint "只保留前三位小数。", correction "只保留前三位小数。"]
  } #[
    pick "只取小数点后前三位" "[1,2,4]" #[option "[1,2,4]" "124", option "[1,2,3,4]" "1234", option "[1,2,3]" "123"],
    pick "把留下的数位放回原刻度" "0.124" #[option "1.23", option "0.123", option "0.124"]
  ]
  (previous := some "refine ⟨0.123, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-41-3"
    title := "第 251 关 · 从余数确定最短循环节"
    upstreamTitle := some "41.3"
    intro := "1/7＝0.142857142857…，最短循环节有几位？某轮的余数一旦和从前相同，后面继续 k 位还会偏离吗？把“以后的所有位”写成任意 k。"
    conclusion := "余数回到原状态后，以后的商逐位重复。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, (first=PMath.remainderAt 7 1 1) ∧
      ∃ period : Nat, (PMath.firstReturn 7 1 period ∧ PMath.remainderAt 7 1 1=first) ∧
      (∀ r s : Nat, r=s → ∀ k : Nat, PMath.remainderAt 7 r k=PMath.remainderAt 7 s k) := by
        pm_step first : Nat where first=PMath.remainderAt 7 1 1 using 3
        pm_step period : Nat where PMath.firstReturn 7 1 period ∧ PMath.remainderAt 7 1 1=first using 6
        intro r s same k
        rw [same]
    hints := #[hint "找最早从头重复的完整数字串。", correction "十二步也会回到余一，但更早已经重复。最短循环节要求此前的每个正步数都没有返回。"]
  } #[
    pick "从余一开始，算第一位后的余数" "1" #[option "6", option "3", option "1"],
    pick "找到第一次回到余一的步数" "3" #[option "6", option "3", option "12"],
    fact "在任意两次相同余数后再向前走 k 位",
    fact "两次使用同一个确定的余数更新规则"
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-41-4"
    title := "第 252 关 · 跳过不循环的开头"
    upstreamTitle := some "41.3"
    intro := "0.1666… 的第一位小数之后，循环节是哪一个数字？"
    conclusion := "无限循环可以有一段不循环的开头。"
    prelude := classroom
    challenge := challenge% :
      ∃ start : Nat, (10=6*1+start ∧ start<6) ∧
      ∃ digit : Nat, 10*start=6*digit+start ∧ digit<10 := by
        pm_step start : Nat where 10=6*1+start ∧ start<6 using 4
        pm_finish digit : Nat where 10*start=6*digit+start ∧ digit<10 using (10*start)/6
    hints := #[hint "先找不参加重复的开头。", correction "先找不参加重复的开头。"]
  } #[
    pick "写下一后先记住余数" "1" #[option "4", option "1", option "0"],
    pick "找能让这同一余数再次出现的商位" "start/6" #[option "start/6" "直接分旧余数", option "(10*start)%6" "把新余数当作商位", option "(10*start)/6" "余数换十份再试商"]
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-41-5"
    title := "第 253 关 · 写下下一位并保留余数"
    upstreamTitle := some "41.1–41.3"
    intro := "整数位分完，余 r 个单位，且 r 小于除数 d。用十分之一作新单位时有 10r 份。请自己构造新商位和新余数，证明商位在 0 至 9，余数仍小于除数。"
    conclusion := "相邻两步的商和余数都由当前余数确定。这是长除法产生循环的理由。"
    prelude := classroom
    context := #["d r : Nat", "positive : 0<d", "bounded : r<d"]
    challenge := challenge% (d r : Nat) (positive : 0<d) (bounded : r<d) :
      ∃ digit rem : Nat, digit<10 ∧ rem<d ∧ 10*r=d*digit+rem := by
        refine ⟨(10*r)/d, ?_⟩
        refine ⟨(10*r)%d, ?_, Nat.mod_lt _ positive, ?_⟩
        apply (Nat.div_lt_iff_lt_mul positive).2; omega
        rw [Nat.add_comm (d*_)] ; exact (Nat.mod_add_div _ _).symm
    hints := #[hint "取整商给新数字，取余给下一轮的状态。最后用“除数×商＋余数”把新数块还原出来。", correction "取整商给新数字，取余给下一轮的状态。最后用“除数×商＋余数”把新数块还原出来。"]
  } #[
    fact "把新数块的整商写作下一位",
    fact "把未分掉的部分留给下一轮",
    fact "说明这个整商只占一位",
    fact "用满组与零头恢复原数块"
  ] (wrongMoves := #[{id := "other", label := "把余数写成商位，把商写成余数", code := "exact ⟨(10*r)%d, (10*r)/d, by omega, by omega, by omega⟩"}])
  (previous := some "exact h.symm")

private def concept41 : Reading where
  lang := "zh"
  title := "概念与例题 · 追踪余数得到循环节"
  body := "长除法下一步只取决于当前余数和除数。余数首次返回旧状态后，从那里开始的商位会反复出现。\n\n**例**　算 2/3 时，20 除以 3 得 6 余 2，回到了起初的余数。此后每位仍是 6。"

def level06 : Level := withMoves {
    id := "pm-41-6"
    title := "第 249A 关 · 余数是下一轮需要的信息"
    upstreamTitle := some "41.1｜定义"
    intro := "计算 1/8，第一位写 1 后余几？把余数换成百分位再求第二位。"
    conclusion := "一旦余数确定，下一位和下一余数也随之确定。"
    prelude := classroom
    challenge := challenge%  :
      ∃ r : Nat, (10=8+r ∧ r<8) ∧
      ∃ digit : Nat, digit=(10*r)/8 := by
        pm_step r : Nat where 10=8+r ∧ r<8 using 2
        pm_finish digit : Nat where digit=(10*r)/8 using 2
    hints := #[hint "下一步总从当前余数乘十开始。", correction "下一步总从当前余数乘十开始。"]
    readings := #[concept41]
  } #[
    pick "算第一轮余数" "1" #[option "2", option "1", option "0"],
    pick "取第二位" "5" #[option "5", option "0", option "2"]
  ]

def level07 : Level := withMoves {
    id := "pm-41-7"
    title := "第 251A 关 · 只重复后半段"
    upstreamTitle := some "41.3｜例题"
    intro := "5/6 开始时写 0.8，先找余数，再找下一位使这一余数再次出现。"
    conclusion := "循环节可以从第二位或更后面才开始。"
    prelude := classroom
    challenge := challenge%  :
      ∃ r : Nat, (50=8*6+r ∧ r<6) ∧
      ∃ d : Nat, 10*r=6*d+r := by
        pm_step r : Nat where 50=8*6+r ∧ r<6 using 2
        pm_finish d : Nat where 10*r=6*d+r using 3
    hints := #[hint "第一位可以与后续循环无关。", correction "第一位可以与后续循环无关。"]
    readings := #[concept41]
  } #[
    pick "登记首位后的状态" "5" #[option "5", option "0", option "2"],
    pick "找可反复使用的商位" "8" #[option "6", option "3", option "8"]
  ]

def level08 : Level := withMoves {
    id := "pm-41-8"
    title := "第 252A 关 · 两个循环块不一样长"
    upstreamTitle := some "41.3｜反例"
    intro := "0.121212… 可写成循环 12 或循环 1212。求 4/33 首次返回原余数的步数，再检查四步是否也返回。"
    conclusion := "最短周期要求排除更早返回的状态。"
    prelude := classroom
    challenge := challenge%  :
      ∃ least : Nat, (PMath.firstReturn 33 4 least) ∧
      ∃ later : Nat, later=2*least ∧ PMath.remainderAt 33 4 later=4 := by
        pm_step least : Nat where PMath.firstReturn 33 4 least using 2
        pm_finish later : Nat where later=2*least ∧ PMath.remainderAt 33 4 later=4 using 4
    hints := #[hint "重复一轮与第一次完成一轮有区别。", correction "重复一轮与第一次完成一轮有区别。"]
    readings := #[concept41]
  } #[
    pick "找首次返回" "4" #[option "1", option "2", option "4"],
    pick "让循环块重复两次" "2" #[option "4", option "2", option "8"]
  ]

def level09 : Level := withMoves {
    id := "pm-41-9"
    title := "第 249B 关 · 初始余数为零就会一直写零"
    upstreamTitle := some "41.1–41.2｜定理"
    intro := "除数 d 大于零。如果当前余数是零，无论往后走多少位 k，证明余数仍为零。"
    conclusion := "终止的小数可以在尾部无限补零。"
    prelude := classroom
    context := #["d k : Nat"]
    challenge := challenge% (d k : Nat) :
      PMath.remainderAt d 0 k=0 := by
        unfold PMath.remainderAt
        simp
    hints := #[hint "把初始余数代入“乘十的幂再取余”的公式。", correction "把初始余数代入“乘十的幂再取余”的公式。"]
    readings := #[concept41]
  } #[
    fact "展开追踪余数的定义",
    fact "零乘十的幂并取余仍是零"
  ] (wrongMoves := #[{id := "other", label := "添一位会自动把余数变成一", code := "have bad : PMath.remainderAt 3 0 1=1 := by decide"}])

def level10 : Level := withMoves {
    id := "pm-41-10"
    title := "第 252B 关 · 分数长除时同一状态产生相同下一位"
    upstreamTitle := some "41.3、42.3｜定理"
    intro := "两次长除法同用除数 d，当前余数相同。证明下一位的整商和余数都必须相同。"
    conclusion := "重复同一余数意味着确定的后续步骤会重演。"
    prelude := classroom
    context := #["d r s : Nat", "same : r=s"]
    challenge := challenge% (d r s : Nat) (same : r=s) :
      10*r/d=10*s/d ∧ (10*r)%d=(10*s)%d := by
        constructor
        exact congrArg (fun n : Nat => 10*n/d) same
        exact congrArg (fun n : Nat => (10*n)%d) same
    hints := #[hint "两次都先将余数乘十，再由同一个除数分组。", correction "两次都先将余数乘十，再由同一个除数分组。"]
    readings := #[concept41]
  } #[
    fact "先对整商应用相同的运算",
    fact "把相同状态送进试商步骤",
    fact "把相同状态也送进取余步骤"
  ] (wrongMoves := #[{id := "other", label := "只要商位相同余数就一定相同", code := "have bad : (10*1)%11=(10*2)%11 := by decide"}])

def world : World where
  id := "pm-41"
  title := "第41章　无限小数与循环"
  group := "小数"
  description := "§41.1–41.3。观察长除法余数，区分截断与无限展开。"
  prerequisites := #["pm-40"]
  levels := #[
    level01, level06, level09, level02, level03, level07, level04,
    level08, level10, level05
  ]

end PrimaryMath.C41
