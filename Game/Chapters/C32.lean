import Game.Support

/-! 第32章　整除规律与同余 · §32.1–32.3；拓展同余。从余数到判别，再对余数做运算。 -/

namespace PrimaryMath.C32
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-32-1"
    title := "第 181 关 · 除去整组只留零头"
    upstreamTitle := some "32.1"
    intro := "47 除以 6 余几？"
    conclusion := "47＝6×7＋5。"
    prelude := classroom
    challenge := challenge% :
      ∃ quot : Nat, (6*quot≤47 ∧ 47<6*(quot+1)) ∧
      ∃ rest : Nat, 47=6*quot+rest ∧ rest<6 := by
        pm_step quot : Nat where 6*quot≤47 ∧ 47<6*(quot+1) using 7
        pm_finish rest : Nat where 47=6*quot+rest ∧ rest<6 using 5
    hints := #[hint "寻找不超过 47 的最大 6 的倍数。", correction "寻找不超过 47 的最大 6 的倍数。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "整数 n 可以按 d 个一组分完时，说 d 整除 n。若两数除以 d 留下相同余数，说两数模 d 同余。先找数位里能整组拿走的部分，再看剩下什么。"}
    ]
  } #[
    pick "数能取走几组完整的六" "8" #[option "8", option "6", option "7"],
    pick "记录剩余并检查上界" "11" #[option "1", option "5", option "11"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-32-2"
    title := "第 182 关 · 两堆的公因数"
    upstreamTitle := some "32.2"
    intro := "12 和 18 都是 6 的倍数，两者之和是几倍的 6？"
    conclusion := "6×(2＋3) 说明和仍被 6 整除。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Nat, (6*a=12) ∧
      ∃ b : Nat, (6*b=18) ∧
      ∃ count : Nat, count=a+b ∧ 6*count=12+18 := by
        pm_step a : Nat where 6*a=12 using 2
        pm_step b : Nat where 6*b=18 using 3
        pm_finish count : Nat where count=a+b ∧ 6*count=12+18 using 5
    hints := #[hint "把共同因数 6 提出。", correction "把共同因数 6 提出。"]
  } #[
    pick "把十二拆为六的若干倍" "6" #[option "12", option "2", option "6"],
    pick "对十八取同一个单位" "6" #[option "3", option "6", option "18"],
    pick "合并整组的数量" "6" #[option "6", option "30", option "5"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-32-3"
    title := "第 183 关 · 钟面上的完整一圈"
    upstreamTitle := some "游戏拓展"
    intro := "时钟从 10 点再走 29 小时，钟面指向几点？"
    conclusion := "39 和 3 除以 12 余数相同，可以说它们每十二个一组，剩下的个数相同。"
    prelude := classroom
    challenge := challenge% :
      ∃ cycles : Nat, (12*cycles≤10+29 ∧ 10+29<12*(cycles+1)) ∧
      ∃ hour : Nat, 12*cycles+hour=10+29 ∧ hour<12 := by
        pm_step cycles : Nat where 12*cycles≤10+29 ∧ 10+29<12*(cycles+1) using 3
        pm_finish hour : Nat where 12*cycles+hour=10+29 ∧ hour<12 using 3
    hints := #[hint "12 小时一圈，先去掉整圈。", correction "12 小时一圈，先去掉整圈。"]
  } #[
    pick "从总刻度扣掉完整圈数" "2" #[option "3", option "2", option "4"],
    pick "读出剩余钟点" "9" #[option "9", option "15", option "3"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-32-4"
    title := "第 184 关 · 余数也能相加"
    upstreamTitle := some "游戏拓展"
    intro := "17≡2、24≡4（模 5）。17 加 24 除以 5 余几？"
    conclusion := "2＋4＝6，6≡1。"
    prelude := classroom
    challenge := challenge% :
      ∃ small : Nat, (small=17%5+24%5) ∧
      ∃ rest : Nat, rest=small%5 ∧ rest=(17+24)%5 := by
        pm_step small : Nat where small=17%5+24%5 using 6
        pm_finish rest : Nat where rest=small%5 ∧ rest=(17+24)%5 using small%5
    hints := #[hint "把两数换成余数，最后再取余。", correction "把两数换成余数，最后再取余。"]
  } #[
    pick "先把两加数换成余数" "1" #[option "1", option "41", option "6"],
    pick "把余数和再归到零至四" "small" #[option "small/5" "取整商当余数", option "small%5" "余数和再按五归组", option "small" "直接保留可能超过四的结果"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-32-5"
    title := "第 185 关 · 余数也能相乘"
    upstreamTitle := some "游戏拓展"
    intro := "17×24 除以 5 余几？"
    conclusion := "同余也允许相乘，因为含因数 5 的项都消成整组。"
    prelude := classroom
    challenge := challenge% :
      ∃ product : Nat, (product=(17%5)*(24%5)) ∧
      ∃ rest : Nat, rest=product%5 ∧ rest=(17*24)%5 := by
        pm_step product : Nat where product=(17%5)*(24%5) using 8
        pm_finish rest : Nat where rest=product%5 ∧ rest=(17*24)%5 using product%5
    hints := #[hint "把整组五去掉，乘剩下的 2 与 4。", correction "把整组五去掉，乘剩下的 2 与 4。"]
  } #[
    pick "只乘两个零头" "6" #[option "408", option "8", option "6"],
    pick "把零头的乘积再按五打包" "product" #[option "product%5" "把乘积再取余数", option "product" "保留所有零头的乘积", option "product/5" "取整组数"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-32-6"
    title := "第 186 关 · 为什么只看个位就能判偶数"
    upstreamTitle := some "32.3"
    intro := "n＝10q＋r。证明 n 除以 2 的余数与 r 相同。"
    conclusion := "个位是 0、2、4、6、8 恰对应余数为零。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      (10*q+r)%2=r%2 := by
        rw [show 10*q=2*(5*q) by omega]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "十颗一包，每包能完整分成两份。", correction "丢掉成组的偶数后，还要检查个位。"]
  } #[
    fact "把一个高位单位拆成 5 组 2",
    fact "从十位剔除成对的整组"
  ] (wrongMoves := #[{id := "other", label := "去掉十位后就认定散珠余数是零", code := "have zero : (10*q+r)%2=0 := by omega"}])

def level07 : Level := withMoves {
    id := "pm-32-7"
    title := "第 187 关 · 为什么末位为 0 或 5"
    upstreamTitle := some "32.3"
    intro := "证明加上多少整十都不改变模 5 的余数。"
    conclusion := "合法个位数字中只有 0、5 能被 5 整除。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      (10*q+r)%5=r%5 := by
        rw [show 10*q=5*(2*q) by omega]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "每十颗恰有两份五颗。", correction "尾数为 0 的整十数也可以按五分完。"]
  } #[
    fact "把一个高位单位拆成 2 组 5",
    fact "去掉整十中成组的五"
  ] (wrongMoves := #[{id := "other", label := "末位必须恰好等于五", code := "have onlyFive : (10*q+r)%5=0 → r=5 := by omega"}])

def level08 : Level := withMoves {
    id := "pm-32-8"
    title := "第 188 关 · 用整十去掉全部数量"
    upstreamTitle := some "32.3"
    intro := "3750 同时被 2、5 整除。按 10 个一组分完，剩几颗？"
    conclusion := "被 10 整除当且仅当个位为 0。"
    prelude := classroom
    challenge := challenge% :
      ∃ groups : Nat, (groups*10=3750) ∧
      ∃ remainder : Nat, 3750=10*groups+remainder ∧ remainder<10 := by
        pm_step groups : Nat where groups*10=3750 using 375
        pm_finish remainder : Nat where 3750=10*groups+remainder ∧ remainder<10 using 0
    hints := #[hint "最后一个数字是 0。", correction "最后一个数字是 0。"]
  } #[
    pick "装成每包十个的满组" "3750" #[option "750", option "375", option "3750"],
    pick "登记未装满的数量" "5" #[option "0", option "5", option "10"]
  ]
  (previous := some "refine ⟨0, ?_⟩\ndecide +kernel")

def level09 : Level := withMoves {
    id := "pm-32-9"
    title := "第 189 关 · 同末位的反例"
    upstreamTitle := some "32.3"
    intro := "14 和 24 末位同为 4，其中哪个不能被 4 整除？"
    conclusion := "相同末位能有不同余数，必须保留足够多位。"
    prelude := classroom
    challenge := challenge% :
      ∃ good : Nat, (good%4=0 ∧ (good=14 ∨ good=24)) ∧
      ∃ bad : Nat, (bad=14 ∨ bad=24) ∧ bad%10=good%10 ∧ bad%4≠0 := by
        pm_step good : Nat where good%4=0 ∧ (good=14 ∨ good=24) using 24
        pm_finish bad : Nat where (bad=14 ∨ bad=24) ∧ bad%10=good%10 ∧ bad%4≠0 using 14
    hints := #[hint "分别按四个一组分完。", correction "分别按四个一组分完。"]
  } #[
    pick "找能完整分成四份的数" "14" #[option "24", option "14", option "4"],
    pick "找同末位却分不尽的数" "24" #[option "24", option "4", option "14"]
  ]
  (previous := some "refine ⟨14, ?_⟩\ndecide +kernel")

def level10 : Level := withMoves {
    id := "pm-32-10"
    title := "第 190 关 · 被 4 整除看几位"
    upstreamTitle := some "32.3"
    intro := "n 写成 100q＋r。证明模 4 时只需保留末两位 r。"
    conclusion := "整百都能去掉；末两位组成的数必须是 4 的倍数。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      (100*q+r)%4=r%4 := by
        rw [show 100*q=4*(25*q) by omega]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "100＝25×4；14 和 24 的个位一样，余数相同吗？", correction "用 14 和 24 检查同末位能否给出同一结论。"]
  } #[
    fact "把一个高位单位拆成 25 组 4",
    fact "从整百里去掉四个一组的部分"
  ] (wrongMoves := #[{id := "other", label := "只看最后一个数字", code := "have ones : (100*q+r)%4=(r%10)%4 := by omega"}])

def level11 : Level := withMoves {
    id := "pm-32-11"
    title := "第 191 关 · 25 的四个尾数"
    upstreamTitle := some "32.3；25 拓展"
    intro := "为什么只需把最后两位与 00、25、50、75 比较？先证明去掉整百不影响余数。"
    conclusion := "这个范围内恰好有四个 25 的倍数。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      (100*q+r)%25=r%25 := by
        rw [show 100*q=25*(4*q) by omega]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "每百恰有四份二十五，末两位表示 0 至 99。", correction "把 25 和 15 分组试一试。都以 5 结尾，只有一个能整除。"]
  } #[
    fact "把一个高位单位拆成 4 组 25",
    fact "把每一百换成四份二十五再取余"
  ] (wrongMoves := #[{id := "other", label := "判二十五只保留个位", code := "have ones : (100*q+r)%25=(r%10)%25 := by omega"}])

def level12 : Level := withMoves {
    id := "pm-32-12"
    title := "第 192 关 · 尾数 00、25、50、75 一个不漏吗"
    upstreamTitle := some "32.3；25 拓展"
    intro := "已知末两位 r 小于 100，且 r 能被 25 整除。证明 r 一定是四种尾数之一。"
    conclusion := "整百部分的余数已经证明为零；这一关又证明了合法尾数清单是完整的。"
    prelude := classroom
    context := #["r : Nat", "h : r<100", "good : r%25=0"]
    challenge := challenge% (r : Nat) (h : r<100) (good : r%25=0) :
      r=0 ∨ r=25 ∨ r=50 ∨ r=75 := by
        have groups : r/25=0 ∨ r/25=1 ∨ r/25=2 ∨ r/25=3 := by omega
        have restore : r=25*(r/25) := by have := Nat.mod_add_div r 25; omega
        rw [restore]; rcases groups with hq | hq | hq | hq <;> rw [hq] <;> decide
    hints := #[hint "r 除以 25 的商只能是 0、1、2、3。把商的范围同余数条件合起来。", correction "00 是两位尾数的一种写法，也能整除。"]
  } #[
    fact "列出未满一百时可能的整商",
    fact "用余数为零把尾数还原为二十五的整倍数",
    fact "在四种整商上分别恢复尾数"
  ] (wrongMoves := #[{id := "other", label := "只列三个非零尾数", code := "have nonzero : r=25 ∨ r=50 ∨ r=75 := by omega"}])
  (previous := some "have groups : r/25<4 := by omega\nomega")

def level13 : Level := withMoves {
    id := "pm-32-13"
    title := "第 193 关 · 末两位都是零"
    upstreamTitle := some "32.3"
    intro := "从 100 到 199，末两位可写作 00 的最小正三位倍数 25 是多少？"
    conclusion := "100 的末两位同样满足判 25 的规则。"
    prelude := classroom
    challenge := challenge% :
      ∃ tail : Nat, (tail<100 ∧ tail%25=0 ∧ tail=PMath.readIn 10 [0,0]) ∧
      ∃ number : Nat, 100≤number ∧ number<200 ∧ number%100=tail ∧ number%25=0 := by
        pm_step tail : Nat where tail<100 ∧ tail%25=0 ∧ tail=PMath.readIn 10 [0,0] using 0
        pm_finish number : Nat where 100≤number ∧ number<200 ∧ number%100=tail ∧ number%25=0 using 100
    hints := #[hint "末两位 00 表示余下零。", correction "末两位 00 表示余下零。"]
  } #[
    pick "把尾巴 00 读成一个数量" "25" #[option "25", option "100", option "0"],
    pick "接在一百后面并核对整除" "125" #[option "0", option "100", option "125"]
  ]
  (previous := some "refine ⟨100, ?_⟩\ndecide +kernel")

def level14 : Level := withMoves {
    id := "pm-32-14"
    title := "第 194 关 · 去掉九份，只留一份"
    upstreamTitle := some "32.3"
    intro := "证明一个十 q 加个位 r，可以写成九份 q 加 q＋r。"
    conclusion := "模 9 的各位和判别从这个等式开始。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      10*q+r=9*q+(q+r) := by
        pm_rewrite (10 : Nat) using (9+1)
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    hints := #[hint "把 10 看成 9＋1。", correction "每个十拆成九加一，拆剩的一份 q 还在。"]
  } #[
    fact "把每个十改写成九加一",
    fact "将九份和剩下的一份归到两边"
  ] (wrongMoves := #[{id := "other", label := "丢开十位后只留个位", code := "have dropped : 10*q+r=9*q+r := by omega"}])
  (previous := some "omega")

def level15 : Level := withMoves {
    id := "pm-32-15"
    title := "第 195 关 · 为什么各位和判 9"
    upstreamTitle := some "32.3"
    intro := "把三位数与其各位和相减，百位多算 99 份，十位多算 9 份。证明二者除以 9 的余数相同。"
    conclusion := "从末位向左重复同样的拆分，可推广到任意多位数。"
    prelude := classroom
    context := #["h t u : Nat"]
    challenge := challenge% (h t u : Nat) :
      (100*h+10*t+u)%9=(h+t+u)%9 := by
        have H : 100*h+10*t+u=9*(11*h+t)+(h+t+u) := by omega
        rw [H]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "先拼证差出的整组，再消掉它们。", correction "十与一模九同余，十位的符号仍然是加。"]
  } #[
    fact "找出相差的九的倍数",
    fact "用整组与各位和替换原数",
    fact "去掉成组的九"
  ] (wrongMoves := #[{id := "other", label := "改用百位减十位加个位", code := "have alternating : (100*h+10*t+u)%9=(h+u-t)%9 := by omega"}])

def level16 : Level := withMoves {
    id := "pm-32-16"
    title := "第 196 关 · 为什么同一招也判 3"
    upstreamTitle := some "32.3"
    intro := "证明任意前缀 q 再接一位 r，与 q＋r 模 3 同余。"
    conclusion := "反复用这一步，最终只需看各位和能否被 3 整除。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      (10*q+r)%3=(q+r)%3 := by
        have H : 10*q+r=9*q+(q+r) := by omega
        rw [H]
        rw [show 9*q=3*(3*q) by omega]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "十比一多九，九能分成三组。", correction "10 除以 3 留 1，不能把整个前缀丢掉。"]
  } #[
    fact "把每十份拆成额外的九份和一份",
    fact "换入拆分结果",
    fact "把九份看成三组的整倍数",
    fact "去掉三的倍数"
  ] (wrongMoves := #[{id := "other", label := "只由个位判断整除三", code := "have ones : (10*q+r)%3=r%3 := by omega"}])

def level17 : Level := withMoves {
    id := "pm-32-17"
    title := "第 197 关 · 填个位让九整除"
    upstreamTitle := some "32.3"
    intro := "要让三位数 52□ 是 9 的倍数，个位填几？"
    conclusion := "5＋2＋2＝9，所以 522 被 9 整除。"
    prelude := classroom
    challenge := challenge% :
      ∃ subTotal : Nat, (subTotal=5+2) ∧
      ∃ digit : Nat, digit<10 ∧ (subTotal+digit)%9=0 ∧ (520+digit)%9=0 := by
        pm_step subTotal : Nat where subTotal=5+2 using 7
        pm_finish digit : Nat where digit<10 ∧ (subTotal+digit)%9=0 ∧ (520+digit)%9=0 using 9-subTotal
    hints := #[hint "10、100 除以 9 都余 1；各位相加。", correction "先把三个数位相加。填进去的数字必须同时使各位和及原数都被九整除。"]
  } #[
    pick "先数已知数位之和" "52" #[option "3", option "7", option "52"],
    pick "补一位并用原数验算" "subTotal" #[option "9-subTotal" "补到下一个九的倍数", option "subTotal" "照搬现有数位和", option "9" "总是填九"]
  ]
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level18 : Level := withMoves {
    id := "pm-32-18"
    title := "第 198 关 · 重排后余数变不变"
    upstreamTitle := some "32.3"
    intro := "数字是 4、2、6，任意重排。426 和 642 都被 3 整除，除以 9 的余数是多少？"
    conclusion := "各位和 12，故二者模 9 都余 3。"
    prelude := classroom
    challenge := challenge% :
      ∃ sum : Nat, (sum=4+2+6 ∧ sum=6+4+2) ∧
      ∃ rem : Nat, rem=sum%9 ∧ rem=426%9 ∧ rem=642%9 := by
        pm_step sum : Nat where sum=4+2+6 ∧ sum=6+4+2 using 12
        pm_finish rem : Nat where rem=sum%9 ∧ rem=426%9 ∧ rem=642%9 using sum%9
    hints := #[hint "先求各位和。", correction "先求各位和。"]
  } #[
    pick "分别取两串数字的各位和" "426" #[option "12", option "426", option "9"],
    pick "对照重排前后的余数" "sum" #[option "sum" "直接用各位和", option "sum/9" "取九的整组数", option "sum%9" "用各位和的余数"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level19 : Level := withMoves {
    id := "pm-32-19"
    title := "第 199 关 · 任意多位数也能判 9"
    upstreamTitle := some "32.3；拓展一般证明"
    intro := "对任意一串十进制数字证明：原数与各位和除以九余数相同。每次只需研究在较短数串右边添一个数字。"
    conclusion := "十相当于一个一加九；每添一位都保持结论，因此这条判别法对任意长度成立。"
    prelude := classroom
    context := #["ds : List PMath.Digit"]
    challenge := challenge% (ds : List PMath.Digit) :
      PMath.value ds%9=PMath.digitSum ds%9 := by
        induction ds
        rfl
        rename_i u left shorter
        simp only [PMath.value, PMath.digitSum]
        simp only [Nat.add_mod _ _ 9, Nat.mul_mod _ _ 9, show 10%9=1 by decide, Nat.one_mul, Nat.mod_mod] at *
        rw [shorter]
    hints := #[hint "空串表示 0。添末位 u 时，数值变成 10 倍前缀值加 u，而各位和只多 u。", correction "用各位和替换整串时，较短前缀的贡献必须保留。"]
    studyQuestion := [("zh", "空串表示 0。添末位 u 时，数值变成 10 倍前缀值加 u，而各位和只多 u。")]
  } #[
    fact "分成零位和在短串后添一位",
    fact "零位时两边都是零",
    fact "给新数字、短串和已有结论命名",
    fact "分别展开位值和各位数字和",
    fact "两边都先对各部分取余，十倍的余数化为一倍",
    fact "换用短串的结论"
  ] (wrongMoves := #[{id := "other", label := "去掉前缀，只看末位", code := "have onlyLast : PMath.value ds%9=0 := by rfl"}])

def level20 : Level := withMoves {
    id := "pm-32-20"
    title := "第 200 关 · 从判九迁移到判三"
    upstreamTitle := some "32.3；迁移"
    intro := "已经掌握“底数十与一同余时，数与各位和同余”。要让这份证明适用于三，请补齐唯一需要检查的条件。"
    conclusion := "10 与 1 相差 9；3 和 9 都能整除这个差，数字和判别法因此对两者都有效。"
    prelude := classroom
    context := #["ds : List PMath.Digit"]
    challenge := challenge% (ds : List PMath.Digit) :
      PMath.value ds%3=PMath.digitSum ds%3 := by
        apply PMath.digitTest
        decide
    hints := #[hint "把模数设成 3，再对比 10 和 1 的余数。", correction "方法可以复用，这次的模数要换成 3。"]
  } #[
    fact "应用刚学的逐位论证",
    fact "比较十和一除三的余数"
  ] (wrongMoves := #[{id := "other", label := "改用判九的模数", code := "apply PMath.digitTest 9"}])

def level21 : Level := withMoves {
    id := "pm-32-21"
    title := "第 201 关 · 判 6 的另一方向"
    upstreamTitle := some "32.2–32.3"
    intro := "如果每六个一组正好分完，也能分别按两个、三个分完吗？请给两份证明。"
    conclusion := "两方向合在一起才得到完整的判别法。"
    prelude := classroom
    context := #["n : Nat", "h : n%6=0"]
    challenge := challenge% (n : Nat) (h : n%6=0) :
      n%2=0 ∧ n%3=0 := by
        have six : 6∣n := Nat.dvd_of_mod_eq_zero h
        constructor
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2∣6) six)
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 3∣6) six)
    hints := #[hint "每个六都可以切成三个二，也可切成两个三。", correction "目标有两个结论，各需要一份理由。"]
  } #[
    fact "由余数零取出六的整倍数凭证",
    fact "分别核验两种分组",
    fact "六颗分成三对，用整除的传递性",
    fact "六颗分成两组三颗，再用传递性"
  ] (wrongMoves := #[{id := "other", label := "用整除六的凭证直接充当两份凭证", code := "exact h"}])
  (previous := some "constructor\nomega\nomega")

def level22 : Level := withMoves {
    id := "pm-32-22"
    title := "第 202 关 · 判 6 为什么要同时过两关"
    upstreamTitle := some "32.2–32.3"
    intro := "知道 n 除以 2 和 3 都余零，拼出“除以 6 也余零”。"
    conclusion := "6＝2×3，两个因数互素；“或”不能代替“且”。"
    prelude := classroom
    context := #["n : Nat", "h2 : n%2=0", "h3 : n%3=0"]
    challenge := challenge% (n : Nat) (h2 : n%2=0) (h3 : n%3=0) :
      n%6=0 := by
        have even : n%6=0 ∨ n%6=2 ∨ n%6=4 := by omega
        have notTwo : n%6≠2 := by omega
        have notFour : n%6≠4 := by omega
        exact even.resolve_right (fun h => h.elim notTwo notFour)
    hints := #[hint "在模 6 的余数中，偶数只有 0、2、4；其中只有 0 能被 3 整除。", correction "只有被 3 整除还可能是奇数，例如 9。"]
  } #[
    fact "用偶数条件只留下零、二、四",
    fact "用每三颗可分完排除余二",
    fact "用同一条件排除余四",
    fact "删除两种不可能的格子，留下余零"
  ] (wrongMoves := #[{id := "other", label := "把整除三的凭证直接当作整除六", code := "exact h3"}])
  (previous := some "have H : n%6=0 ∨ n%6=2 ∨ n%6=4 := by omega\nomega")

def level23 : Level := withMoves {
    id := "pm-32-23"
    title := "第 203 关 · 既要整除六，又要个位最小"
    upstreamTitle := some "32.3"
    intro := "填一个最小的个位数字，使 73□ 能被 6 整除。"
    conclusion := "732 可同时分成整对和整组三个。"
    prelude := classroom
    challenge := challenge% :
      ∃ sum : Nat, (sum=7+3) ∧
      ∃ digit : Nat, digit<10 ∧ digit%2=0 ∧ (sum+digit)%3=0 ∧ (730+digit)%6=0 ∧ ∀ i : Fin digit, (730+i.val)%6≠0 := by
        pm_step sum : Nat where sum=7+3 using 10
        pm_finish digit : Nat where digit<10 ∧ digit%2=0 ∧ (sum+digit)%3=0 ∧ (730+digit)%6=0 ∧ ∀ i : Fin digit, (730+i.val)%6≠0 using 2
    hints := #[hint "个位为偶数，而且各位和能被 3 整除。", correction "个位 8 虽然能让 738 被六整除，还要检查更小的偶数。题目要求的是最小的合格数位。"]
  } #[
    pick "先求已知两位的数字和" "73" #[option "3", option "10", option "73"],
    pick "从小到大检查偶数位，并排除更小答案" "8" #[option "2", option "8", option "0"]
  ]
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level24 : Level := withMoves {
    id := "pm-32-24"
    title := "第 204 关 · 能把两个条件直接相乘吗"
    upstreamTitle := some "游戏拓展"
    intro := "12 既被 4 又被 6 整除。它除以 24 余几？"
    conclusion := "同时满足两个判别，保证被最小公倍数 12 整除；直接相乘需要互素。"
    prelude := classroom
    challenge := challenge% :
      ∃ shared : Nat, (shared=Nat.lcm 4 6) ∧
      ∃ rem : Nat, 12%4=0 ∧ 12%6=0 ∧ rem=shared%(4*6) ∧ rem≠0 := by
        pm_step shared : Nat where shared=Nat.lcm 4 6 using 12
        pm_finish rem : Nat where 12%4=0 ∧ 12%6=0 ∧ rem=shared%(4*6) ∧ rem≠0 using 12
    hints := #[hint "4 和 6 有共同因子 2。", correction "4 和 6 有共同因子 2。"]
  } #[
    pick "求四和六合在一起保证的最小公倍数" "24" #[option "12", option "24", option "2"],
    pick "用十二试验直接相乘的规则" "0" #[option "0", option "24", option "12"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level25 : Level := withMoves {
    id := "pm-32-25"
    title := "第 205 关 · 怎样自己发明判 8 的规则"
    upstreamTitle := some "32.3；拓展"
    intro := "千位以上能全部去掉吗？把数写成 1000q＋r，证明只查 r 就够了。"
    conclusion := "1000 是 125 个 8，因此只看末三位；不足三位就用原数。"
    prelude := classroom
    context := #["q r : Nat"]
    challenge := challenge% (q r : Nat) :
      (1000*q+r)%8=r%8 := by
        rw [show 1000*q=8*(125*q) by omega]
        exact Nat.mul_add_mod_self_left _ _ _
    hints := #[hint "算一算 1000 是几个 8。", correction "100 不是 8 的整倍数，1000 才是。"]
  } #[
    fact "把一个高位单位拆成 125 组 8",
    fact "去掉每一千里的一百二十五组八"
  ] (wrongMoves := #[{id := "other", label := "判八只检查末两位", code := "have two : (1000*q+r)%8=(r%100)%8 := by omega"}])

def level26 : Level := withMoves {
    id := "pm-32-26"
    title := "第 206 关 · 一个数同时过三道检查"
    upstreamTitle := some "32.3"
    intro := "328、324、325，选同时被 2、4、8 整除的一个。"
    conclusion := "328＝8×41；每八个也可分成整组的四、整组的二。"
    prelude := classroom
    challenge := challenge% :
      ∃ groups : Nat, (8*groups=328) ∧
      ∃ chosen : Nat, (chosen=324 ∨ chosen=325 ∨ chosen=328) ∧ chosen=8*groups ∧ chosen%4=0 ∧ chosen%2=0 := by
        pm_step groups : Nat where 8*groups=328 using 41
        pm_finish chosen : Nat where (chosen=324 ∨ chosen=325 ∨ chosen=328) ∧ chosen=8*groups ∧ chosen%4=0 ∧ chosen%2=0 using 328
    hints := #[hint "先看能否分成完整的八，再检查另外两项。", correction "先看能否分成完整的八，再检查另外两项。"]
  } #[
    pick "用八个一组打包三百二十八" "40" #[option "82", option "41", option "40"],
    pick "用同一包拆成整组四和二" "324" #[option "328", option "324", option "325"]
  ]
  (previous := some "refine ⟨328, ?_⟩\ndecide +kernel")

def level27 : Level := withMoves {
    id := "pm-32-27"
    title := "第 207 关 · 十一的交替和"
    upstreamTitle := some "32.3"
    intro := "517 的各位从右往左轮流加减。7－1＋5 是几？"
    conclusion := "交替和等于 11，所以 517 能被 11 整除。"
    prelude := classroom
    challenge := challenge% :
      ∃ alternating : Int, (alternating=7-1+5) ∧
      ∃ remainder : Int, remainder=alternating%11 ∧ remainder=517%11 := by
        pm_step alternating : Int where alternating=7-1+5 using 11
        pm_finish remainder : Int where remainder=alternating%11 ∧ remainder=517%11 using 0
    hints := #[hint "一位加，一位减，百位又加。", correction "一位加，一位减，百位又加。"]
  } #[
    pick "从个位向左加减交替" "13" #[option "11", option "13", option "-1"],
    pick "对比交替和与原数的余数" "11" #[option "11", option "2", option "0"]
  ]
  (previous := some "refine ⟨11, ?_⟩\ndecide +kernel")

def level28 : Level := withMoves {
    id := "pm-32-28"
    title := "第 208 关 · 为什么 11 要交替加减"
    upstreamTitle := some "32.3"
    intro := "在十进制数后接一位 u，就成了 10q＋u。证明它与 u－q 除以 11 的余数相同。这里允许负数。"
    conclusion := "每接一位就把前缀的符号翻转一次；从个位向左看，符号因此一加一减。"
    prelude := classroom
    context := #["q u : Int"]
    challenge := challenge% (q u : Int) :
      (10*q+u)%11=(u-q)%11 := by
        have H : 10*q+u=11*q+(u-q) := by omega
        rw [H]
        exact Int.mul_add_emod_self_left _ _ _
    hints := #[hint "先写 10q＝11q－q，再去掉整组十一。", correction "10 与 −1 相差 11，所以前缀要翻转符号。"]
  } #[
    fact "提取原数里整组的十一",
    fact "把拆分式放回取余运算",
    fact "扔掉整组十一，只留下带符号的零头"
  ] (wrongMoves := #[{id := "other", label := "把模九的各位相加照搬到十一", code := "have plus : (10*q+u)%11=(q+u)%11 := by omega"}])
  (previous := some "have H : 10*q+u=11*q+(u-q) := by omega\nrw [H]\nomega")

def level29 : Level := withMoves {
    id := "pm-32-29"
    title := "第 209 关 · 零也是十一的倍数"
    upstreamTitle := some "32.3"
    intro := "看 121 和 123。哪一个的交替和是零？"
    conclusion := "1－2＋1＝0，而 3－2＋1＝2。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Int, (first=1-2+1) ∧
      ∃ second : Int, (second=3-2+1) ∧
      ∃ number : Nat, (number=121 ∨ number=123) ∧ (if number=121 then first else second)=0 ∧ number%11=0 := by
        pm_step first : Int where first=1-2+1 using 0
        pm_step second : Int where second=3-2+1 using 2
        pm_finish number : Nat where (number=121 ∨ number=123) ∧ (if number=121 then first else second)=0 ∧ number%11=0 using 121
    hints := #[hint "个位减十位再加百位；中间可以出现负数，用整数计算。", correction "个位减十位再加百位；中间可以出现负数，用整数计算。"]
  } #[
    pick "求一二一的交替和" "4" #[option "2", option "0", option "4"],
    pick "求一二三的交替和" "6" #[option "2", option "6", option "0"],
    pick "选交替和为零的三位数" "123" #[option "123", option "112", option "121"]
  ]
  (previous := some "refine ⟨121, ?_⟩\ndecide +kernel")

def level30 : Level := withMoves {
    id := "pm-32-30"
    title := "第 210 关 · 同时判三与四"
    upstreamTitle := some "32.3 练习"
    intro := "同时看末两位和各位和：312 与 318 中哪个能被 12 整除？"
    conclusion := "12 整除 312；318 能被 3 整除，末两位 18 却不能被 4 整除。"
    prelude := classroom
    challenge := challenge% :
      ∃ tail : Nat, (tail=312%100 ∧ tail%4=0) ∧
      ∃ number : Nat, (number=312 ∨ number=318) ∧ number%100=tail ∧ number%3=0 ∧ number%12=0 ∧ 318%12≠0 := by
        pm_step tail : Nat where tail=312%100 ∧ tail%4=0 using 12
        pm_finish number : Nat where (number=312 ∨ number=318) ∧ number%100=tail ∧ number%3=0 ∧ number%12=0 ∧ 318%12≠0 using 312
    hints := #[hint "12＝3×4，且 3、4 互素。", correction "12＝3×4，且 3、4 互素。"]
  } #[
    pick "用三一二的末两位检查四" "2" #[option "12", option "2", option "18"],
    pick "合并两个条件并查另一个候选" "318" #[option "318", option "132", option "312"]
  ]
  (previous := some "refine ⟨312, ?_⟩\ndecide +kernel")

def level31 : Level := withMoves {
    id := "pm-32-31"
    title := "第 211 关 · 先分五再分三"
    upstreamTitle := some "32.3 练习"
    intro := "735 同时过了 3、5 的判别。735 是多少个 15？"
    conclusion := "末位为 5，各位和为 15，因此也可先判后算。"
    prelude := classroom
    challenge := challenge% :
      ∃ packs : Nat, (5*packs=735) ∧
      ∃ groups : Nat, 3*groups=packs ∧ 15*groups=735 := by
        pm_step packs : Nat where 5*packs=735 using 147
        pm_finish groups : Nat where 3*groups=packs ∧ 15*groups=735 using 49
    hints := #[hint "15＝3×5，先除以 5 再除以 3。", correction "15＝3×5，先除以 5 再除以 3。"]
  } #[
    pick "先按五个一包" "150" #[option "150", option "245", option "147"],
    pick "每三包扎成一组十五" "147" #[option "45", option "49", option "147"]
  ]
  (previous := some "refine ⟨49, ?_⟩\ndecide +kernel")

def level32 : Level := withMoves {
    id := "pm-32-32"
    title := "第 212 关 · 自己推出判一百二十五的规则"
    upstreamTitle := some "32.3；拓展"
    intro := "用末三位判 125，1000 可分成多少个 125？然后把这条规则用到 17125，检查去掉整千以后余数会不会变。"
    conclusion := "125 的倍数判别由 125 整除 1000 得到。"
    prelude := classroom
    challenge := challenge% :
      ∃ groups : Nat, (125*groups=1000) ∧
      ∃ tail : Nat, tail=17125%1000 ∧ tail%125=17125%125 := by
        pm_step groups : Nat where 125*groups=1000 using 8
        pm_finish tail : Nat where tail=17125%1000 ∧ tail%125=17125%125 using 125
    hints := #[hint "把“整千能否丢掉”作为判断的第一步。", correction "把“整千能否丢掉”作为判断的第一步。"]
  } #[
    pick "把每个整千拆成整组" "4" #[option "80", option "8", option "4"],
    pick "在新数上保留末三位验证" "25" #[option "125", option "25", option "0"]
  ]
  (previous := some "refine ⟨8, ?_⟩\ndecide +kernel")

def level33 : Level := withMoves {
    id := "pm-32-33"
    title := "第 213 关 · 给过强的判别找反例"
    upstreamTitle := some "32.3 练习；拓展"
    intro := "4104 的各位和是 9。9、27 中，哪一个仅凭各位和是 9 就能保证整除？"
    conclusion := "数字和法的推理要用 10 与 1 同余；27 不能整除它们的差 9。"
    prelude := classroom
    challenge := challenge% :
      ∃ counterexample : Nat, (counterexample%27≠0 ∧ counterexample=PMath.readIn 10 [1,8]) ∧
      ∃ divisor : Nat, (divisor=9 ∨ divisor=27) ∧ 9%divisor=0 ∧ counterexample%divisor=0 := by
        pm_step counterexample : Nat where counterexample%27≠0 ∧ counterexample=PMath.readIn 10 [1,8] using 18
        pm_finish divisor : Nat where (divisor=9 ∨ divisor=27) ∧ 9%divisor=0 ∧ counterexample%divisor=0 using 9
    hints := #[hint "18 的各位和也是 9，用它试一试。", correction "18 的各位和也是 9，用它试一试。"]
  } #[
    pick "试一试各位和为九的十八" "27" #[option "18", option "27", option "9"],
    pick "确定十与一之差能够支持的判别" "27" #[option "27", option "18", option "9"]
  ]
  (previous := some "refine ⟨9, ?_⟩\ndecide +kernel")

def level34 : Level := withMoves {
    id := "pm-32-34"
    title := "第 214 关 · 代币问题中的不可能金额"
    upstreamTitle := some "游戏拓展"
    intro := "十枚 2 元或 5 元代币，合计 37 或 38 元。哪一个不可能？"
    conclusion := "37－20＝17 不能被 3 整除；38－20＝18 可以。"
    prelude := classroom
    challenge := challenge% :
      ∃ start : Nat, (start=10*2) ∧
      ∃ jump : Nat, (2+jump=5) ∧
      ∃ impossible : Nat, (impossible=37 ∨ impossible=38) ∧ (impossible-start)%jump≠0 ∧ ∀ i : Fin 11, start+jump*i.val≠impossible := by
        pm_step start : Nat where start=10*2 using 20
        pm_step jump : Nat where 2+jump=5 using 3
        pm_finish impossible : Nat where (impossible=37 ∨ impossible=38) ∧ (impossible-start)%jump≠0 ∧ ∀ i : Fin 11, start+jump*i.val≠impossible using 37
    hints := #[hint "从 20 元起，每替换一枚增加 3 元。", correction "从 20 元起，每替换一枚增加 3 元。"]
  } #[
    pick "从十枚两元币开始" "10" #[option "10", option "50", option "20"],
    pick "算每次替换的金额变化" "5" #[option "2", option "3", option "5"],
    pick "找所有零至十次替换都无法达到的总额" "38" #[option "37", option "38", option "35"]
  ]
  (previous := some "refine ⟨37, ?_⟩\ndecide +kernel")

private def concept32 : Reading where
  lang := "zh"
  title := "概念与例题 · 整除与同余"
  body := "d 整除 n 意味着 n 能分成整数个 d。两个数模 d 同余，意味着按 d 分组时留下同样多的零头。\n\n**例**　23 和 8 除以 5 都余 3。将 23 换成 8，差了三整组，所以在五格环上位置不变。"

def level35 : Level := withMoves {
    id := "pm-32-35"
    title := "第 181A 关 · 用见证说明整除"
    upstreamTitle := some "32.1–32.2｜定义"
    intro := "给“7 整除 91”找一个倍数见证，再检查 92 多出的余数。"
    conclusion := "余数由零变成一，就失去整除关系。"
    prelude := classroom
    challenge := challenge%  :
      ∃ witness : Nat, (7*witness=91) ∧
      ∃ r : Nat, 92=7*witness+r ∧ r<7 := by
        pm_step witness : Nat where 7*witness=91 using 13
        pm_finish r : Nat where 92=7*witness+r ∧ r<7 using 1
    hints := #[hint "整除要求有整数使除数乘它恰好等于原数。", correction "整除要求有整数使除数乘它恰好等于原数。"]
    readings := #[concept32]
  } #[
    pick "给出整倍数" "12" #[option "14", option "13", option "12"],
    pick "读取相邻数的零头" "0" #[option "1", option "0", option "7"]
  ]

def level36 : Level := withMoves {
    id := "pm-32-36"
    title := "第 183A 关 · 绕环向左走"
    upstreamTitle := some "32；拓展同余｜例题"
    intro := "一个八格环编号 0 到 7。从 1 出发逆时针走 4 格。先给出有向整数位置，再换成环上的标准编号。"
    conclusion := "负位置也有介于零和模数之间的标准余数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ raw : Int, (raw=1-4) ∧
      ∃ slot : Int, slot=raw%8 ∧ 0≤slot ∧ slot<8 := by
        pm_step raw : Int where raw=1-4 using -3
        pm_finish slot : Int where slot=raw%8 ∧ 0≤slot ∧ slot<8 using 5
    hints := #[hint "可以给整数位置加上整圈的八。", correction "可以给整数位置加上整圈的八。"]
    readings := #[concept32]
  } #[
    pick "先在数轴上走" "3" #[option "-3", option "3", option "5"],
    pick "选回环上的格号" "3" #[option "3", option "-3", option "5"]
  ]

def level37 : Level := withMoves {
    id := "pm-32-37"
    title := "第 185A 关 · 末两位如何校验大乘积"
    upstreamTitle := some "32；拓展同余｜性质"
    intro := "求 203×407 的末两位。先丢掉两个数的整百部分，再计算剩余乘积。"
    conclusion := "末两位可在乘前取余，最后再取余。"
    prelude := classroom
    challenge := challenge%  :
      ∃ small : Nat, (small=(203%100)*(407%100)) ∧
      ∃ tail : Nat, tail=small%100 ∧ tail=(203*407)%100 := by
        pm_step small : Nat where small=(203%100)*(407%100) using 21
        pm_finish tail : Nat where tail=small%100 ∧ tail=(203*407)%100 using 21
    hints := #[hint "进位制与模一百相连。", correction "进位制与模一百相连。"]
    readings := #[concept32]
  } #[
    pick "只乘末两位" "10" #[option "10", option "210", option "21"],
    pick "核验末两位" "1" #[option "0", option "21", option "1"]
  ]

def level38 : Level := withMoves {
    id := "pm-32-38"
    title := "第 192A 关 · 补一个未知的十位"
    upstreamTitle := some "32.3｜应用"
    intro := "让 3□6 同时被 4 和 3 整除。先确定使末两位可被 4 整除的最小奇数十位，再找满足两条规则的最小十位。"
    conclusion := "联合判别能把两个条件的候选集合取交集。"
    prelude := classroom
    challenge := challenge%  :
      ∃ odd : Nat, (0<odd ∧ odd%2=1 ∧ (10*odd+6)%4=0 ∧ ∀ i : Fin odd, i.val%2≠1 ∨ (10*i.val+6)%4≠0) ∧
      ∃ digit : Nat, digit<10 ∧ (306+10*digit)%12=0 ∧ ∀ i : Fin digit, (306+10*i.val)%12≠0 := by
        pm_step odd : Nat where 0<odd ∧ odd%2=1 ∧ (10*odd+6)%4=0 ∧ ∀ i : Fin odd, i.val%2≠1 ∨ (10*i.val+6)%4≠0 using 1
        pm_finish digit : Nat where digit<10 ∧ (306+10*digit)%12=0 ∧ ∀ i : Fin digit, (306+10*i.val)%12≠0 using 3
    hints := #[hint "先看十位改变后末两位怎样交替，再查各位和。", correction "先看十位改变后末两位怎样交替，再查各位和。"]
    readings := #[concept32]
  } #[
    pick "试最小的奇数十位" "3" #[option "0", option "1", option "3"],
    pick "给出最小的合格十位" "1" #[option "3", option "1", option "9"]
  ]

def level39 : Level := withMoves {
    id := "pm-32-39"
    title := "第 197A 关 · 两数模六同余，能否约二"
    upstreamTitle := some "32；拓展同余｜反例"
    intro := "2×1 与 2×4 模 6 的余数相同。分别检查 1 和 4 在模 6、模 3 时的关系。"
    conclusion := "同余中的约分需要检查共同因子。"
    prelude := classroom
    challenge := challenge%  :
      ∃ same : Nat, (same=(2*1)%6 ∧ same=(2*4)%6) ∧
      ∃ newMod : Nat, newMod>1 ∧ newMod∣6 ∧ 1%newMod=4%newMod := by
        pm_step same : Nat where same=(2*1)%6 ∧ same=(2*4)%6 using 2
        pm_finish newMod : Nat where newMod>1 ∧ newMod∣6 ∧ 1%newMod=4%newMod using 3
    hints := #[hint "取消公因子时模数可能也要改变。", correction "取消公因子时模数可能也要改变。"]
    readings := #[concept32]
  } #[
    pick "核验放大后的余数" "4" #[option "2", option "4", option "0"],
    pick "选能保留同余的模数" "6" #[option "6", option "2", option "3"]
  ]

def level40 : Level := withMoves {
    id := "pm-32-40"
    title := "第 201A 关 · 一周循环上的日期"
    upstreamTitle := some "32；拓展同余｜应用"
    intro := "把星期一编号为 0。今天星期四，过 100 天是哪一格？先去掉完整的周，再把剩余天数接上。"
    conclusion := "任何完整的七天都不会改变星期格。"
    prelude := classroom
    challenge := challenge%  :
      ∃ days : Nat, (days=100%7) ∧
      ∃ day : Nat, day=(3+days)%7 := by
        pm_step days : Nat where days=100%7 using 2
        pm_finish day : Nat where day=(3+days)%7 using 5
    hints := #[hint "先确定今天编号是三。", correction "先确定今天编号是三。"]
    readings := #[concept32]
  } #[
    pick "去掉整周" "14" #[option "14", option "1", option "2"],
    pick "加到今天的格号" "6" #[option "2", option "5", option "6"]
  ]

def level41 : Level := withMoves {
    id := "pm-32-41"
    title := "第 183B 关 · 加整圈保留余数"
    upstreamTitle := some "32.1–32.2；同余｜定理"
    intro := "无论原有多少颗，补入任意多袋、每袋 d 颗，按 d 颗分组后的零头有什么变化？把整袋移到前面说明。"
    conclusion := "加任意整圈会回到同一格。"
    prelude := classroom
    context := #["x k d : Nat"]
    challenge := challenge% (x k d : Nat) :
      (x+k*d)%d=x%d := by
        rw [Nat.add_comm x]
        exact Nat.mul_add_mod_self_right _ _ _
    hints := #[hint "移走 d 的整倍数不妨碍取余。", correction "移走 d 的整倍数不妨碍取余。"]
    readings := #[concept32]
  } #[
    fact "先把整袋调到前面",
    fact "消掉按 d 打包的部分"
  ] (wrongMoves := #[{id := "other", label := "加一颗永远也回到原格", code := "have bad : (8+1)%5=8%5 := by decide"}])

def level42 : Level := withMoves {
    id := "pm-32-42"
    title := "第 195A 关 · 十的任意次幂为何模九余一"
    upstreamTitle := some "32.3｜定理"
    intro := "个位的权值是 1。证明不断乘以 10 之后，每个高位权值除九仍余一。"
    conclusion := "所有数位权值模九都可换成一，这是各位和判别的根基。"
    prelude := classroom
    context := #["k : Nat"]
    challenge := challenge% (k : Nat) :
      10^k%9=1 := by
        induction k
        decide
        rename_i k prev
        rw [Nat.pow_succ,Nat.mul_mod,prev]
    hints := #[hint "下一位是在上一位后再乘十。", correction "下一位是在上一位后再乘十。"]
    readings := #[concept32]
  } #[
    fact "从个位向高位逐栏验证",
    fact "个位的权值是一",
    fact "取相邻低位的已知余数",
    fact "把十的余数和低位余数相乘"
  ] (wrongMoves := #[{id := "other", label := "将同样结论套到模七", code := "have bad : 10%7=1 := by decide"}])

def level43 : Level := withMoves {
    id := "pm-32-43"
    title := "第 214A 关 · 鸡兔腿数的必要条件"
    upstreamTitle := some "32；整数方程拓展｜性质"
    intro := "给 c 只鸡、r 只兔，不代入头数，证明总腿数一定是偶数。"
    conclusion := "任何奇数腿数都能立刻排除。"
    prelude := classroom
    context := #["c r : Nat"]
    challenge := challenge% (c r : Nat) :
      2∣2*c+4*r := by
        refine ⟨c+2*r,?_⟩
        omega
    hints := #[hint "把总数写成 2 的整倍数，给出倍数见证。", correction "把总数写成 2 的整倍数，给出倍数见证。"]
    readings := #[concept32]
  } #[
    fact "提出有多少对腿",
    fact "核对一鸡一对、一兔两对"
  ] (wrongMoves := #[{id := "other", label := "由偶数就断定腿数也被四整除", code := "have bad : 4∣2 := by decide"}])

def world : World where
  id := "pm-32"
  title := "第32章　整除规律与同余"
  group := "初等数论"
  description := "§32.1–32.3；拓展同余。从余数到判别，再对余数做运算。"
  prerequisites := #["pm-31"]
  levels := #[
    level01, level35, level02, level03, level36, level41, level04,
    level05, level37, level06, level07, level08, level09, level10,
    level11, level12, level38, level13, level14, level15, level42,
    level16, level17, level39, level18, level19, level20, level21,
    level40, level22, level23, level24, level25, level26, level27,
    level28, level29, level30, level31, level32, level33, level34,
    level43
  ]

end PrimaryMath.C32
