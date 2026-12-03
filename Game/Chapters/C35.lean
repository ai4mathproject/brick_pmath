import Game.Support

/-! 第35章　欧几里得算法 · §35.1–35.2。用余数缩小问题，再倒推整系数表示。 -/

namespace PrimaryMath.C35
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-35-1"
    title := "第 224 关 · 从两个倍数取出余数"
    upstreamTitle := some "35.1"
    intro := "48＝18×2＋12。任何同时整除 48 和 18 的数，还一定整除这个式子中的哪个正余数？"
    conclusion := "反过来也能相加还原 48，两对数的公因子相同。"
    prelude := classroom
    challenge := challenge% :
      ∃ q : Nat, (18*q≤48 ∧ 48<18*(q+1)) ∧
      ∃ r : Nat, 18*q+r=48 ∧ r<18 ∧ Nat.gcd 48 18=Nat.gcd 18 r := by
        pm_step q : Nat where 18*q≤48 ∧ 48<18*(q+1) using 2
        pm_finish r : Nat where 18*q+r=48 ∧ r<18 ∧ Nat.gcd 48 18=Nat.gcd 18 r using 12
    hints := #[hint "相减消去两份 18。", correction "相减消去两份 18。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "两数共有的正因子中，最大的叫最大公因数。把大数写成小数的若干倍加余数，公因子能随等式一起搬过去。用余数替换大数，问题就变小。"}
    ]
  } #[
    pick "从四十八取出整份十八" "3" #[option "1", option "2", option "3"],
    pick "拿余数替换原数，检查最大公因数不变" "6" #[option "12", option "6", option "30"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-35-2"
    title := "第 225 关 · 辗转相除直到零"
    upstreamTitle := some "35.1"
    intro := "用辗转相除法求 48 和 18 的最大公因数。"
    conclusion := "12 除 6 余零，最后一个非零余数是 6。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Nat, (a=48%18) ∧
      ∃ b : Nat, (b=18%a) ∧
      ∃ g : Nat, a%b=0 ∧ g=b ∧ g=Nat.gcd 48 18 := by
        pm_step a : Nat where a=48%18 using 12
        pm_step b : Nat where b=18%a using 18%a
        pm_finish g : Nat where a%b=0 ∧ g=b ∧ g=Nat.gcd 48 18 using 6
    hints := #[hint "48 除 18 余 12；18 除 12 余 6。", correction "48 除 18 余 12；18 除 12 余 6。"]
  } #[
    pick "做第一轮带余除法" "6" #[option "12", option "6", option "18"],
    pick "用刚才的余数接下一轮" "a%18" #[option "a%18" "逆转被除数与除数", option "18/a" "用整商代替余数", option "18%a" "将十八除以刚才的余数再取余"],
    pick "找到最后一个非零余数" "0" #[option "12", option "6", option "0"]
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-35-3"
    title := "第 226 关 · 反向读余数记录"
    upstreamTitle := some "35.2"
    intro := "把 6＝18－12、12＝48－2×18 合起来：6＝□×18－48。"
    conclusion := "最大公因数写成了原两数的整系数线性组合。"
    prelude := classroom
    challenge := challenge% :
      ∃ removed : Int, (48-removed*18=12) ∧
      ∃ coefficient : Int, 6=18-(48-removed*18) ∧ 6=coefficient*18-48 := by
        pm_step removed : Int where 48-removed*18=12 using 2
        pm_finish coefficient : Int where 6=18-(48-removed*18) ∧ 6=coefficient*18-48 using 3
    hints := #[hint "将第二个等式代入第一个。", correction "将第二个等式代入第一个。"]
  } #[
    pick "把十二换成四十八和十八的差" "-2" #[option "-2", option "3", option "2"],
    pick "收集十八的带符号系数" "2" #[option "-3", option "3", option "2"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-35-4"
    title := "第 227 关 · 票价的公因数限制"
    upstreamTitle := some "35.2"
    intro := "用 8 元和 12 元两种票凑数，允许整张退票。14 与 20 哪个凑不出？"
    conclusion := "最大公因数限制可得到的金额。"
    prelude := classroom
    challenge := challenge% :
      ∃ g : Nat, (g=Nat.gcd 8 12) ∧
      ∃ bad : Nat, (bad=14 ∨ bad=20) ∧ bad%g≠0 := by
        pm_step g : Nat where g=Nat.gcd 8 12 using 4
        pm_finish bad : Nat where (bad=14 ∨ bad=20) ∧ bad%g≠0 using 14
    hints := #[hint "任何整系数组合都是 4 的倍数。", correction "任何整系数组合都是 4 的倍数。"]
  } #[
    pick "找所有票价共有的最大单位" "2" #[option "8", option "4", option "2"],
    pick "按这个单位检查不可达到的金额" "20" #[option "14", option "20", option "16"]
  ]
  (previous := some "refine ⟨14, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-35-5"
    title := "第 228 关 · 辗转相除为什么不改变公因子"
    upstreamTitle := some "35.1"
    intro := "把大数写成 b×q＋r。对任意正因子候选 d，说明“d 同时整除 b 和大数”恰好等价于“d 同时整除 b 和 r”。"
    conclusion := "两对数的公因子完全相同，所以最大公因数也相同。把大问题换成余数问题有了理由。"
    prelude := classroom
    context := #["b r q d : Nat"]
    challenge := challenge% (b r q d : Nat) :
      (d∣b ∧ d∣b*q+r) ↔ (d∣b ∧ d∣r) := by
        constructor
        intro old
        exact ⟨old.1, (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd old.1 q)).mpr old.2⟩
        intro newPair
        exact ⟨newPair.1, Nat.dvd_add (Nat.dvd_mul_right_of_dvd newPair.1 q) newPair.2⟩
    hints := #[hint "从大数中减掉 b 的整倍数可取出余数；反方向把整倍数加回去。需要两个方向。", correction "从大数中减掉 b 的整倍数可取出余数；反方向把整倍数加回去。需要两个方向。"]
  } #[
    fact "分别证明可以拿走和可以加回",
    fact "先取旧的两份整除凭证",
    fact "把已知可整除的整块拿走",
    fact "再取新的两份整除凭证",
    fact "加回整块，恢复大数的整除"
  ] (wrongMoves := #[{id := "other", label := "只证明可以加回就结束双向证明", code := "exact fun (h : d∣b ∧ d∣r) => Nat.dvd_add (Nat.dvd_mul_right_of_dvd h.1 q) h.2"}])
  (previous := some "have h : d∣b*q := Nat.dvd_mul_right_of_dvd hb q\nexact Nat.dvd_add h hr")

private def concept35 : Reading where
  lang := "zh"
  title := "概念与例题 · 辗转相除与整系数组合"
  body := "用大数除以小数，再用小数除以余数，直到余零。每一轮的最大公因数保持相同。\n\n**例**　28＝10×2＋8，10＝8×1＋2，8＝2×4。因此最大公因数是 2，逆读还可写出 2＝3×10−28。"

def level06 : Level := withMoves {
    id := "pm-35-6"
    title := "第 224A 关 · 用同样大的方砖铺地"
    upstreamTitle := some "35.1｜定义"
    intro := "长 30 厘米、宽 18 厘米的矩形要用最大的整厘米正方砖铺满。先求砖边，再算砖数。"
    conclusion := "最大公因数给出最大砖边。"
    prelude := classroom
    challenge := challenge%  :
      ∃ edge : Nat, (edge=Nat.gcd 30 18) ∧
      ∃ tiles : Nat, tiles=(30/edge)*(18/edge) := by
        pm_step edge : Nat where edge=Nat.gcd 30 18 using 6
        pm_finish tiles : Nat where tiles=(30/edge)*(18/edge) using 15
    hints := #[hint "边长必须同时整除长和宽。", correction "边长必须同时整除长和宽。"]
    readings := #[concept35]
  } #[
    pick "求公共长度单位" "3" #[option "6", option "3", option "9"],
    pick "把两边的块数相乘" "8" #[option "8", option "90", option "15"]
  ]

def level07 : Level := withMoves {
    id := "pm-35-7"
    title := "第 225A 关 · 交换辗转相除的起点"
    upstreamTitle := some "35.1｜例题"
    intro := "用 63 和 27 做两轮辗转相除，找出最后非零余数。若把两数交换，先多出的那一轮余多少？"
    conclusion := "调换初始顺序不会改变最大公因数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ first : Nat, (first=63%27 ∧ 27%first=0) ∧
      ∃ swapped : Nat, swapped=27%63 ∧ Nat.gcd 27 63=first := by
        pm_step first : Nat where first=63%27 ∧ 27%first=0 using 9
        pm_finish swapped : Nat where swapped=27%63 ∧ Nat.gcd 27 63=first using 27
    hints := #[hint "小数除以大数的商为零。", correction "小数除以大数的商为零。"]
    readings := #[concept35]
  } #[
    pick "找到最后非零余数" "0" #[option "0", option "18", option "9"],
    pick "查看反向开始的第一步" "9" #[option "0", option "27", option "9"]
  ]

def level08 : Level := withMoves {
    id := "pm-35-8"
    title := "第 226A 关 · 用两个水壶量出一升"
    upstreamTitle := some "35.2｜应用"
    intro := "有 5 升和 3 升两个壶。想用两个整壶数的差得到 1 升。先取两壶 3 升，再选需减掉几壶 5 升。"
    conclusion := "整系数线性组合可得到最大公因数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ three : Nat, (three=2*3) ∧
      ∃ large : Nat, 1+5*large=three := by
        pm_step three : Nat where three=2*3 using 6
        pm_finish large : Nat where 1+5*large=three using 1
    hints := #[hint "允许相减表示倒出已经量好的水。", correction "允许相减表示倒出已经量好的水。"]
    readings := #[concept35]
  } #[
    pick "量两小壶" "5" #[option "3", option "6", option "5"],
    pick "选择减去的大壶数" "2" #[option "1", option "2", option "0"]
  ]

def level09 : Level := withMoves {
    id := "pm-35-9"
    title := "第 227A 关 · 任何整数组合的公因数限制"
    upstreamTitle := some "35.2｜性质"
    intro := "两张整数票据都能按同一个 d 成组。证明把它们分别取任意整数倍再相加，仍是 d 的整倍数。"
    conclusion := "允许负系数也不会消除公因数的限制。"
    prelude := classroom
    context := #["d a b u v : Int", "ha : d∣a", "hb : d∣b"]
    challenge := challenge% (d a b u v : Int) (ha : d∣a) (hb : d∣b) :
      d∣u*a+v*b := by
        obtain ⟨i,hi⟩ := ha
        obtain ⟨j,hj⟩ := hb
        refine ⟨u*i+v*j,?_⟩
        rw [hi,hj]; grind
    hints := #[hint "先取出两个整除凭证的倍数，再合并成新的系数。", correction "先取出两个整除凭证的倍数，再合并成新的系数。"]
    readings := #[concept35]
  } #[
    fact "取出第一个倍数",
    fact "取出第二个倍数",
    fact "为合计给出整倍数见证",
    fact "代回票面值并重组因数"
  ] (wrongMoves := #[{id := "other", label := "随意加一元也一定保持公因数", code := "have bad : (4:Int)∣13 := by decide"}])

private def cardeuclid : Reading where
  lang := "zh"
  title := "概念与例题 · 任意两数的辗转相除法"
  body := "最大公约数也叫最大公因数，正整数 a、b 的最大公约数既要整除两数，又要能被它们的每个公因数整除。求它时反复将 (a,b) 换为 (b,a 除以 b 的余数)。只要 b>0 就继续；第二栏到 0 时，读第一栏。\n\n**例**　119÷34 商 3 余 17，34÷17 商 2 余 0。记录从 (119,34) 到 (34,17) 再到 (17,0)，答案是 17。开头两数颠倒也可照同一规则计算。"

def level10 : Level := withMoves {
    id := "pm-35-10"
    title := "第 224B 关 · 怎样给最大公约数发证书"
    upstreamTitle := some "35.1｜定义"
    intro := "18 与 30 可以按同一个数成组。先在 3 和 6 中找出较大的公约数，再检查所有可能的正公约数都能整除它。只挑出一个公约数够不够？"
    conclusion := "18 与 30 的正公约数是 1、2、3、6，最大的是 6。以后不必每次全部列出。"
    prelude := classroom
    challenge := challenge%  :
      ∃ g : Nat, (g=Nat.gcd 18 30 ∧ g∣18 ∧ g∣30) ∧
      ∃ cards : List Nat, cards=(List.range' 1 18).filter (fun n => 18%n==0 && 30%n==0) ∧ cards.all (fun n => g%n==0) := by
        pm_step g : Nat where g=Nat.gcd 18 30 ∧ g∣18 ∧ g∣30 using 6
        pm_finish cards : List Nat where cards=(List.range' 1 18).filter (fun n => 18%n==0 && 30%n==0) ∧ cards.all (fun n => g%n==0) using [1,2,3,6]
    hints := #[hint "“约数”和“因数”在这里同义。一张证书既要查自己能否约尽两数，又要查别的公约数都装得下。", correction "3 可以约尽 18 和 30，但公约数 6 不能整除 3。"]
    readings := #[cardeuclid]
  } #[
    pick "挑能装下全部共同因子的数" "3" #[option "3", option "12", option "6"],
    pick "核对共同因子清单" "[1,3,6]" #[option "[1,2,3,6,9]" "再加九", option "[1,2,3,6]" "一、二、三、六", option "[1,3,6]" "一、三、六"]
  ]

def level11 : Level := withMoves {
    id := "pm-35-11"
    title := "第 225B 关 · 余数接力赛"
    upstreamTitle := some "35.1｜例题"
    intro := "给两根长 1071 厘米和 462 厘米的绳找最长的共同整段。每轮把旧的小数交到左边，把余数交到右边，直到右边变成零。"
    conclusion := "1071＝2×462＋147，462＝3×147＋21，147＝7×21。最后右栏为零时左栏为 21，所以最大公约数为 21 厘米。"
    prelude := classroom
    challenge := challenge%  :
      ∃ r : Nat, (1071=2*462+r ∧ r<462) ∧
      ∃ s : Nat, (462=3*r+s ∧ s<r) ∧
      ∃ last : Nat, (r=7*s+last ∧ last<s) ∧
      ∃ answer : Nat, answer=s ∧ PMath.euclidRun 1071 462=(answer,[r,s,last]) := by
        pm_step r : Nat where 1071=2*462+r ∧ r<462 using 147
        pm_step s : Nat where 462=3*r+s ∧ s<r using 21
        pm_step last : Nat where r=7*s+last ∧ last<s using 0
        pm_finish answer : Nat where answer=s ∧ PMath.euclidRun 1071 462=(answer,[r,s,last]) using 21
    hints := #[hint "先从 1071 取走两份 462。下一轮请用 462 除以新余数。", correction "零是停止信号。答案在刚好分完时的除数那一栏。"]
    readings := #[cardeuclid]
  } #[
    pick "填第一轮的余数" "21" #[option "609", option "147", option "21"],
    pick "换两栏，再求余数" "147" #[option "21", option "147", option "7"],
    pick "查是否已经整除" "7" #[option "7", option "21", option "0"],
    pick "从整张接力记录读答案" "0" #[option "7", option "21", option "0"]
  ]

def level12 : Level := withMoves {
    id := "pm-35-12"
    title := "第 225C 关 · 第一轮就整除或右栏已经为零"
    upstreamTitle := some "35.1｜性质"
    intro := "一张记录从 (45,15) 开始，另一张从 (35,0) 开始。分别判断还要做几次除法，并写出两张答案卡。"
    conclusion := "15 整除 45，第一张只用一轮。第二张立即停在 35；每个 35 的约数也整除零。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, (PMath.euclidRun 45 15=(a,[0])) ∧
      ∃ b : Nat, PMath.euclidRun 35 0=(b,[]) ∧ Nat.gcd 35 0=b := by
        pm_step a : Nat where PMath.euclidRun 45 15=(a,[0]) using 15
        pm_finish b : Nat where PMath.euclidRun 35 0=(b,[]) ∧ Nat.gcd 35 0=b using 35
    hints := #[hint "先看右栏。右栏是零时直接读左栏；右栏有数时才进行除法。", correction "分清“做了一次，余数为零”与“一次都不需要做”。两种情形都不能把零作为新的除数。"]
    readings := #[cardeuclid]
  } #[
    pick "做一次整除并读最后的除数" "0" #[option "15", option "0", option "45"],
    pick "右栏已经是零，立即读数" "0" #[option "0", option "1", option "35"]
  ]

def level13 : Level := withMoves {
    id := "pm-35-13"
    title := "第 228A 关 · 任意一步都保持最大公约数"
    upstreamTitle := some "35.1｜定理"
    intro := "用 a、b 表示任意一行。证明改成 b 和“a 除以 b 的余数”时，两行的最大公约数一样。要同时说明新答案整除旧答案、旧答案也整除新答案。"
    conclusion := "每次换栏都保留同一批公约数。实际执行除法时只在 b>0 的行执行这步。"
    prelude := classroom
    context := #["a b : Nat"]
    challenge := challenge% (a b : Nat) :
      Nat.gcd a b=Nat.gcd b (a%b) := by
        obtain ⟨da,db⟩ := Nat.gcd_dvd a b
        obtain ⟨eb,er⟩ := Nat.gcd_dvd b (a%b)
        apply Nat.dvd_antisymm
        exact Nat.dvd_gcd db ((Nat.dvd_mod_iff db).mpr da)
        exact Nat.dvd_gcd ((Nat.dvd_mod_iff eb).mp er) eb
    hints := #[hint "第 228 关已说明已知能整除一整组时，整除原数与整除余数等价。把它应用到两行的最大公约数。", correction "只证明一个方向可能只说明一个数是另一个的约数。双向整除才能确定相等。"]
    readings := #[cardeuclid]
  } #[
    fact "拿原最大公约数的两条整除记录",
    fact "拿新最大公约数的两条整除记录",
    fact "用双向整除比对答案",
    fact "旧公约数整除小数也整除余数",
    fact "由小数和余数恢复原来的公约数"
  ] (wrongMoves := #[{id := "other", label := "两栏一起改成余数", code := "have bad : Nat.gcd 30 18=30%18 := by decide"}])

def level14 : Level := withMoves {
    id := "pm-35-14"
    title := "第 228B 关 · 辗转相除对每个输入都正确"
    upstreamTitle := some "35.1｜定理"
    intro := "看一台只会“停下”或“向前走一轮”的机器。证明它对任意两个自然数都能停，返回数学上定义的最大公约数。积木会帮你保留所有右栏更小时已经成立的结论。"
    conclusion := "每一轮都保留正确答案，且第二栏的非负整数严格下降，直到零。输入相同、次序相反或有一项为零时，仍使用同一台机器。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.schoolGcdStep" level13
    context := #["a b : Nat"]
    challenge := challenge% (a b : Nat) :
      (PMath.euclidRun a b).1=Nat.gcd a b := by
        induction b using Nat.strongRecOn generalizing a
        rename_i b smaller
        by_cases stop : b=0
        subst b; rw [PMath.euclidStop, Nat.gcd_zero_right]
        have pos := Nat.pos_of_ne_zero stop
        have next := smaller (a%b) (Nat.mod_lt a pos) b
        exact (PMath.euclidNext a b pos).trans (next.trans (PMath.schoolGcdStep a b).symm)
    hints := #[hint "右栏为零就检查停止规则。否则余数严格小于原右栏，在更小的那一行使用已经学过的结论。", correction "要严格变小才能保证最终停止。相邻两行答案相等也要另交一份凭证。"]
    readings := #[cardeuclid]
  } #[
    fact "按右栏的大小使用更小各行的结论",
    fact "命名当前右栏与已经会算的较小情形",
    fact "先看机器要不要停",
    fact "右栏为零，读左栏并核对最大公约数",
    fact "其余情形的除数为正",
    fact "余数严格变小，下一行可使用较小情形",
    fact "将机器一步、下一行的答案与不变性拼接"
  ] (wrongMoves := #[{id := "other", label := "右栏到零时把零当作答案", code := "have wrong : (PMath.euclidRun 5 0).1=0 := by decide +kernel"}])

def world : World where
  id := "pm-35"
  title := "第35章　欧几里得算法"
  group := "初等数论"
  description := "§35.1–35.2。用余数缩小问题，再倒推整系数表示。"
  prerequisites := #["pm-34"]
  levels := #[
    level01, level06, level10, level02, level07, level11, level12,
    level03, level08, level04, level09, level05, level13, level14
  ]

end PrimaryMath.C35
