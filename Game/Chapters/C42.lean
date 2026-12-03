import Game.Support

/-! 第42章　分数的小数展开 · §42.1–42.3。分类并证明，最后把循环小数还原为分数。 -/

namespace PrimaryMath.C42
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-42-1"
    title := "第 254 关 · 用十的幂检查最简分母"
    upstreamTitle := some "42.1"
    intro := "1/6、1/8、1/9 中谁能写成有限小数？填该分数。为什么另外两个分母永远等不到某个更大的十次幂？用因数三检验所有小数位数。"
    conclusion := "8＝2³；其他两个分母有素因数 3。"
    prelude := classroom
    challenge := challenge% :
      ∃ den : Nat, ((den=6 ∨ den=8 ∨ den=9) ∧ 10^3%den=0) ∧
      ∃ fraction : Nat × Nat, (PMath.lowest fraction ((1:Rat)/den)) ∧
      (∀ k : Nat, ¬6∣10^k ∧ ¬9∣10^k) := by
        pm_step den : Nat where (den=6 ∨ den=8 ∨ den=9) ∧ 10^3%den=0 using 8
        pm_step fraction : Nat × Nat where PMath.lowest fraction ((1:Rat)/den) using (1,8)
        intro k
        have noThree : ¬3∣10^k := fun h => (by have := Nat.mod_eq_zero_of_dvd h; have := PMath.powTenModThree k; omega)
        constructor
        exact fun six => noThree (Nat.dvd_trans (by decide : 3∣6) six)
        exact fun nine => noThree (Nat.dvd_trans (by decide : 3∣9) nine)
    hints := #[hint "最简分母能否整除十的某次幂？", correction "最简分母能否整除十的某次幂？"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "最简分母若能补成十的幂，就得到有限小数。否则追踪长除法的余数：余数的可能值有限，某一步会再次出现。反过来，可以把重复尾巴对齐后相减，还原分数。有理数的小数展开有限或最终循环；无限且不最终循环的实数是无理数。只看前几十位不能判定是否循环，更不能凭这些位判定超越性。"}
    ]
  } #[
    pick "从三个分母中挑一个可补到一千的" "6" #[option "9", option "8", option "6"],
    pick "还原对应的最简分数" "(1,6)" #[option "(1,8)" "1/8", option "(1,6)" "1/6", option "(2,16)" "2/16"],
    fact "允许小数位数任意增多",
    fact "十的任意次幂除以三余一，因此没有因子三",
    fact "分别排除六和九",
    fact "六含有因子三",
    fact "九也含有因子三"
  ]
  (previous := some "refine ⟨1/8, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-42-2"
    title := "第 255 关 · 把一百二十五补到一千"
    upstreamTitle := some "42.2"
    intro := "7/125＝□/1000。填分子。再解释最简分母为什么一定整除某个十的幂。若 a/b＝m/10ᵏ，先交叉相乘，再用 a、b 互素来消去 a。"
    conclusion := "分母只含 2、5，就可补成十的幂。反过来，有限小数约分只会从十的幂里消去因子。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (125*scale=1000) ∧
      ∃ top : Nat, (top=7*scale ∧ (top:Rat)/1000=7/125) ∧
      (∀ a b m k : Nat, Nat.Coprime b a → a*(10^k)=b*m → b∣10^k) := by
        pm_step scale : Nat where 125*scale=1000 using 8
        pm_step top : Nat where top=7*scale ∧ (top:Rat)/1000=7/125 using 7*scale
        intro a b m k reduced same
        have divides : b∣a*(10^k) := ⟨m,same⟩
        exact reduced.dvd_of_dvd_mul_left divides
    hints := #[hint "把 125 补到 1000。", correction "把 125 补到 1000。"]
  } #[
    pick "找共同扩分的倍数" "80" #[option "8", option "80", option "5"],
    pick "分子也乘相同的倍数" "7+scale" #[option "7+scale" "把倍数加在分子上", option "7" "只改变分母", option "7*scale" "分子随分母同倍扩大"],
    fact "取最简分数和有限小数相等的凭证",
    fact "从交叉乘积中读出整除关系",
    fact "像素数分解中那样消掉互素因子"
  ]
  (previous := some "refine ⟨56, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-42-3"
    title := "第 256 关 · 非零余数有多少种"
    upstreamTitle := some "42.3"
    intro := "除以 7 时，余数若一直非零，最多有几种不同的非零余数？对任意正除数 d，若连续记录 d 个非零余数，为什么必有重复？用可选余数的个数证明。"
    conclusion := "一旦重复同一余数，商的后续数字就循环。其他分母同理。"
    prelude := classroom
    challenge := challenge% :
      ∃ last : Nat, (last+1=7) ∧
      ∃ number : Nat, (number=((List.range 7).filter (fun r => r≠0)).length ∧ number=last) ∧
      (∀ (d : Nat) (rows : List Nat), 0<d → rows.length=d → (∀ r ∈ rows, 0<r ∧ r<d) → ¬rows.Nodup) := by
        pm_step last : Nat where last+1=7 using 6
        pm_step number : Nat where number=((List.range 7).filter (fun r => r≠0)).length ∧ number=last using 6
        intro d rows pos visits bound distinct
        have inside : rows ⊆ List.range' 1 (d-1) := fun r hr => List.mem_range'_1.mpr (by have := bound r hr; omega)
        have capacity := distinct.length_le_of_subset inside
        simp only [List.length_range'] at capacity; omega
    hints := #[hint "列出小于 7 的正整数。", correction "列出小于 7 的正整数。"]
  } #[
    pick "找合法余数中最大的数" "7" #[option "7", option "5", option "6"],
    pick "排除余零，数可重复的状态" "7" #[option "8", option "6", option "7"],
    fact "先假设记录中全部不同",
    fact "所有记录只能从一到 d 减一的格子中选",
    fact "没有重复时记录数至多等于格子数",
    fact "比较格子数和记录数得到矛盾"
  ]
  (previous := some "refine ⟨6, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-42-4"
    title := "第 257 关 · 对齐两个循环尾"
    upstreamTitle := some "42.3"
    intro := "令 x＝0.272727…，100x－x＝27。把 x 化为最简分数。"
    conclusion := "重复块有两位，所以乘 100；有非循环前缀时，可先移走前缀再相减。"
    prelude := classroom
    challenge := challenge% :
      ∃ shift : Nat, (shift=10^([2,7]:List Nat).length) ∧
      ∃ factor : Nat, (factor+1=shift) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((27:Rat)/factor) ∧ (100*answer.1)/answer.2=27 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 2 := by
        pm_step shift : Nat where shift=10^([2,7]:List Nat).length using 100
        pm_step factor : Nat where factor+1=shift using shift-1
        pm_finish answer : Nat × Nat where PMath.lowest answer ((27:Rat)/factor) ∧ (100*answer.1)/answer.2=27 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 2 using (3,11)
    hints := #[hint "两个无限尾巴对齐相消，得到 99x＝27。", correction "两个无限尾巴对齐相消，得到 99x＝27。"]
  } #[
    pick "按一个循环节的长度选放大倍数" "10" #[option "1000", option "100", option "10"],
    pick "相减后收集未知数的系数" "shift" #[option "shift-1" "放大后的数减去一份原数", option "shift" "只数放大倍数", option "shift+1" "把两行相加"],
    pick "解相消后的方程并约分" "(27,99)" #[option "(27,99)" "27/99", option "(27,100)" "27/100", option "(3,11)" "3/11"]
  ]
  (previous := some "refine ⟨3/11, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-42-5"
    title := "第 258 关 · 先移过不循环的一位"
    upstreamTitle := some "42.3"
    intro := "毕业题：x＝0.1666…，10x＝1.666…，100x＝16.666…。求 x。"
    conclusion := "你可以用长除法走回 0.1666…，从两个方向检验结论。"
    prelude := classroom
    challenge := challenge% :
      ∃ firstShift : Nat, (firstShift=10^1) ∧
      ∃ factor : Nat, (factor=10*firstShift-firstShift) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((16-1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ (10*((10*answer.1)%answer.2))/answer.2=6 ∧ PMath.firstReturn answer.2 ((10*answer.1)%answer.2) 1 := by
        pm_step firstShift : Nat where firstShift=10^1 using 10
        pm_step factor : Nat where factor=10*firstShift-firstShift using 10*firstShift-firstShift
        pm_finish answer : Nat × Nat where PMath.lowest answer ((16-1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ (10*((10*answer.1)%answer.2))/answer.2=6 ∧ PMath.firstReturn answer.2 ((10*answer.1)%answer.2) 1 using (1,6)
    hints := #[hint "相减得 90x＝15，再约分。", correction "非循环的开头要先移走。检查两次放大后的尾巴从同一位开始重复，再求两行的差。"]
  } #[
    pick "把开头的一位移到整数部分" "1" #[option "10", option "1", option "100"],
    pick "再移一个循环位后相减" "10*firstShift-1" #[option "10*firstShift-1" "从放大一百倍只减原数", option "firstShift-1" "只移过一位", option "10*firstShift-firstShift" "两条尾巴对齐后相减"],
    pick "用两整数部分之差求最简分数" "(1,9)" #[option "(15,90)" "15/90", option "(1,6)" "1/6", option "(1,9)" "1/9"]
  ]
  (previous := some "refine ⟨1/6, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-42-6"
    title := "第 259 关 · 给无限循环找到有理数"
    upstreamTitle := some "42.1"
    intro := "小禾说无限小数都是无理数。0.111… 化成最简分数是多少？"
    conclusion := "无限循环小数仍是有理数。"
    prelude := classroom
    challenge := challenge% :
      ∃ factor : Nat, (factor+1=10^1) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 1 := by
        pm_step factor : Nat where factor+1=10^1 using 9
        pm_finish answer : Nat × Nat where PMath.lowest answer ((1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 1 using (1,9)
    hints := #[hint "十倍减原数，得九倍等于 1。", correction "十倍减原数，得九倍等于 1。"]
  } #[
    pick "对一位循环节做十倍减一倍" "10" #[option "10", option "99", option "9"],
    pick "给零点循环一写出最简分数" "(1,10)" #[option "(2,18)" "2/18", option "(1,9)" "1/9", option "(1,10)" "1/10"]
  ]
  (previous := some "refine ⟨1/9, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-42-7"
    title := "第 260 关 · 循环尾为何能消去"
    upstreamTitle := some "42.3"
    intro := "两个放大后的数都含同一条尾巴 t。用相消的等式说明 100x－x 为什么会留下整数。"
    conclusion := "无穷尾巴被作为同一个数替换并相消；重复两位就用一百倍。"
    prelude := classroom
    context := #["x t : Rat", "big : 100*x=27+t", "small : x=t"]
    challenge := challenge% (x t : Rat) (big : 100*x=27+t) (small : x=t) :
      100*x-x=27 := by
        rw [big]
        rw [small]
        exact Rat.add_sub_cancel
    hints := #[hint "把 100x 写成 27 加同样的尾巴，把 x 写成那条尾巴。", correction "两边的相同尾部应在相减时一起抵消。"]
  } #[
    fact "把放大后的数换成整数和尾巴",
    fact "换回同一条尾巴",
    fact "消去相同的有理数尾巴"
  ] (wrongMoves := #[{id := "other", label := "只从整数一边删去尾巴", code := "have trim : 100*x=27 := big"}])

private def concept42 : Reading where
  lang := "zh"
  title := "概念与例题 · 十进制展开与分数"
  body := "最简分母整除某个十的幂时展开终止。循环小数可先移位对齐重复尾巴，再相减变成整数方程。\n\n**例**　设 x＝0.363636…，则 100x−x＝36。故 x＝36/99＝4/11，乘回 99 也得到 36。"

def level08 : Level := withMoves {
    id := "pm-42-8"
    title := "第 254A 关 · 分母为二与五的乘积"
    upstreamTitle := some "42.2｜性质"
    intro := "求 3/80 的最少小数位，把它写成相应十次幂分母的分数。"
    conclusion := "十的幂要同时提供足够多的两种因子。"
    prelude := classroom
    challenge := challenge%  :
      ∃ k : Nat, (10^k%80=0 ∧ ∀ i : Fin k, 10^i.val%80≠0) ∧
      ∃ n : Nat, 80*n=3*10^k := by
        pm_step k : Nat where 10^k%80=0 ∧ ∀ i : Fin k, 10^i.val%80≠0 using 4
        pm_finish n : Nat where 80*n=3*10^k using 375
    hints := #[hint "80＝2⁴×5，还需要三个五。", correction "80＝2⁴×5，还需要三个五。"]
    readings := #[concept42]
  } #[
    pick "找到第一个可用分母" "3" #[option "5", option "4", option "3"],
    pick "同步扩分" "125" #[option "375", option "125", option "37"]
  ]

def level09 : Level := withMoves {
    id := "pm-42-9"
    title := "第 257A 关 · 循环节开头也可能为零"
    upstreamTitle := some "42.3｜例题"
    intro := "x＝0.090909…。移动两位后相减。先定系数，再给 x 找最简分数。"
    conclusion := "前导零属于循环块时也要计入移位长度。"
    prelude := classroom
    challenge := challenge%  :
      ∃ coefficient : Nat, (coefficient=10^2-1) ∧
      ∃ fraction : Nat × Nat, PMath.lowest fraction (9/(coefficient:Rat)) := by
        pm_step coefficient : Nat where coefficient=10^2-1 using 99
        pm_finish fraction : Nat × Nat where PMath.lowest fraction (9/(coefficient:Rat)) using (1,11)
    hints := #[hint "循环块是 09，包含两位。", correction "循环块是 09，包含两位。"]
    readings := #[concept42]
  } #[
    pick "移两位减原数" "9" #[option "99", option "9", option "100"],
    pick "约去共同因子" "(9,99)" #[option "(9,99)" "9/99", option "(1,1)" "1", option "(1,11)" "1/11"]
  ]

def level10 : Level := withMoves {
    id := "pm-42-10"
    title := "第 258A 关 · 有限前缀能判定循环吗"
    upstreamTitle := some "42.3；数系拓展｜反例"
    intro := "0.1234 和 0.12345 在千分位上给出同样的截断。将两者换成十万分位的整数，再量它们的差。"
    conclusion := "凭有限个相同数字，不能断定两个实数相同，也不能据此断定超越性。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, ((a:Rat)/100000=0.1234) ∧
      ∃ b : Nat, (b:Rat)/100000=0.12345 ∧ b/100=a/100 ∧ b≠a := by
        pm_step a : Nat where (a:Rat)/100000=0.1234 using 12340
        pm_finish b : Nat where (b:Rat)/100000=0.12345 ∧ b/100=a/100 ∧ b≠a using 12345
    hints := #[hint "相同的前三位不决定后面的量。", correction "相同的前三位不决定后面的量。"]
    readings := #[concept42]
  } #[
    pick "细读第一段" "1234" #[option "1234", option "12345", option "12340"],
    pick "检查相同粗刻度下的区别" "12340" #[option "12350", option "12345", option "12340"]
  ]

def level11 : Level := withMoves {
    id := "pm-42-11"
    title := "第 255A 关 · 让分母由十的幂倍增"
    upstreamTitle := some "42.2｜例题"
    intro := "把 7/20 扩为百分之几，再扩为千分之几。验证多写一位时尾部添加的数字。"
    conclusion := "有限展开的尾零来自对单位的进一步细分。"
    prelude := classroom
    challenge := challenge%  :
      ∃ hundred : Nat, (20*hundred=7*100) ∧
      ∃ thousand : Nat, 20*thousand=7*1000 ∧ thousand=10*hundred := by
        pm_step hundred : Nat where 20*hundred=7*100 using 35
        pm_finish thousand : Nat where 20*thousand=7*1000 ∧ thousand=10*hundred using 350
    hints := #[hint "先保证分数的总值相同。", correction "先保证分数的总值相同。"]
    readings := #[concept42]
  } #[
    pick "求百分位分子" "14" #[option "70", option "35", option "14"],
    pick "细分成千分位" "35" #[option "350", option "35", option "305"]
  ]

def level12 : Level := withMoves {
    id := "pm-42-12"
    title := "第 254B 关 · 终止以后还能写更多位"
    upstreamTitle := some "42.2｜定理"
    intro := "若分母 d 已整除 10 的 k 次幂，再多写一位时能否仍用十的幂当分母？给出新的整除见证。"
    conclusion := "有限小数可以在任何更细的十进制刻度上精确表示。"
    prelude := classroom
    context := #["d k : Nat", "h : d∣10^k"]
    challenge := challenge% (d k : Nat) (h : d∣10^k) :
      d∣10^(k+1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_right_of_dvd h 10
    hints := #[hint "把原倍数再乘十。", correction "把原倍数再乘十。"]
    readings := #[concept42]
  } #[
    fact "将下一次幂拆成原幂乘十",
    fact "沿用旧整除关系并乘十"
  ] (wrongMoves := #[{id := "other", label := "分母只要小于十的幂就能整除", code := "have bad : 3∣100 := by decide"}])

def level13 : Level := withMoves {
    id := "pm-42-13"
    title := "第 259A 关 · 同一循环节可读两遍"
    upstreamTitle := some "41.3、42.3｜定理"
    intro := "甲记录 x 的两位循环，得到 99x＝p。乙把同一段重复写两遍，得到 9999x。证明后者的整数等于 101p。"
    conclusion := "用更长的重复块也能写出同一个有理数。"
    prelude := classroom
    context := #["x p : Rat", "two : 99*x=p"]
    challenge := challenge% (x p : Rat) (two : 99*x=p) :
      9999*x=101*p := by
        have reg : 9999*x=101*(99*x) := by grind
        rw [reg,two]
    hints := #[hint "9999＝101×99，两行的循环长度不同但 x 相同。", correction "9999＝101×99，两行的循环长度不同但 x 相同。"]
    readings := #[concept42]
  } #[
    fact "把四位移位系数分成一百零一组",
    fact "用两位循环的等式替换"
  ] (wrongMoves := #[{id := "other", label := "四位循环的系数只是两位的两倍", code := "have bad : 9999=2*99 := by decide"}])

def level14 : Level := withMoves {
    id := "pm-42-14"
    title := "第 259B 关 · 零点循环九到底落在哪里"
    upstreamTitle := some "42.3；小数展开拓展｜定理"
    intro := "设 x 是 0.999… 的位置。把小数点右移一位，得到 10x＝9＋x。先消去完全相同的尾巴，再确定这个数究竟等于几。"
    conclusion := "1.000… 和 0.999… 是同一个点的两种小数写法；每个有限的 0.99…9 仍小于一。"
    prelude := classroom
    context := #["K : Type", "Lean.Grind.Field K", "Lean.Grind.IsCharP K 0", "x : K", "aligned : 10*x=9+x"]
    challenge := challenge% (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (x : K) (aligned : 10*x=9+x) :
      x=1 := by
        have cancel : 9*x=9 := by grind
        have scaled : 9*x=9*(1:K) := by grind
        grind
    hints := #[hint "10x 与 x 的差是 9x。这里说的是无限重复，不是截取有限个 9。", correction "10x 与 x 的差是 9x。这里说的是无限重复，不是截取有限个 9。"]
    readings := #[concept42]
  } #[
    fact "从两行移去同一循环尾",
    fact "将右边也写成九乘一个单位",
    fact "共同的九非零，可以消去"
  ] (wrongMoves := #[{id := "other", label := "把有限的 0.99 也当成一", code := "have bad : (0.99:Rat)=1 := by decide +kernel"}])

def world : World where
  id := "pm-42"
  title := "第42章　分数的小数展开"
  group := "小数"
  description := "§42.1–42.3。分类并证明，最后把循环小数还原为分数。"
  prerequisites := #["pm-41"]
  levels := #[
    level01, level08, level12, level02, level11, level03, level04,
    level09, level05, level10, level06, level13, level14, level07
  ]

end PrimaryMath.C42
