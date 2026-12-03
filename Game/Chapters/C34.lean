import Game.Support

/-! 第34章　算术基本定理 · 原书第34章。从分解树走到存在性、唯一性与素数整除引理。 -/

namespace PrimaryMath.C34
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-34-1"
    title := "第 218 关 · 一棵分解树的叶子"
    upstreamTitle := some "34"
    intro := "把 60 分成 6×10 再分解，最终出现几个因数 2？"
    conclusion := "60＝2²×3×5。"
    prelude := classroom
    challenge := challenge% :
      ∃ leaves : List Nat, (PMath.factors 60 leaves) ∧
      ∃ copies : Nat, copies=leaves.count 2 := by
        pm_step leaves : List Nat where PMath.factors 60 leaves using [2,3,2,5]
        pm_finish copies : Nat where copies=leaves.count 2 using leaves.count 2
    hints := #[hint "6＝2×3，10＝2×5。", correction "一棵完整分解树不能留下 6 这样的合数。检查每片叶子都是素数，乘积也正好是 60。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "对大于一的整数，不断把合数拆成两个更小因子。算术基本定理说最后得到的素数及每种出现的次数唯一。先分清“总能拆出”和“两棵树结果相同”这两个问题。"}
    ]
  } #[
    pick "沿六乘十拆到每片叶子都是素数" "[6,2,5]" #[option "[2,2,3,5]" "2×2×3×5", option "[2,3,5]" "2×3×5", option "[2,3,2,5]" "2×3×2×5", option "[6,2,5]" "6×2×5"],
    pick "数末端二的重数" "leaves.length" #[option "leaves.count 2" "在素数卡单中数二", option "leaves.length" "数所有卡片", option "leaves.count 5" "数另一种素数"]
  ] (alternatives := #[#["[2,2,3,5]", "leaves.count 2"]])
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-34-2"
    title := "第 219 关 · 换一棵树也得到同一组叶子"
    upstreamTitle := some "34"
    intro := "从 4×15 开始分解 60，末端所有素数从小到大排列，最大的是几？"
    conclusion := "另一棵树得到同一组素数，顺序可变。"
    prelude := classroom
    challenge := challenge% :
      ∃ other : List Nat, (PMath.factors 60 other ∧ other.Perm [2,3,2,5]) ∧
      ∃ largest : Nat, largest∈other ∧ other.all (fun p => p≤largest) := by
        pm_step other : List Nat where PMath.factors 60 other ∧ other.Perm [2,3,2,5] using [2,2,3,5]
        pm_finish largest : Nat where largest∈other ∧ other.all (fun p => p≤largest) using 5
    hints := #[hint "继续拆每个合数。", correction "交换两片叶子仍是同一组因数。检查每种素数出现的次数，有没有漏掉第二张 2。"]
  } #[
    pick "从四乘十五重建素因数并配对" "[4,3,5]" #[option "[2,2,3,5]" "2×2×3×5", option "[4,3,5]" "4×3×5", option "[5,3,2,2]" "5×3×2×2"],
    pick "在树叶中找到最大值并验证上界" "3" #[option "3", option "15", option "5"]
  ] (alternatives := #[#["[5,3,2,2]", "5"]])
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-34-3"
    title := "第 220 关 · 为什么分解一定找得到"
    upstreamTitle := some "34"
    intro := "任取大于一的自然数 n。如果它是素数，一张卡就是完整分解；如果是合数，就拆成两个严格更小且大于一的因数。接着把短分解拼回去，证明每个 n 都有素因数分解。"
    conclusion := "素数可以停，合数可以变小；两种情形合起来覆盖每一个大于一的自然数。"
    prelude := classroom
    context := #["n : Nat", "hn : 1<n"]
    challenge := challenge% (n : Nat) (hn : 1<n) :
      ∃ xs : List Nat, PMath.factors n xs := by
        induction n using Nat.strongRecOn
        rename_i n smaller
        by_cases prime : PMath.prime n
        exact ⟨[n], PMath.oneFactor prime⟩
        obtain ⟨a,b,ha,ltA,hb,ltB,mul⟩ := PMath.splitComposite n hn prime
        obtain ⟨xs, left⟩ := smaller a ltA ha
        obtain ⟨ys, right⟩ := smaller b ltB hb
        exact ⟨xs++ys, mul ▸ PMath.joinFactors left right⟩
    hints := #[hint "挑战关。“对较小数都已会分解”是一张可以再用的归纳卡。必须先拿到两个因数确实更小的凭证。", correction "挑战关。“对较小数都已会分解”是一张可以再用的归纳卡。必须先拿到两个因数确实更小的凭证。"]
    studyQuestion := [("zh", "挑战关。“对较小数都已会分解”是一张可以再用的归纳卡。必须先拿到两个因数确实更小的凭证。")]
  } #[
    fact "允许使用所有更小整数的分解",
    fact "给当前数和较小数的结论命名",
    fact "按当前数是不是素数分两种",
    fact "素数就拿它自己当唯一一片叶子",
    fact "把合数拆成两个严格更小的因数",
    fact "为左因数取已有分解",
    fact "为右因数取已有分解",
    fact "拼接两棵分解树并检查原乘积"
  ] (wrongMoves := #[{id := "other", label := "把所有合数也直接当作素数叶子", code := "exact ⟨[n], PMath.oneFactor (by assumption)⟩"}])
  (previous := some "refine ⟨7, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-34-4"
    title := "第 221 关 · 素数为什么必落在一个因数中"
    upstreamTitle := some "34"
    intro := "已知素数 p 整除 a×b，且 p 不整除 a。考虑 p 和 a 的最大公因数：它是 p 的一个正因子。用素数的因子性质和互素消去，证明 p 必整除 b。"
    conclusion := "素数在乘积的一边必须能匹配到另一边的某个因数。例如 7 整除 15×14，且不整除 15，于是必须整除 14。"
    prelude := classroom
    context := #["p a b : Nat", "prime : PMath.prime p", "product : p∣a*b", "leftSide : ¬p∣a"]
    challenge := challenge% (p a b : Nat) (prime : PMath.prime p) (product : p∣a*b) (leftSide : ¬p∣a) :
      p∣b := by
        have options := PMath.primeDivisor prime (Nat.gcd_dvd_left p a)
        have cop : Nat.Coprime p a := options.resolve_right (fun e => leftSide (e ▸ Nat.gcd_dvd_right p a))
        exact cop.dvd_of_dvd_mul_left product
    hints := #[hint "最大公因数表示共同的最大正因子。它只能是 1 或 p，后一种会导致 p 整除 a。", correction "最大公因数表示共同的最大正因子。它只能是 1 或 p，后一种会导致 p 整除 a。"]
  } #[
    fact "把最大公因数当作素数的因子来检查",
    fact "排除最大公因数就是 p",
    fact "从乘积中消去与 p 互素的因数"
  ] (wrongMoves := #[{id := "other", label := "直接断言 p 整除左因数", code := "exact product"}])
  (previous := some "refine ⟨14, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-34-5"
    title := "第 222 关 · 匹配一片叶子再消去"
    upstreamTitle := some "34"
    intro := "两种分解都表示 84。匹配并消去两边的因数 7 后，两边都表示几？"
    conclusion := "在较小的数上继续匹配；直到两边都为 1，素因数及重数逐一相同。这说明任意两种分解仅顺序可能不同。"
    prelude := classroom
    challenge := challenge% :
      ∃ matched : Nat, (matched=7 ∧ matched∣84) ∧
      ∃ rest : Nat, matched*rest=84 ∧ PMath.factors rest [2,2,3] := by
        pm_step matched : Nat where matched=7 ∧ matched∣84 using 7
        pm_finish rest : Nat where matched*rest=84 ∧ PMath.factors rest [2,2,3] using 12
    hints := #[hint "把两边同除 7。", correction "把两边同除 7。"]
  } #[
    pick "选择两边共同的素因数七" "3" #[option "7", option "3", option "2"],
    pick "消去一片七，再比剩余叶子" "77" #[option "77", option "14", option "12"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-34-6"
    title := "第 223 关 · 为什么两棵树只有顺序会不同"
    upstreamTitle := some "34；拓展证明"
    intro := "两张卡单列出的全部是素数，且卡单的乘积相等。请逐张匹配素数，证明两张卡单只是顺序可能不同。相同素数出现几次就要匹配几次。"
    conclusion := "这给出了算术基本定理的唯一性。结合前面的存在性，每个大于一的整数都有素因数分解，而且仅有次序可变。"
    prelude := classroom
    context := #["xs ys : List Nat", "hx : PMath.primeList xs", "hy : PMath.primeList ys", "same : xs.prod=ys.prod"]
    challenge := challenge% (xs ys : List Nat) (hx : PMath.primeList xs) (hy : PMath.primeList ys) (same : xs.prod=ys.prod) :
      xs.Perm ys := by
        induction xs generalizing ys
        have empty := PMath.emptyOfProductOne hy same.symm
        exact empty ▸ List.Perm.nil
        rename_i p ps shorter
        have parts := PMath.unconsPrimes hx
        have found := PMath.matchPrime parts.1 ys hy (PMath.dividesOtherProduct same)
        have restEq := PMath.cancelMatched parts.1 found same
        have rest := shorter (ys.erase p) parts.2 (PMath.allAfterErase hy) restEq
        exact (rest.cons p).trans (List.perm_cons_erase found).symm
    hints := #[hint "用第一张卡 p 在另一单中找同一张。只删掉匹配到的一次；两边除以这个正数后才能对剩余卡单使用较短情形。", correction "每匹配一次只能删同一个素数的一张卡。要继续处理余单，先交出余单乘积仍相等的凭证。"]
    studyQuestion := [("zh", "用第一张卡 p 在另一单中找同一张。只删掉匹配到的一次；两边除以这个正数后才能对剩余卡单使用较短情形。")]
  } #[
    fact "按左边的卡单逐张处理",
    fact "空单的乘积为一，对方也只能为空",
    fact "让两张空单匹配",
    fact "给头一张、其余卡和较短结论命名",
    fact "取出头一张的素性和剩余卡的素性",
    fact "在右边乘积的素数卡中找到 p",
    fact "消去匹配到的一次 p",
    fact "匹配剩下的较短卡单",
    fact "把 p 放回两边，接受任意排列"
  ] (wrongMoves := #[{id := "other", label := "因为乘积相同就断定两张卡单逐项相同", code := "exact List.Perm.refl xs"}])
  (previous := some "exact Nat.eq_of_mul_eq_mul_left hp same")

private def concept34 : Reading where
  lang := "zh"
  title := "概念与例题 · 素因数分解"
  body := "分解树每次把一个合数换成两个较小因数，最后每片叶子都是素数。唯一性允许调换叶子顺序，要求重数一致。\n\n**例**　18 可以先拆 2×9，也可以拆 3×6。继续拆下去都得到一个 2、两个 3。"

def level07 : Level := withMoves {
    id := "pm-34-7"
    title := "第 218A 关 · 为什么素因数清单不收一"
    upstreamTitle := some "34｜定义"
    intro := "用 2×3 与 1×2×3 都可乘成 6。检查两组乘积，再判断哪一组每个因子都是素数。"
    conclusion := "排除任意添一，才能谈素因数重数的唯一性。"
    prelude := classroom
    challenge := challenge%  :
      ∃ value : Nat, (value=([1,2,3]:List Nat).prod ∧ value=2*3) ∧
      ∃ list : List Nat, PMath.factors value list := by
        pm_step value : Nat where value=([1,2,3]:List Nat).prod ∧ value=2*3 using 6
        pm_finish list : List Nat where PMath.factors value list using [2,3]
    hints := #[hint "素数的定义排除了 1。", correction "素数的定义排除了 1。"]
    readings := #[concept34]
  } #[
    pick "核对两个乘积" "5" #[option "5", option "7", option "6"],
    pick "选择全部是素数的卡单" "[1,2,3]" #[option "[2,3]" "2×3", option "[1,2,3]" "1×2×3", option "[3,2]" "3×2", option "[6]" "6"]
  ] (alternatives := #[#["6", "[3,2]"]])

def level08 : Level := withMoves {
    id := "pm-34-8"
    title := "第 219A 关 · 从素因数重数数因子"
    upstreamTitle := some "34；拓展｜应用"
    intro := "72＝2³×3²。因子中二的指数可从 0 选到 3，三的指数可从 0 选到 2。计算选法数，再与实际因子表核对。"
    conclusion := "唯一分解使每一种指数选择对应一个因子。"
    prelude := classroom
    challenge := challenge%  :
      ∃ options : Nat, (options=3+1) ∧
      ∃ count : Nat, count=options*(2+1) ∧ count=((List.range' 1 72).filter (fun k => 72%k==0)).length := by
        pm_step options : Nat where options=3+1 using 4
        pm_finish count : Nat where count=options*(2+1) ∧ count=((List.range' 1 72).filter (fun k => 72%k==0)).length using 12
    hints := #[hint "每个重数都能独立选择，零表示不取。", correction "每个重数都能独立选择，零表示不取。"]
    readings := #[concept34]
  } #[
    pick "数二的指数选法" "3" #[option "2", option "4", option "3"],
    pick "核对所有正因子的数目" "6" #[option "12", option "6", option "9"]
  ]

def level09 : Level := withMoves {
    id := "pm-34-9"
    title := "第 222A 关 · 乘积相同，因子就逐个相同吗"
    upstreamTitle := some "34｜反例"
    intro := "同伴用 2×18 和 3×12 说明分解不唯一。先算乘积，再把它们都拆到素数。"
    conclusion := "唯一性比较的是素因数清单。"
    prelude := classroom
    challenge := challenge%  :
      ∃ value : Nat, (value=2*18 ∧ value=3*12) ∧
      ∃ leaves : List Nat, PMath.factors value leaves := by
        pm_step value : Nat where value=2*18 ∧ value=3*12 using 36
        pm_finish leaves : List Nat where PMath.factors value leaves using [2,2,3,3]
    hints := #[hint "查每个末端是不是素数。", correction "查每个末端是不是素数。"]
    readings := #[concept34]
  } #[
    pick "检验两棵树的根" "24" #[option "36", option "24", option "18"],
    pick "拆到可以比较的叶子" "[2,18]" #[option "[2,18]" "2×18", option "[3,12]" "3×12", option "[2,2,3,3]" "2×2×3×3"]
  ]

def level10 : Level := withMoves {
    id := "pm-34-10"
    title := "第 220A 关 · 两份素因数清单怎样拼"
    upstreamTitle := some "34｜定理"
    intro := "左清单的积为 a、右清单的积为 b。证明把两列合在一起正好分解 a×b，并逐项检查没有引入合数。"
    conclusion := "乘积问题可以从两个更小的分解组合出来。"
    prelude := classroom
    context := #["a b : Nat", "xs ys : List Nat", "hx : PMath.factors a xs", "hy : PMath.factors b ys"]
    challenge := challenge% (a b : Nat) (xs ys : List Nat) (hx : PMath.factors a xs) (hy : PMath.factors b ys) :
      PMath.factors (a*b) (xs++ys) := by
        constructor
        rw [List.prod_append,hx.1,hy.1]
        simp [List.all_append,hx.2,hy.2]
    hints := #[hint "一份分解证书有“乘积正确”和“全为素数”两部分。", correction "一份分解证书有“乘积正确”和“全为素数”两部分。"]
    readings := #[concept34]
  } #[
    fact "将目标拆成乘积与素性两项",
    fact "先乘回两个子树",
    fact "把两个清单的逐项素性接起来"
  ] (wrongMoves := #[{id := "other", label := "拼接以后把两边的乘积相加", code := "have bad : 2*3=2+3 := by decide"}])

private def cardprimeCounts : Reading where
  lang := "zh"
  title := "概念与例题 · 质因数的个数怎样决定公约数和公倍数"
  body := "质因数也叫素因数。给每个质数单独设一栏，没出现的记零。公约数的每栏不能超过任何一边，于是取较小重数。公倍数的每栏需要同时够两边用，于是取较大重数。\n\n**例**　20＝2²×5，50＝2×5²。共有的卡片是一个 2、一个 5，最大公约数为 10。把两边都装得下需要两个 2、两个 5，最小公倍数为 100。10×100＝20×50。"

def level11 : Level := withMoves {
    id := "pm-34-11"
    title := "第 219B 关 · 质因数分解的次数怎样检验整除"
    upstreamTitle := some "34｜定理"
    intro := "一个数已经拆成全部为质数的卡片。任取质数 p，要从中拿 k 张 p。证明“p 的 k 次幂整除原数”与“卡单中至少有 k 张 p”意思相同，包括一张都没有的情形。"
    conclusion := "每个质数的重数就是它在分解中出现的次数。整除能逐栏检查，零次幂代表不用这一栏的卡。"
    prelude := classroom
    context := #["n p : Nat", "xs : List Nat", "hp : PMath.prime p", "cards : PMath.factors n xs", "k : Nat"]
    challenge := challenge% {n p : Nat} {xs : List Nat} (hp : PMath.prime p) (cards : PMath.factors n xs) (k : Nat) :
      p^k∣n ↔ k≤xs.count p := by
        obtain ⟨rest,split,noneLeft⟩ := PMath.splitPrimeCards hp xs cards.2
        rw [← cards.1, split]
        exact PMath.powerFits hp noneLeft _ _
    hints := #[hint "先把所有 p 单独堆起来。另一堆的乘积没有 p 这个因子，所以拿不出额外的一张。", correction "不能只看 p 出现过没有。比如 12 有两张 2，够拿 4，却不够拿 8。"]
    readings := #[cardprimeCounts]
  } #[
    fact "把 p 的卡和剩余卡彻底分开",
    fact "把原数换成这两堆的乘积",
    fact "剩余堆没有 p，能拿的次数恰好由原卡数限定"
  ] (wrongMoves := #[{id := "other", label := "出现一次便能拿任意多张", code := "have wrong : 2^3∣12 := by decide"}])

def world : World where
  id := "pm-34"
  title := "第34章　算术基本定理"
  group := "初等数论"
  description := "原书第34章。从分解树走到存在性、唯一性与素数整除引理。"
  prerequisites := #["pm-33"]
  levels := #[
    level01, level07, level02, level08, level11, level03, level10,
    level04, level05, level09, level06
  ]

end PrimaryMath.C34
