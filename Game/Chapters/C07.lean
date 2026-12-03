import Game.Support

/-! 第7章　长除法 · §7.1–7.6。找未知因数，留合法余数，逐位试商。 -/

namespace PrimaryMath.C07
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-07-1"
    title := "第 59 关 · 除法倒着问乘法"
    upstreamTitle := some "7.1"
    intro := "6×□＝54。每组 6 个能分几组？"
    conclusion := "除法找未知因数。"
    prelude := classroom
    challenge := challenge% :
      ∃ groups : Nat, (6*groups=54) ∧
      ∃ rest : Nat, 54=6*groups+rest ∧ rest<6 := by
        pm_step groups : Nat where 6*groups=54 using 9
        pm_finish rest : Nat where 54=6*groups+rest ∧ rest<6 using 0
    hints := #[hint "找乘回去等于 54 的数。", correction "找乘回去等于 54 的数。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "每组有 d 件，总共装了 q 个满组，还余 r 件：总数等于 d×q＋r，而且 0≤r<d。商就是满组数；若余量还够一组，商就还没数完。"}
    ]
  } #[
    pick "按每组六个找组数" "8" #[option "6", option "9", option "8"],
    pick "核对是否正好分完" "6" #[option "0", option "6", option "1"]
  ]
  (previous := some "refine ⟨9, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-07-2"
    title := "第 60 关 · 留一个装不满的袋子"
    upstreamTitle := some "7.2"
    intro := "29 颗每袋 4 颗，装尽整袋后余几颗？"
    conclusion := "29＝4×7＋1，余数小于 4。"
    prelude := classroom
    challenge := challenge% :
      ∃ bags : Nat, (4*bags≤29 ∧ 29<4*(bags+1)) ∧
      ∃ rest : Nat, 29=4*bags+rest ∧ rest<4 := by
        pm_step bags : Nat where 4*bags≤29 ∧ 29<4*(bags+1) using 7
        pm_finish rest : Nat where 29=4*bags+rest ∧ rest<4 using 1
    hints := #[hint "7 袋用 28 颗。", correction "7 袋用 28 颗。"]
  } #[
    pick "取最多的满袋" "6" #[option "7", option "6", option "8"],
    pick "记录袋外的余数" "5" #[option "5", option "3", option "1"]
  ]
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-07-3"
    title := "第 61 关 · 余数够一组怎么办"
    upstreamTitle := some "7.6"
    intro := "53＝6×7＋11。修正成带余除法后，商是多少？"
    conclusion := "53＝6×8＋5；除数必须大于零。"
    prelude := classroom
    challenge := challenge% :
      ∃ extra : Nat, (6*extra≤11 ∧ 11<6*(extra+1)) ∧
      ∃ quot : Nat, (quot=7+extra) ∧
      ∃ rest : Nat, 53=6*quot+rest ∧ rest<6 := by
        pm_step extra : Nat where 6*extra≤11 ∧ 11<6*(extra+1) using 1
        pm_step quot : Nat where quot=7+extra using 7+extra
        pm_finish rest : Nat where 53=6*quot+rest ∧ rest<6 using 5
    hints := #[hint "余数还能再装一整袋。", correction "余数还能再装一整袋。"]
  } #[
    pick "从十一颗里再装满几组" "0" #[option "0", option "2", option "1"],
    pick "把新组加入原商" "7+6*extra" #[option "7" "仍然用旧商", option "7+extra" "旧商加新装满的组", option "7+6*extra" "把新分走的颗数当组数"],
    pick "留下合法余数" "11" #[option "5", option "11", option "6"]
  ]
  (previous := some "refine ⟨8, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-07-4"
    title := "第 62 关 · 把十颗余珠继续分"
    upstreamTitle := some "7.2"
    intro := "选余数：59 除以 7 的余数可以写成 10 吗？若按合法余数重写，余多少？"
    conclusion := "余数必须从 0 到 6；有这个限制商才唯一。"
    prelude := classroom
    challenge := challenge% :
      ∃ extra : Nat, (extra=10/7) ∧
      ∃ rest : Nat, 10=7*extra+rest ∧ rest<7 ∧ 59%7=rest := by
        pm_step extra : Nat where extra=10/7 using 1
        pm_finish rest : Nat where 10=7*extra+rest ∧ rest<7 ∧ 59%7=rest using 3
    hints := #[hint "试着再减一个 7。", correction "试着再减一个 7。"]
  } #[
    pick "把十颗中的整组拿走" "0" #[option "2", option "1", option "0"],
    pick "核对修正后的余数" "10" #[option "3", option "10", option "7"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-07-5"
    title := "第 63 关 · 先取十组再看够几组"
    upstreamTitle := some "7.3"
    intro := "算 156÷12，先取 10 个 12，剩多少？"
    conclusion := "还能取 3 个 12，商 13。"
    prelude := classroom
    challenge := challenge% :
      ∃ leftover : Nat, (12*10+leftover=156) ∧
      ∃ more : Nat, (12*more=leftover) ∧
      ∃ quot : Nat, quot=10+more ∧ 12*quot=156 := by
        pm_step leftover : Nat where 12*10+leftover=156 using 36
        pm_step more : Nat where 12*more=leftover using 3
        pm_finish quot : Nat where quot=10+more ∧ 12*quot=156 using 10+more
    hints := #[hint "用 156 减 120。", correction "用 156 减 120。"]
  } #[
    pick "取出十个十二后还剩多少" "56" #[option "36", option "56", option "12"],
    pick "把剩余再分成满组" "36" #[option "36", option "13", option "3"],
    pick "合并两段商" "10*more" #[option "100+more" "把十组误作一百组", option "10+more" "合并两次取出的整组", option "10*more" "把两批组数相乘"]
  ]
  (previous := some "refine ⟨36, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-07-6"
    title := "第 64 关 · 落下一位到底做了什么"
    upstreamTitle := some "7.3–7.5"
    intro := "已读前缀 P＝d×q＋r。下一位是 a，新的前缀是 P×10＋a。找出先前商和余数各自变到了哪里。"
    conclusion := "落位产生待分的小数块 10r＋a，原商则向左移一位。"
    prelude := classroom
    context := #["p d q r a : Nat", "h : p=d*q+r"]
    challenge := challenge% (p d q r a : Nat) (h : p=d*q+r) :
      p*10+a=d*(q*10)+(r*10+a) := by
        rw [h]
        rw [Nat.add_mul]
        rw [Nat.mul_assoc, Nat.add_assoc]
    hints := #[hint "先替换 P，再把十倍分配给商的部分和余数的部分。", correction "给整个旧前缀乘十时，旧余数也要乘十。然后才能把新落下的数字加到余数部分。"]
    readings := #[
      {lang := "zh", title := "从旧的一行读到下一行", body := "```\n旧前缀 P        = d × q ＋ r\n接一位 a 的新数 = d × (10q) ＋ □\n```"}
    ]
  } #[
    fact "换入上一轮的商与余数",
    fact "把十倍分给两项",
    fact "重组乘法和加法"
  ] (wrongMoves := #[{id := "other", label := "只让商移位，保留旧余数大小", code := "have stay : p*10+a=d*(q*10)+(r+a) := by omega"}])

def level07 : Level := withMoves {
    id := "pm-07-7"
    title := "第 65 关 · 写下新商为什么成立"
    upstreamTitle := some "7.4–7.6"
    intro := "已把落下来的部分分成 s 个 d、余 t。证明商应写成原商左移后再加 s。"
    conclusion := "每轮都保持“已读前缀＝除数×已写商＋余数”。"
    prelude := classroom
    context := #["d q s t v : Nat", "h : v=d*s+t"]
    challenge := challenge% (d q s t v : Nat) (h : v=d*s+t) :
      d*(q*10)+v=d*(q*10+s)+t := by
        rw [h]
        rw [Nat.mul_add]
        rw [Nat.add_assoc]
    hints := #[hint "倒着使用分配律，把含 d 的两项合起来。", correction "新商 s 数的是几组 d，还要乘除数才能和余数相加。"]
  } #[
    fact "换入这一轮的试商结果",
    fact "展开新商对应的乘积",
    fact "将余数移到最后"
  ] (wrongMoves := #[{id := "other", label := "把末位商直接添到除法的余数上", code := "have stay : d*(q*10)+v=d*(q*10)+(s+t) := by omega"}])

def level08 : Level := withMoves {
    id := "pm-07-8"
    title := "第 66 关 · 试商为什么只需一位"
    upstreamTitle := some "7.2–7.6"
    intro := "上一轮的余数 r 小于除数 d。再落下一个十进制数位 a，证明新数块 10r＋a 除以 d 的商一定小于 10。"
    conclusion := "新数块严格小于 10d，因此新商位在 0 到 9 之内；这一步也允许得到零。"
    prelude := classroom
    context := #["d r a : Nat", "rest : r<d", "digit : a<10"]
    challenge := challenge% (d r a : Nat) (rest : r<d) (digit : a<10) :
      (10*r+a)/d<10 := by
        have pos : 0<d := by omega
        apply (Nat.div_lt_iff_lt_mul pos).2
        omega
    hints := #[hint "旧余数至多是 d－1，新数位至多是 9。先把新数块与十个 d 比较。", correction "旧余数至多是 d－1，新数位至多是 9。先把新数块与十个 d 比较。"]
  } #[
    fact "用旧余数确定除数为正",
    fact "把试商小于十改成比较数块和十组除数",
    fact "用余数和数位各自的上界收紧范围"
  ] (wrongMoves := #[{id := "other", label := "只检查末位小于十便宣布通关", code := "exact digit"}])
  (previous := some "omega")

def level09 : Level := withMoves {
    id := "pm-07-9"
    title := "第 67 关 · 不可跳过商的零"
    upstreamTitle := some "7.4–7.5"
    intro := "408÷4，商中间的十位该写几？"
    conclusion := "商 102；漏写 0 会改变数位。"
    prelude := classroom
    challenge := challenge% :
      ∃ hundreds : Nat, (4*hundreds=4) ∧
      ∃ tens : Nat, (tens=0/4) ∧
      ∃ ones : Nat, 10*(0%4)+8=4*ones ∧ 4*(100*hundreds+10*tens+ones)=408 := by
        pm_step hundreds : Nat where 4*hundreds=4 using 1
        pm_step tens : Nat where tens=0/4 using 0
        pm_finish ones : Nat where 10*(0%4)+8=4*ones ∧ 4*(100*hundreds+10*tens+ones)=408 using 2
    hints := #[hint "4 个百均分后，十位上有几个十可分？", correction "这一栏放不下一个完整的除数时，商记 0。若跳过这栏，个位会跑到十位上。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n        1 □ □\n   4 ⟌ 4 0 8\n       4\n       ─\n```"}
    ]
  } #[
    pick "先均分四个百" "4" #[option "4", option "0", option "1"],
    pick "十位没有可分的十，填一位" "2" #[option "1", option "0", option "2"],
    pick "落下个位并验算" "8" #[option "2", option "8", option "0"]
  ]
  (previous := some "refine ⟨0, ?_⟩\ndecide +kernel")

def level10 : Level := withMoves {
    id := "pm-07-10"
    title := "第 68 关 · 十二作除数也要占位"
    upstreamTitle := some "7.3–7.6"
    intro := "用 1236÷12 检查商中间的零。读完前两位恰好分完，落下 3 时商的这一位是多少？"
    conclusion := "商是 103，验算 12×103＝1236。"
    prelude := classroom
    challenge := challenge% :
      ∃ digit : Nat, (digit=3/12) ∧
      ∃ rest : Nat, (3=12*digit+rest ∧ rest<12) ∧
      ∃ last : Nat, 10*rest+6=12*last ∧ 1236=12*(100+10*digit+last) := by
        pm_step digit : Nat where digit=3/12 using 0
        pm_step rest : Nat where 3=12*digit+rest ∧ rest<12 using 3
        pm_finish last : Nat where 10*rest+6=12*last ∧ 1236=12*(100+10*digit+last) using (10*rest+6)/12
    hints := #[hint "3 小于除数，记录一个占位数字再落 6。", correction "3 小于除数，记录一个占位数字再落 6。"]
  } #[
    pick "落下三时写商的十位" "1" #[option "3", option "0", option "1"],
    pick "记十位尚未分掉的量" "0" #[option "3", option "0", option "12"],
    pick "落六后写最后一位" "(rest+6)/12" #[option "(rest+6)/12" "余数不换单位", option "(10*rest)/12" "落位时漏掉六", option "(10*rest+6)/12" "把余数换单位再落六并分组"]
  ]
  (previous := some "refine ⟨0, ?_⟩\ndecide +kernel")

def level11 : Level := withMoves {
    id := "pm-07-11"
    title := "第 69 关 · 个位可以找回来"
    upstreamTitle := some "1.2、1.8"
    intro := "若 n 由 t 个十和 u 个一组成，且 u 小于十，证明 n 除以十的余数就是 u。"
    conclusion := "标准摆法限定每栏 0 到 9，这个条件要用在余数上。"
    prelude := classroom
    context := #["n t u : Nat", "h : n=10*t+u", "hu : u<10"]
    challenge := challenge% (n t u : Nat) (h : n=10*t+u) (hu : u<10) :
      n%10=u := by
        rw [h]
        rw [Nat.mul_add_mod_self_left]
        exact Nat.mod_eq_of_lt hu
    hints := #[hint "先代回摆法，然后去掉整捆。", correction "整商给出满盒数，个位记录散珠数。"]
  } #[
    fact "把总数换成盒与散珠",
    fact "取余时拿走所有满盒",
    fact "不足十颗的散珠保留下来"
  ] (wrongMoves := #[{id := "other", label := "把数除十的商当成个位", code := "have digit : n/10=u := by omega"}])

def level12 : Level := withMoves {
    id := "pm-07-12"
    title := "第 70 关 · 其余数位可以找回来"
    upstreamTitle := some "1.2、1.8"
    intro := "n 颗珠子装满了 t 盒，每盒十颗，盒外不到十颗。说明 n 除以十的整数商为什么恰好是 t。"
    conclusion := "商保留左边的全部数位。"
    prelude := classroom
    context := #["n t u : Nat", "h : n=10*t+u", "hu : u<10"]
    challenge := challenge% (n t u : Nat) (h : n=10*t+u) (hu : u<10) :
      n/10=t := by
        rw [h]
        rw [Nat.mul_add_div (by decide : 0<10)]
        rw [Nat.div_eq_of_lt hu, Nat.add_zero]
    hints := #[hint "一盒十颗，少于十的散珠无法再多装一盒。", correction "先去掉不足一盒的散珠，再数整盒。"]
  } #[
    fact "把总数换成十份和零头",
    fact "分开数满盒与散珠能装的盒",
    fact "散珠不足再装一盒"
  ] (wrongMoves := #[{id := "other", label := "把散珠当作整商", code := "have digit : n/10=u := by omega"}])

def level13 : Level := withMoves {
    id := "pm-07-13"
    title := "第 71 关 · 同一个数不能有两种个位"
    upstreamTitle := some "1.2、1.6；拓展证明"
    intro := "有人将同一个 n 写成两组标准盒数和散珠。你已经分别找到了两组的余数凭证。用它们证明个位相同。"
    conclusion := "给定总数，个位只能是它除十的余数。"
    prelude := classroom
    context := #["n a b : Nat", "ha : n%10=a", "hb : n%10=b"]
    challenge := challenge% (n a b : Nat) (ha : n%10=a) (hb : n%10=b) :
      a=b := by
        rw [← ha]
        exact hb
    hints := #[hint "先把甲的个位换回 n 的余数，再用乙的凭证。", correction "要比较 a 和 b，把它们都改写为同一个余数。"]
  } #[
    fact "从甲的个位退回余数",
    fact "使用乙的余数凭证"
  ] (wrongMoves := #[{id := "other", label := "把同一余数的两张凭证相加", code := "have double : a+b=n%10 := by omega"}])

def level14 : Level := withMoves {
    id := "pm-07-14"
    title := "第 72 关 · 两次还原同一张位值表"
    upstreamTitle := some "1.2、1.6；拓展证明"
    intro := "同一个总数有两种标准摆法，每种摆法的散珠都少于十。用余数和商分别证明两堆散珠相等、两组盒数也相等。"
    conclusion := "两种摆法既不能在个位上不同，也不能在剩余盒数上不同。"
    prelude := classroom
    context := #["q a r b : Nat", "hr : r<10", "hb : b<10", "same : 10*q+r=10*a+b"]
    challenge := challenge% (q a r b : Nat) (hr : r<10) (hb : b<10) (same : 10*q+r=10*a+b) :
      r=b ∧ q=a := by
        constructor
        have h := congrArg (fun n : Nat => n%10) same
        simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hb] using h
        have h := congrArg (fun n : Nat => n/10) same
        simpa only [Nat.mul_add_div (by decide : 0<10), Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hb, Nat.add_zero] using h
    hints := #[hint "先拿两边同时除十取余；再同时除十取整商。两端各自都有不足十的条件。", correction "先拿两边同时除十取余；再同时除十取整商。两端各自都有不足十的条件。"]
  } #[
    fact "分开证明个位和其余各位",
    fact "先对两边取余数",
    fact "由不足十的余数还原个位",
    fact "再对两边取整商",
    fact "由整盒数还原前缀"
  ] (wrongMoves := #[{id := "other", label := "用总量的相等直接代替两份证明", code := "exact same"}])
  (previous := some "constructor\nexact hq\nexact hr")

def level15 : Level := withMoves {
    id := "pm-07-15"
    title := "第 73 关 · 任意自然数都能拆位"
    upstreamTitle := some "7.2；回访1.2"
    intro := "先前会从盒数与散珠读数。现在反过来，给任意 n，用商、余数把它写回 n。"
    conclusion := "左边部分是商，个位是余数。"
    prelude := classroom
    context := #["n : Nat"]
    challenge := challenge% (n : Nat) :
      10*(n/10)+n%10=n := by
        rw [Nat.add_comm]
        exact Nat.mod_add_div n 10
    hints := #[hint "除十的带余除法对每个自然数都给出一组商、余数。", correction "整商数的是盒，恢复总数时先乘十。"]
  } #[
    fact "交换整盒与散珠的顺序",
    fact "把余数和十倍商复原成总数"
  ] (wrongMoves := #[{id := "other", label := "把整商直接加到余数上", code := "have missedTen : n/10+n%10=n := by omega"}])

def level16 : Level := withMoves {
    id := "pm-07-16"
    title := "第 74 关 · 拆位为什么总会停"
    upstreamTitle := some "7.2；回访1.2"
    intro := "当 n 至少有两位，除十以后左边部分必须变小；证明这个条件。"
    conclusion := "反复取商得到严格递减的自然数；到一位数就可停止。所以每一个自然数都有有限的标准十进制写法。"
    prelude := classroom
    context := #["n : Nat", "h : 10≤n"]
    challenge := challenge% (n : Nat) (h : 10≤n) :
      n/10<n := by
        have hn : 0<n := by omega
        exact Nat.div_lt_self hn (by decide)
    hints := #[hint "若 n 至少为 10，它是正数。十比一大。", correction "解释停止需要严格变小；仅有“不变大”还可能永远停在原处。"]
  } #[
    fact "先说明还有正的数量",
    fact "按大于一的底数取商会缩小"
  ] (wrongMoves := #[{id := "other", label := "只使用非严格上界", code := "exact Nat.div_le_self n 10"}])

def level17 : Level := withMoves {
    id := "pm-07-17"
    title := "第 75 关 · 给短前缀接上一位"
    upstreamTitle := some "7.2；回访1.2"
    intro := "把两个同值的数串拆成个位和较短的前缀。假定同值的短前缀只有一种标准写法，请从整个数的值相等推出两串完全相同。这次从个位开始，逐位向左读。"
    conclusion := "归纳的一步有两份证据：商给出相同前缀，余数给出相同末位。两部分拼起来就得到相同的完整写法。"
    prelude := classroom
    context := #["u v : PMath.Digit", "us vs : List PMath.Digit", "same : PMath.value (u::us)=PMath.value (v::vs)", "shorter : PMath.value us=PMath.value vs → us=vs"]
    challenge := challenge% (u v : PMath.Digit) (us vs : List PMath.Digit) (same : PMath.value (u::us)=PMath.value (v::vs)) (shorter : PMath.value us=PMath.value vs → us=vs) :
      u::us=v::vs := by
        have hu : u=v := Fin.ext (by rw [← PMath.units u us, ← PMath.units v vs, same])
        have hv : PMath.value us=PMath.value vs := by rw [← PMath.tens u us, ← PMath.tens v vs, same]
        have hs : us=vs := shorter hv
        rw [hu, hs]
    hints := #[hint "把两个数各除以 10，余数就是各自的个位，商就是各自去掉个位以后的数。前缀的数值相等后才可以使用短前缀的唯一性。", correction "把两个数各除以 10，余数就是各自的个位，商就是各自去掉个位以后的数。前缀的数值相等后才可以使用短前缀的唯一性。"]
  } #[
    fact "两边取余，确定同一个末位",
    fact "两边取商，得到前缀的数值相等",
    fact "使用较短数串的唯一性",
    fact "把前缀和末位两张凭证拼起来"
  ] (wrongMoves := #[{id := "other", label := "只拿前缀相同就认定末位也相同", code := "exact shorter rfl"}])
  (previous := some "rw [hpref]\nrw [last]")

def level18 : Level := withMoves {
    id := "pm-07-18"
    title := "第 76 关 · 每个数确实有且只有一种写法"
    upstreamTitle := some "1.2、7.2；十进制挑战"
    intro := "学完商和余数，给任意自然数 n 做两件事：找一串标准数位，再比较所有同值的标准写法。"
    conclusion := "存在来自反复除十且商变小；唯一来自每轮取余、取商都得到相同结果。两条凭证都适用于任意长度。"
    prelude := classroom
    context := #["n : Nat"]
    challenge := challenge% (n : Nat) :
      ∃ a, PMath.standard a ∧ PMath.value a=n ∧ ∀ b, PMath.standard b → PMath.value b=n → b=a := by
        obtain ⟨a, good, reads⟩ := PMath.existsDigits n
        refine ⟨a, good, reads, ?_⟩
        intro b other same
        exact PMath.uniqueDigits b a other good (same.trans reads.symm)
    hints := #[hint "标准写法只允许 0 至 9 作数字，去掉多余前导零。计算时用空串表示零，显示为 0。", correction "空串内部表示零。一般自然数须由反复除十得到自己的数字串。"]
    studyQuestion := [("zh", "标准写法只允许 0 至 9 作数字，去掉多余前导零。计算时用空串表示零，显示为 0。")]
  } #[
    fact "取出反复除十得到的标准串",
    fact "选这串数字并交出标准性与读数记录",
    fact "让别人给出另一串标准写法",
    fact "用逐位唯一性把两串对齐"
  ] (wrongMoves := #[{id := "other", label := "给每个自然数都选空串", code := "refine ⟨[], trivial, rfl, ?_⟩"}])

private def concept7 : Reading where
  lang := "zh"
  title := "概念与例题 · 商与余数"
  body := "用正整数 d 分组，n＝dq＋r，且 0≤r<d。q 数满组，r 数零头。\n\n**例**　38÷5 先拿 7 组，余 3。写成 6 组余 8 虽然总数对了，余数仍够一组，还得调整。"

def level19 : Level := withMoves {
    id := "pm-07-19"
    title := "第 60A 关 · 余数有哪几种可能"
    upstreamTitle := some "7.2｜定义"
    intro := "每盒装 5 支笔。从 18 支再逐支加到 20 支。分别给起点和终点标余数。"
    conclusion := "除数为五时余数只有 0、1、2、3、4。"
    prelude := classroom
    challenge := challenge%  :
      ∃ before : Nat, (18=5*3+before ∧ before<5) ∧
      ∃ after : Nat, 20=5*4+after ∧ after<5 := by
        pm_step before : Nat where 18=5*3+before ∧ before<5 using 3
        pm_finish after : Nat where 20=5*4+after ∧ after<5 using 0
    hints := #[hint "装满新盒后余数回到零。", correction "装满新盒后余数回到零。"]
    readings := #[concept7]
  } #[
    pick "标起点的余量" "5" #[option "5", option "2", option "3"],
    pick "标满盒后的余量" "5" #[option "4", option "0", option "5"]
  ]

def level20 : Level := withMoves {
    id := "pm-07-20"
    title := "第 63A 关 · 试商过大怎样退一格"
    upstreamTitle := some "7.3｜例题"
    intro := "75 支笔每盒 8 支。先估十盒，数缺多少。改成合法满盒数后，还剩多少？"
    conclusion := "合法商的下一档刚好超过被除数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ over : Nat, (75+over=8*10) ∧
      ∃ rem : Nat, 75=8*9+rem ∧ rem<8 := by
        pm_step over : Nat where 75+over=8*10 using 5
        pm_finish rem : Nat where 75=8*9+rem ∧ rem<8 using 3
    hints := #[hint "试商过大时乘回去会超过原数。", correction "试商过大时乘回去会超过原数。"]
    readings := #[concept7]
  } #[
    pick "核对十盒" "3" #[option "8", option "5", option "3"],
    pick "把商下调一档" "5" #[option "3", option "5", option "11"]
  ]

def level21 : Level := withMoves {
    id := "pm-07-21"
    title := "第 68A 关 · 剩余物品与所需车辆"
    upstreamTitle := some "7.6｜应用"
    intro := "43 人每车限坐 8 人。先算能坐满几车，再算至少要几车才能让人人上车。"
    conclusion := "题目问满组数或需要的容量，取整方向可能不同。"
    prelude := classroom
    challenge := challenge%  :
      ∃ full : Nat, (8*full≤43 ∧ 43<8*(full+1)) ∧
      ∃ cars : Nat, 8*cars≥43 ∧ 8*(cars-1)<43 := by
        pm_step full : Nat where 8*full≤43 ∧ 43<8*(full+1) using 5
        pm_finish cars : Nat where 8*cars≥43 ∧ 8*(cars-1)<43 using 6
    hints := #[hint "有余数时还需要一辆车。", correction "有余数时还需要一辆车。"]
    readings := #[concept7]
  } #[
    pick "数满车" "6" #[option "5", option "6", option "4"],
    pick "配足车辆" "5" #[option "5", option "7", option "6"]
  ]

def level22 : Level := withMoves {
    id := "pm-07-22"
    title := "第 65A 关 · 验证长除的一行记录"
    upstreamTitle := some "7.4–7.5｜应用"
    intro := "读到前缀 37，除以 4 余 1。落下数字 2，先写新待分量，再求完整前缀 372 的商。"
    conclusion := "每一行都可以用除数乘商加余数复原。"
    prelude := classroom
    challenge := challenge%  :
      ∃ block : Nat, (block=10*(37%4)+2) ∧
      ∃ q : Nat, q=10*(37/4)+block/4 ∧ 4*q+block%4=372 := by
        pm_step block : Nat where block=10*(37%4)+2 using 12
        pm_finish q : Nat where q=10*(37/4)+block/4 ∧ 4*q+block%4=372 using 93
    hints := #[hint "原有商左移一位，待分量再补一个商位。", correction "原有商左移一位，待分量再补一个商位。"]
    readings := #[concept7]
  } #[
    pick "把新位接到余数" "3" #[option "3", option "372", option "12"],
    pick "把新商位接到旧商" "903" #[option "92", option "93", option "903"]
  ]

def level23 : Level := withMoves {
    id := "pm-07-23"
    title := "第 62A 关 · 商余的标准写法为何唯一"
    upstreamTitle := some "7.2｜定理"
    intro := "总数既记作六乘 q 加 r，又记作六乘 t 加 s。两次都已装尽，证明商和余数都相同。"
    conclusion := "限制余数小于除数排除了挪走一整袋的第二种写法。"
    prelude := classroom
    context := #["q r t s : Nat", "hr : r<6", "hs : s<6", "eq : 6*q+r=6*t+s"]
    challenge := challenge% (q r t s : Nat) (hr : r<6) (hs : s<6) (eq : 6*q+r=6*t+s) :
      q=t ∧ r=s := by
        have bags : q=t := by omega
        exact ⟨bags,by omega⟩
    hints := #[hint "先比较除六的商，再比较除六的余数。", correction "先比较除六的商，再比较除六的余数。"]
    readings := #[concept7]
  } #[
    fact "先确定满袋数",
    fact "再从同一总量消去相同满袋"
  ] (wrongMoves := #[{id := "other", label := "余数即使不小于六也总能唯一", code := "have bad : 6*1+6≠6*2+0 := by decide"}])

def level24 : Level := withMoves {
    id := "pm-07-24"
    title := "第 67A 关 · 商中间写零有数学条件"
    upstreamTitle := some "7.3、7.6｜性质"
    intro := "落下一位后，新的待分量 n 仍小于 d，且 d 为正。证明这一位商是零，而待分量全部留作余数。"
    conclusion := "写零既保存位值，也保留下一轮所需的余数。"
    prelude := classroom
    context := #["n d : Nat", "small : n<d"]
    challenge := challenge% (n d : Nat) (small : n<d) :
      n/d=0 ∧ n%d=n := by
        constructor
        exact Nat.div_eq_of_lt small
        exact Nat.mod_eq_of_lt small
    hints := #[hint "用商和余数各自的定义。", correction "用商和余数各自的定义。"]
    readings := #[concept7]
  } #[
    fact "分别检查商和余数",
    fact "不足一组时取整商",
    fact "原量全部留在余数里"
  ] (wrongMoves := #[{id := "other", label := "不足一组就把余数也归零", code := "have bad : 3%7=0 := by decide"}])

def world : World where
  id := "pm-07"
  title := "第7章　长除法"
  group := "自然数"
  description := "§7.1–7.6。找未知因数，留合法余数，逐位试商。"
  prerequisites := #["pm-06"]
  levels := #[
    level01, level02, level19, level03, level04, level23, level05,
    level20, level06, level07, level22, level08, level09, level24,
    level10, level21, level11, level12, level13, level14, level15,
    level16, level17, level18
  ]

end PrimaryMath.C07
