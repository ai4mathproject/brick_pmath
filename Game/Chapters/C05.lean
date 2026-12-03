import Game.Support

/-! 第5章　减法 · §5.1–5.6。从找缺项到退位、数轴距离和补偿。 -/

namespace PrimaryMath.C05
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-05-1"
    title := "第 43 关 · 从二十八补到六十三"
    upstreamTitle := some "5.1"
    intro := "□＋28＝63，缺的数是几？"
    conclusion := "减法找出加法中缺少的一项。"
    prelude := classroom
    challenge := challenge% :
      ∃ toThirty : Nat, (28+toThirty=30) ∧
      ∃ missing : Nat, missing=toThirty+(63-30) ∧ 28+missing=63 := by
        pm_step toThirty : Nat where 28+toThirty=30 using 2
        pm_finish missing : Nat where missing=toThirty+(63-30) ∧ 28+missing=63 using 35
    hints := #[hint "从 28 先走到 30，再到 63。", correction "从 28 先走到 30，再到 63。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "减法可以表示拿走，也可以找差多少。求 12－8，可以沿数轴从 8 走到 12。退位只改摆法；真正拿走的是题中要减的量。"}
    ]
  } #[
    pick "先走到最近的整十" "8" #[option "8", option "3", option "2"],
    pick "把两段合成缺项" "33" #[option "37", option "35", option "33"]
  ]
  (previous := some "refine ⟨35, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-05-2"
    title := "第 44 关 · 量一段数轴距离"
    upstreamTitle := some "5.4"
    intro := "数轴上从 198 走到 253，共走多少？"
    conclusion := "两点间的距离等于大数减小数。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat, (198+first=200) ∧
      ∃ distance : Nat, distance=first+(253-200) ∧ 198+distance=253 := by
        pm_step first : Nat where 198+first=200 using 2
        pm_finish distance : Nat where distance=first+(253-200) ∧ 198+distance=253 using first+(253-200)
    hints := #[hint "分别数到 200、250、253。", correction "分别数到 200、250、253。"]
  } #[
    pick "先跨过二百" "8" #[option "12", option "2", option "8"],
    pick "接上余下的路程" "253-200" #[option "first+(253-200)" "合并过二百前后的两段", option "253-200" "只取第二段", option "253-198-first" "再扣一次第一段"]
  ]
  (previous := some "refine ⟨55, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-05-3"
    title := "第 45 关 · 退位为什么可以"
    upstreamTitle := some "5.2–5.3"
    intro := "原来有 t＋1 个十，另有 u 个一。打开一盒，让它们写成 t 个十和 u＋10 个一。"
    conclusion := "这是同一个数的两种摆法，实际减法还没开始。"
    prelude := classroom
    context := #["t u : Nat"]
    challenge := challenge% (t u : Nat) :
      10*(t+1)+u=10*t+(u+10) := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
    hints := #[hint "先展开多出的一捆，再把加数重排。", correction "在从十位移走一盒的同时，个位获得十颗。"]
  } #[
    fact "打开一盒",
    fact "重排散珠"
  ] (wrongMoves := #[{id := "other", label := "开盒时只拿出一颗", code := "have low : 10*(t+1)+u=10*t+(u+1) := by omega"}])

def level04 : Level := withMoves {
    id := "pm-05-4"
    title := "第 46 关 · 跨空十位拆一百"
    upstreamTitle := some "5.2–5.3"
    intro := "302－178，跨过空十位借位后，答案是多少？"
    conclusion := "拆位保留原数；124＋178＝302。"
    prelude := classroom
    challenge := challenge% :
      ∃ tens : Nat, (200+10*tens+12=302) ∧
      ∃ value : Nat, value=100*(2-1)+10*(tens-7)+(12-8) ∧ value+178=302 := by
        pm_step tens : Nat where 200+10*tens+12=302 using 9
        pm_finish value : Nat where value=100*(2-1)+10*(tens-7)+(12-8) ∧ value+178=302 using 100*(2-1)+10*(tens-7)+(12-8)
    hints := #[hint "三个百改写为两个百、九个十、十二个一。", correction "把一个百换成十个十，再把其中一个十送给个位。十位实际留下九个十。"]
    readings := #[
      {lang := "zh", title := "在图上试一试", body := "```\n  百 十 个\n   3 0 2\n − 1 7 8\n ───────\n```"}
    ]
  } #[
    pick "拆给个位后数还剩的十" "10" #[option "10", option "0", option "9"],
    pick "逐栏减并把减数加回" "100*(2-1)+10*(10-7)+(12-8)" #[option "100*(3-1)+10*(tens-7)+(12-8)" "百位仍按三百起算", option "100*(2-1)+10*(tens-7)+(12-8)" "按拆完后的三栏减", option "100*(2-1)+10*(10-7)+(12-8)" "十捆不扣给个位的一捆"]
  ]
  (previous := some "refine ⟨124, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-05-5"
    title := "第 47 关 · 为什么零十位也能借"
    upstreamTitle := some "5.2–5.3"
    intro := "百位至少有一百，从一百换出九个十和十个一。请验证剩下的表示仍是原数。"
    conclusion := "跨零退位分两次换单位，十位留下九个十。"
    prelude := classroom
    context := #["h u : Nat"]
    challenge := challenge% (h u : Nat) :
      100*(h+1)+u=100*h+90+(10+u) := by
        rw [Nat.mul_add, Nat.mul_one]
        rw [Nat.add_assoc (100*h) 90, ← Nat.add_assoc 90 10 u, Nat.add_assoc]
    hints := #[hint "一个百等于 90＋10。", correction "分给个位的那捆已经用掉了，十位只留下九捆。"]
  } #[
    fact "把新增的百拆开",
    fact "把九个十与给个位的一个十先归在一起"
  ] (wrongMoves := #[{id := "other", label := "百位打开后给十位留下十捆又给个位十颗", code := "have repeatCount : 100*(h+1)+u=100*h+100+10+u := by omega"}])
  (previous := some "rw [Nat.mul_add, Nat.mul_one]\nomega")

def level06 : Level := withMoves {
    id := "pm-05-6"
    title := "第 48 关 · 借给个位后还剩几个十"
    upstreamTitle := some "5.3"
    intro := "学生把 402－167 的十位写成 4，因为“借来 10 个十”。正确的十位数字是几？"
    conclusion := "十位剩 9 个十，减去 6 个十得 3。"
    prelude := classroom
    challenge := challenge% :
      ∃ tens : Nat, (300+10*tens+12=402) ∧
      ∃ digit : Nat, digit+6=tens ∧ digit=(402-167)/10%10 := by
        pm_step tens : Nat where 300+10*tens+12=402 using 9
        pm_finish digit : Nat where digit+6=tens ∧ digit=(402-167)/10%10 using 3
    hints := #[hint "十个十已送出一个十给个位。", correction "十个十已送出一个十给个位。"]
  } #[
    pick "检查送出一捆后的十位" "10" #[option "9", option "10", option "0"],
    pick "修正结果的十位" "4" #[option "4", option "0", option "3"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-05-7"
    title := "第 49 关 · 借一串九巧算"
    upstreamTitle := some "5.5"
    intro := "用 999 算 1004－758。先算 999－758，再补几？"
    conclusion := "241＋5＝246；一串 9 便于逐位减。"
    prelude := classroom
    challenge := challenge% :
      ∃ extra : Nat, (999+extra=1004) ∧
      ∃ part : Nat, (758+part=999) ∧
      ∃ result : Nat, result=part+extra ∧ result+758=1004 := by
        pm_step extra : Nat where 999+extra=1004 using 5
        pm_step part : Nat where 758+part=999 using 241
        pm_finish result : Nat where result=part+extra ∧ result+758=1004 using part+extra
    hints := #[hint "把 1004 写成 999 加一小段。", correction "把 1004 写成 999 加一小段。"]
  } #[
    pick "把被减数拆成九百九十九加几" "4" #[option "4", option "1", option "5"],
    pick "在一串九上做逐位减法" "251" #[option "246", option "241", option "251"],
    pick "把暂放的小段加回" "part-extra" #[option "part+extra" "把暂留的五颗补回", option "part-extra" "从九百九十九的差再扣五", option "part" "丢下暂留的一小段"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level08 : Level := withMoves {
    id := "pm-05-8"
    title := "第 50 关 · 同时移动两个端点"
    upstreamTitle := some "5.6"
    intro := "83－47，把两数都加 3 后再减，得多少？末了把具体的三个数换成任意端点和同一段平移距离，说明两点的差为何不变。"
    conclusion := "86－50 的距离与原来相同。"
    prelude := classroom
    challenge := challenge% :
      ∃ shift : Nat, (47+shift=50) ∧
      ∃ result : Nat, (50+result=83+shift ∧ 47+result=83) ∧
      (∀ a b shift : Nat, (a+shift)-(b+shift)=a-b) := by
        pm_step shift : Nat where 47+shift=50 using 3
        pm_step result : Nat where 50+result=83+shift ∧ 47+result=83 using 36
        intro a b shift
        exact Nat.add_sub_add_right a shift b
    hints := #[hint "在数轴上把两个端点向右平移。", correction "在数轴上把两个端点向右平移。"]
  } #[
    pick "把减数移到最近整十" "7" #[option "0", option "3", option "7"],
    pick "等距平移后读出差" "33" #[option "36", option "33", option "39"],
    fact "给端点和平移量命名",
    fact "同时移走两端多出来的那一段"
  ]
  (previous := some "refine ⟨36, ?_⟩\ndecide +kernel")

def level09 : Level := withMoves {
    id := "pm-05-9"
    title := "第 51 关 · 用加法验退位"
    upstreamTitle := some "5.1、5.6"
    intro := "算出答案 x，已知把减数 b 加回去便是 a。证明 x 就是 a－b。"
    conclusion := "加回减数恢复被减数，独立检验竖式答案。"
    prelude := classroom
    context := #["a b x : Nat", "h : x+b=a"]
    challenge := challenge% (a b x : Nat) (h : x+b=a) :
      a-b=x := by
        rw [← h]
        exact Nat.add_sub_cancel x b
    hints := #[hint "将 a 换成验算得到的和。", correction "先辨认哪个是被减数。加回去应恢复 a。"]
  } #[
    fact "用验算式替换被减数",
    fact "撤销刚加上的数"
  ] (wrongMoves := #[{id := "other", label := "用相反方向的差作答案", code := "have reverse : b-a=x := by omega"}])

private def concept5 : Reading where
  lang := "zh"
  title := "概念与例题 · 缺加数与退位"
  body := "a−b 是补在 b 上能得到 a 的量。在自然数中要求 b 不超过 a。退位时被减数的总量保持不变。\n\n**例**　算 50−17，先把 50 写作四个十和十个一，减完余 33。把 17 加回 33，正好恢复 50。"

def level10 : Level := withMoves {
    id := "pm-05-10"
    title := "第 44A 关 · 相邻两天的里程表"
    upstreamTitle := some "5.1、5.4｜例题"
    intro := "里程表从 989 变为 1021。先补到 1000，再接上余下里程。"
    conclusion := "差可以视为把两点接起来所需的长度。"
    prelude := classroom
    challenge := challenge%  :
      ∃ step : Nat, (989+step=1000) ∧
      ∃ total : Nat, total=step+(1021-1000) ∧ 989+total=1021 := by
        pm_step step : Nat where 989+step=1000 using 11
        pm_finish total : Nat where total=step+(1021-1000) ∧ 989+total=1021 using 32
    hints := #[hint "用分段路程处理跨千。", correction "用分段路程处理跨千。"]
    readings := #[concept5]
  } #[
    pick "到整千的路" "21" #[option "21", option "9", option "11"],
    pick "合并两段" "30" #[option "42", option "32", option "30"]
  ]

def level11 : Level := withMoves {
    id := "pm-05-11"
    title := "第 48A 关 · 能把两个减数对调吗"
    upstreamTitle := some "5.6｜反例"
    intro := "先比较 42 减 15 的余量，再检查 15 能否拿走 42 而仍有自然数余量。"
    conclusion := "在非负数量中，取走之前要先检查够不够。"
    prelude := classroom
    challenge := challenge%  :
      ∃ leftover : Nat, (15+leftover=42) ∧
      ∃ shortage : Nat, 15+shortage=42 ∧ shortage>0 := by
        pm_step leftover : Nat where 15+leftover=42 using 27
        pm_finish shortage : Nat where 15+shortage=42 ∧ shortage>0 using 27
    hints := #[hint "加回去要能恢复被减数。", correction "加回去要能恢复被减数。"]
    readings := #[concept5]
  } #[
    pick "计算可以执行的方向" "57" #[option "37", option "27", option "57"],
    pick "量反向操作还缺多少" "0" #[option "27", option "0", option "15"]
  ]

def level12 : Level := withMoves {
    id := "pm-05-12"
    title := "第 50A 关 · 凑整减数应补还是扣"
    upstreamTitle := some "5.5–5.6｜应用"
    intro := "用 100 代替 98 计算 354－98。先得临时结果，再判断怎样补偿。"
    conclusion := "减数增加的量要在结果上加回。"
    prelude := classroom
    challenge := challenge%  :
      ∃ temporary : Nat, (temporary+100=354) ∧
      ∃ result : Nat, result=temporary+2 ∧ result+98=354 := by
        pm_step temporary : Nat where temporary+100=354 using 254
        pm_finish result : Nat where result=temporary+2 ∧ result+98=354 using 256
    hints := #[hint "临时多减了两件。", correction "临时多减了两件。"]
    readings := #[concept5]
  } #[
    pick "先减整百" "256" #[option "254", option "256", option "264"],
    pick "补偿临时操作" "252" #[option "252", option "254", option "256"]
  ]

def level13 : Level := withMoves {
    id := "pm-05-13"
    title := "第 49A 关 · 补偿减去的整十"
    upstreamTitle := some "5.5–5.6｜定理"
    intro := "原来要从 a 减去 b。若先减去更大的 b＋c，证明再补回 c 得到原差。"
    conclusion := "临时多减的量应加回。"
    prelude := classroom
    context := #["a b c : Nat", "fits : b+c≤a"]
    challenge := challenge% (a b c : Nat) (fits : b+c≤a) :
      (a-(b+c))+c=a-b := by
        have back := Nat.sub_add_cancel fits
        omega
    hints := #[hint "先确认原数够减 b＋c。用缺加数的定义拼回来。", correction "先确认原数够减 b＋c。用缺加数的定义拼回来。"]
    readings := #[concept5]
  } #[
    fact "先将临时的差与总减数量拼回原数",
    fact "用同一个总量核对两种减法"
  ] (wrongMoves := #[{id := "other", label := "多减后再扣同一段", code := "have bad : (30-(10+2))-2=30-10 := by decide"}])

def world : World where
  id := "pm-05"
  title := "第5章　减法"
  group := "自然数"
  description := "§5.1–5.6。从找缺项到退位、数轴距离和补偿。"
  prerequisites := #["pm-04"]
  levels := #[
    level01, level02, level10, level03, level04, level05, level06,
    level11, level07, level13, level08, level12, level09
  ]

end PrimaryMath.C05
