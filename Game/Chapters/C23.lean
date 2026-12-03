import Game.Support

/-! 第23章　建模应用题 · 原书第23章；拓展鸡兔同笼。先列清量和单位，再检查得到的数是否可行。 -/

namespace PrimaryMath.C23
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-23-1"
    title := "第 146 关 · 往返速度怎样平均"
    upstreamTitle := some "23"
    intro := "去程和回程各 12 千米，速度分别为每小时 4 和 6 千米。全程平均每小时几千米？"
    conclusion := "24÷(3＋2)＝4.8。"
    prelude := classroom
    challenge := challenge% :
      ∃ outTime : Rat, (4*outTime=12) ∧
      ∃ backTime : Rat, (6*backTime=12) ∧
      ∃ avg : Rat, avg*(outTime+backTime)=24 := by
        pm_step outTime : Rat where 4*outTime=12 using 3
        pm_step backTime : Rat where 6*backTime=12 using 2
        pm_finish avg : Rat where avg*(outTime+backTime)=24 using 24/(outTime+backTime)
    hints := #[hint "总路程除以总时间；两段的时间不同。", correction "总路程除以总时间；两段的时间不同。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "先画一行记录“总量、每份的量、份数”或“路程、速度、时间”。在替换题中，先找一次替换后仍保持不变的量，再数另一种量改变多少。"}
    ]
  } #[
    pick "算去程所用时间" "4" #[option "2", option "3", option "4"],
    pick "算回程所用时间" "3" #[option "2", option "3", option "6"],
    pick "用总路程除以总时间" "(4+6)/2" #[option "(4+6)/2" "直接平均两个速度", option "24/outTime" "只用去程时间", option "24/(outTime+backTime)" "总距离除以两段用时之和"]
  ]
  (previous := some "refine ⟨4.8, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-23-2"
    title := "第 147 关 · 建立全鸡的起点"
    upstreamTitle := some "游戏拓展"
    intro := "笼中有 8 个头，假如全是鸡，会有几条腿？"
    conclusion := "先造一个满足头数条件的起点。"
    prelude := classroom
    challenge := challenge% :
      ∃ heads : Nat, (heads=8+0) ∧
      ∃ legs : Nat, legs=2*heads := by
        pm_step heads : Nat where heads=8+0 using 8
        pm_finish legs : Nat where legs=2*heads using 16
    hints := #[hint "每只鸡有两条腿。", correction "每只鸡有两条腿。"]
  } #[
    pick "先固定头数、把兔数设为零" "16" #[option "8", option "16", option "0"],
    pick "每只鸡配一双腿" "8" #[option "8", option "32", option "16"]
  ]
  (previous := some "refine ⟨16, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-23-3"
    title := "第 148 关 · 换一只兔改变什么"
    upstreamTitle := some "游戏拓展"
    intro := "把一只鸡换成兔，头数不变，腿增加几条？"
    conclusion := "每换一次，腿数沿数轴走两格。"
    prelude := classroom
    challenge := challenge% :
      ∃ newHeads : Nat, (newHeads=7+1 ∧ newHeads=8) ∧
      ∃ extra : Nat, 2*8+extra=2*7+4*1 := by
        pm_step newHeads : Nat where newHeads=7+1 ∧ newHeads=8 using 8
        pm_finish extra : Nat where 2*8+extra=2*7+4*1 using 2
    hints := #[hint "比较一只兔和一只鸡。", correction "比较一只兔和一只鸡。"]
  } #[
    pick "数替换后的头" "9" #[option "9", option "7", option "8"],
    pick "从新旧腿数中找增量" "4" #[option "0", option "2", option "4"]
  ]
  (previous := some "refine ⟨2, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-23-4"
    title := "第 149 关 · 从额外的腿数反求兔"
    upstreamTitle := some "游戏拓展"
    intro := "8 个头 22 条腿，有几只兔？"
    conclusion := "3 兔 5 鸡；3＋5＝8，12＋10＝22。"
    prelude := classroom
    challenge := challenge% :
      ∃ extra : Nat, (2*8+extra=22) ∧
      ∃ rabbits : Nat, (2*rabbits=extra) ∧
      ∃ chickens : Nat, chickens+rabbits=8 ∧ 2*chickens+4*rabbits=22 := by
        pm_step extra : Nat where 2*8+extra=22 using 6
        pm_step rabbits : Nat where 2*rabbits=extra using extra/2
        pm_finish chickens : Nat where chickens+rabbits=8 ∧ 2*chickens+4*rabbits=22 using 5
    hints := #[hint "从 16 走到 22，每次走两格。", correction "每换一只兔是多两条腿，兔子原本就占了一个头。把兔数和鸡数相加，再核对总腿数。"]
  } #[
    pick "先扣掉每个头共有的两条腿" "22" #[option "14", option "6", option "22"],
    pick "用每次替换的增量还原兔数" "extra/4" #[option "extra/2" "额外腿数除以每次增加的两条", option "extra/4" "只按兔子的全部腿数来分", option "22/2" "用总腿数来分"],
    pick "补上鸡数并检验两个条件" "3" #[option "3", option "8", option "5"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-23-5"
    title := "第 150 关 · 判断哪些腿数不可能"
    upstreamTitle := some "游戏拓展"
    intro := "还用 8 个头。21 和 24 条腿中哪个不可能？"
    conclusion := "整数只数使腿数必为偶数；在范围内也可能无解。"
    prelude := classroom
    challenge := challenge% :
      ∃ bad : Nat, ((bad=21 ∨ bad=24) ∧ bad%2=1) ∧
      ∃ remaining : Nat, 2*8+remaining=bad ∧ remaining%2≠0 ∧
        ∀ rabbits : Fin 9, 2*(8-rabbits.val)+4*rabbits.val≠bad := by
        pm_step bad : Nat where (bad=21 ∨ bad=24) ∧ bad%2=1 using 21
        pm_finish remaining : Nat where 2*8+remaining=bad ∧ remaining%2≠0 ∧ ∀ rabbits : Fin 9, 2*(8-rabbits.val)+4*rabbits.val≠bad using 5
    hints := #[hint "从 16 出发不断加 2。", correction "兔数只能取 0 到 8 的整数。试着从十六条腿一次多加两条，检查哪一项始终到不了。"]
  } #[
    pick "挑无法成对的腿数" "24" #[option "21", option "24", option "22"],
    pick "检查从全鸡起点能否走到它" "4" #[option "4", option "8", option "5"]
  ]
  (previous := some "refine ⟨21, ?_⟩\ndecide +kernel")

def level06 : Level := withMoves {
    id := "pm-23-6"
    title := "第 151 关 · 找到桌子题中不变的量"
    upstreamTitle := some "游戏拓展"
    intro := "七张桌，每张有 4 或 6 个座位，合计 36 个。六人桌有几张？"
    conclusion := "4×6＋3×4＝36，且 4＋3＝7。"
    prelude := classroom
    challenge := challenge% :
      ∃ start : Nat, (start=7*4) ∧
      ∃ six : Nat, (start+(6-4)*six=36 ∧ six≤7) ∧
      ∃ four : Nat, four+six=7 ∧ 4*four+6*six=36 := by
        pm_step start : Nat where start=7*4 using 28
        pm_step six : Nat where start+(6-4)*six=36 ∧ six≤7 using (36-start)/(6-4)
        pm_finish four : Nat where four+six=7 ∧ 4*four+6*six=36 using 3
    hints := #[hint "先全摆四人桌，再逐张替换。", correction "先全摆四人桌，再逐张替换。"]
  } #[
    pick "先为七桌各安四个座位" "7" #[option "7", option "36", option "28"],
    pick "数改成六人桌的次数" "(36-start)/6" #[option "36/6" "把所有桌都当六人桌", option "(36-start)/(6-4)" "座位差除以替换一桌的增量", option "(36-start)/6" "座位差除以六人桌的座数"],
    pick "用座位和桌数一起验算" "4" #[option "3", option "4", option "7"]
  ]
  (previous := some "refine ⟨4, ?_⟩\ndecide +kernel")

def level07 : Level := withMoves {
    id := "pm-23-7"
    title := "第 152 关 · 速度增加时用时怎样变"
    upstreamTitle := some "23"
    intro := "列车提速到原来的 4/3，同路程用时减为原来时间的几分之几？"
    conclusion := "因此节约四分之一的时间。"
    prelude := classroom
    challenge := challenge% :
      ∃ speed : Rat, (speed=1+1/3) ∧
      ∃ time : Rat, speed*time=1 := by
        pm_step speed : Rat where speed=1+1/3 using 4/3
        pm_finish time : Rat where speed*time=1 using 1/speed
    hints := #[hint "距离不变，速度和用时的乘积不变。", correction "距离不变，速度和用时的乘积不变。"]
  } #[
    pick "写新速度对旧速度的倍率" "1/3" #[option "3/4", option "4/3", option "1/3"],
    pick "保持路程不动，求用时倍率" "speed" #[option "1/speed" "相同路程使用倒数倍率的时间", option "speed" "时间与速度同时放大", option "1/3" "把提速的部分当新时间"]
  ]
  (previous := some "refine ⟨3/4, ?_⟩\ndecide +kernel")

def level08 : Level := withMoves {
    id := "pm-23-8"
    title := "第 153 关 · 晒水果时谁没有减少"
    upstreamTitle := some "23"
    intro := "一批水果重 100 千克，其中 90% 是水。晒到水占 80% 后，共重几千克？"
    conclusion := "新重量的五分之一是干物质，故新重量为 50 千克。"
    prelude := classroom
    challenge := challenge% :
      ∃ dry : Rat, (dry=100*(1-90/100)) ∧
      ∃ mass : Rat, mass*(1-80/100)=dry := by
        pm_step dry : Rat where dry=100*(1-90/100) using 10
        pm_finish mass : Rat where mass*(1-80/100)=dry using dry/(1-80/100)
    hints := #[hint "干物质的 10 千克保持不变。", correction "干物质的 10 千克保持不变。"]
  } #[
    pick "留下不随蒸发改变的干物质" "90" #[option "10", option "90", option "20"],
    pick "用新的干物质比例求总质量" "dry/(80/100)" #[option "dry/(80/100)" "把水的比例作分母", option "100*(80/100)" "把原重量直接乘新水分比", option "dry/(1-80/100)" "用未变的干物质除以新干物质比例"]
  ]
  (previous := some "refine ⟨50, ?_⟩\ndecide +kernel")

def level09 : Level := withMoves {
    id := "pm-23-9"
    title := "第 154 关 · 搅匀的一勺是什么成分"
    upstreamTitle := some "23"
    intro := "两杯各 10 勺水和汁。先从水杯舀 1 勺到汁杯搅匀，再舀 1 勺混合物回去。汁杯留下几勺水？"
    conclusion := "留下的水等于进水杯的汁，两杯都恢复了原体积。"
    prelude := classroom
    challenge := challenge% :
      ∃ returned : Rat, (11*returned=1) ∧
      ∃ stillThere : Rat, stillThere+returned=1 := by
        pm_step returned : Rat where 11*returned=1 using 1/11
        pm_finish stillThere : Rat where stillThere+returned=1 using 10/11
    hints := #[hint "第二次舀回的那勺中，水占 1/11。", correction "第二次舀回的那勺中，水占 1/11。"]
  } #[
    pick "计算舀回的一勺中含多少勺水" "1/10" #[option "1/10", option "10/11", option "1/11"],
    pick "从最初倒入的一勺水扣回舀回量" "9/10" #[option "1/11", option "10/11", option "9/10"]
  ]
  (previous := some "refine ⟨10/11, ?_⟩\ndecide +kernel")

def level10 : Level := withMoves {
    id := "pm-23-10"
    title := "第 155 关 · 从全兔的另一端开算"
    upstreamTitle := some "游戏拓展"
    intro := "在 8 头 22 腿题中，改从全是兔开始。需要将几只兔换成鸡？"
    conclusion := "两种起点得到同一解；x＋y＝8 和 2x＋4y＝22 同时成立。"
    prelude := classroom
    challenge := challenge% :
      ∃ excess : Nat, (22+excess=4*8) ∧
      ∃ swaps : Nat, swaps*(4-2)=excess ∧ 2*swaps+4*(8-swaps)=22 := by
        pm_step excess : Nat where 22+excess=4*8 using 10
        pm_finish swaps : Nat where swaps*(4-2)=excess ∧ 2*swaps+4*(8-swaps)=22 using 5
    hints := #[hint "先算 32 比 22 多几，每换一次少 2。", correction "先算 32 比 22 多几，每换一次少 2。"]
  } #[
    pick "算全兔比目标多的腿" "6" #[option "32", option "10", option "6"],
    pick "用兔换鸡直到两条件同时成立" "3" #[option "5", option "3", option "10"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level11 : Level := withMethods (withMoves {
    id := "pm-23-11"
    title := "第 156 关 · 为什么兔数是唯一的"
    upstreamTitle := some "拓展鸡兔同笼"
    intro := "两种安排各有鸡和兔，都满足 8 个头、22 条腿。通过消去每个头自带的两条腿，证明兔数不可能不同。"
    conclusion := "两次都余 6 条额外的腿，每兔贡献 2 条。因而兔数相同，鸡数也随之确定。"
    prelude := classroom
    context := #["c r d s : Nat", "h : c+r=8", "p : 2*c+4*r=22", "k : d+s=8", "q : 2*d+4*s=22"]
    challenge := challenge% (c r d s : Nat) (h : c+r=8) (p : 2*c+4*r=22) (k : d+s=8) (q : 2*d+4*s=22) :
      r=s := by
        have hr : 2*r=6 := by omega
        have hs : 2*s=6 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (hr.trans hs.symm)
    hints := #[hint "先对每种安排算“腿数减去两倍头数”。", correction "先扣去每个头共有的两条腿，才能数兔子带来的额外两条。"]
  } #[
    fact "第一次去掉每头两条腿",
    fact "第二次也去掉每头两条腿",
    fact "用相等的额外腿数得到相同兔数"
  ] (wrongMoves := #[{id := "other", label := "把所有腿直接除以四算兔数", code := "have rabbits : r=22/4 := by omega"}])) "分别求兔数" "每次都先求多出的六条腿，再比较两份兔数。" #[
    {
      name := "只比较两种安排"
      tip := "不必求兔数是几。若总头数相同，兔数不同会使腿数不同。"
      steps := #[
        ("把两份头数记录直接相接", "have equalHeads := h.trans k.symm"),
        ("把两份腿数记录也相接", "have equalLegs := p.trans q.symm"),
        ("假设两份兔数不同", "apply Classical.byContradiction; intro different"),
        ("固定头数后，兔数不同必会改变腿数", "have mustChange : 2*c+4*r≠2*d+4*s := by clear h p k q equalLegs; omega"),
        ("与已知腿数相同相冲突", "exact mustChange equalLegs")
      ]
    }
  ]

private def concept23 : Reading where
  lang := "zh"
  title := "概念与例题 · 两条条件与保持量"
  body := "建模时先列每个未知量，再问哪些关系必须一起成立。一次替换可以保持一个总数，同时改变另一个总数。\n\n**例**　若有 4 个头，从全鸡到一只兔，其余仍是鸡。头数保持 4，腿由 8 增至 10，所以每多一兔可追踪两条腿。"

def level12 : Level := withMoves {
    id := "pm-23-12"
    title := "第 146A 关 · 何时可以直接平均速度"
    upstreamTitle := some "23｜反例"
    intro := "去回各花 2 小时，速度分别为 3、9 千米每小时。先求总路程，再判断这一次简单平均是否成立。"
    conclusion := "平均速度总可用总路程除以总时间求出。"
    prelude := classroom
    challenge := challenge%  :
      ∃ dist : Nat, (dist=2*3+2*9) ∧
      ∃ avg : Rat, avg*4=dist ∧ avg=(3+9)/2 := by
        pm_step dist : Nat where dist=2*3+2*9 using 24
        pm_finish avg : Rat where avg*4=dist ∧ avg=(3+9)/2 using 6
    hints := #[hint "两段时间相等时，两段速度获得相同权重。", correction "两段时间相等时，两段速度获得相同权重。"]
    readings := #[concept23]
  } #[
    pick "合并两段路程" "12" #[option "24", option "12", option "18"],
    pick "验证简单平均" "12" #[option "12", option "4.5", option "6"]
  ]

def level13 : Level := withMoves {
    id := "pm-23-13"
    title := "第 150A 关 · 腿数的上界与下界"
    upstreamTitle := some "23；拓展整数方程｜定义"
    intro := "给定 5 个头，列出鸡兔腿数的两个端点，再用它检验 22 条腿。"
    conclusion := "先用范围筛选，再检查余数。"
    prelude := classroom
    challenge := challenge%  :
      ∃ low : Nat, (low=5*2) ∧
      ∃ high : Nat, high=5*4 ∧ high<22 := by
        pm_step low : Nat where low=5*2 using 10
        pm_finish high : Nat where high=5*4 ∧ high<22 using 20
    hints := #[hint "最低端全是鸡，最高端全是兔。", correction "最低端全是鸡，最高端全是兔。"]
    readings := #[concept23]
  } #[
    pick "找下界" "5" #[option "5", option "20", option "10"],
    pick "找上界并排除越界数据" "22" #[option "10", option "20", option "22"]
  ]

def level14 : Level := withMoves {
    id := "pm-23-14"
    title := "第 152A 关 · 单价差替代腿数差"
    upstreamTitle := some "23；拓展整数方程｜应用"
    intro := "电影票两种，5 元或 8 元，共 9 张花 60 元。先画全买便宜票的情形，再算贵票张数。"
    conclusion := "固定张数时，价格差就是方程里每次变化的单位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ baseline : Nat, (baseline=9*5) ∧
      ∃ costly : Nat, costly≤9 ∧ baseline+3*costly=60 := by
        pm_step baseline : Nat where baseline=9*5 using 45
        pm_finish costly : Nat where costly≤9 ∧ baseline+3*costly=60 using 5
    hints := #[hint "每一次替换会让总价增加三元。", correction "每一次替换会让总价增加三元。"]
    readings := #[concept23]
  } #[
    pick "建立最低总价" "40" #[option "72", option "45", option "40"],
    pick "用替换次数确定贵票数" "3" #[option "5", option "3", option "6"]
  ]

def level15 : Level := withMoves {
    id := "pm-23-15"
    title := "第 148A 关 · 头数和腿数只核一项够吗"
    upstreamTitle := some "23；拓展整数方程｜反例"
    intro := "“6 只鸡、2 只兔”与“5 只鸡、3 只兔”都有八个头。先给第一组数腿，再判断哪组满足 22 条腿。"
    conclusion := "一个方程的解还要通过另一个方程的检查。"
    prelude := classroom
    challenge := challenge%  :
      ∃ legs : Nat, (legs=6*2+2*4) ∧
      ∃ rabbits : Nat, rabbits≤8 ∧ 2*(8-rabbits)+4*rabbits=22 := by
        pm_step legs : Nat where legs=6*2+2*4 using 20
        pm_finish rabbits : Nat where rabbits≤8 ∧ 2*(8-rabbits)+4*rabbits=22 using 3
    hints := #[hint "两个条件缺一不可。", correction "两个条件缺一不可。"]
    readings := #[concept23]
  } #[
    pick "核第一组腿数" "22" #[option "20", option "22", option "16"],
    pick "在相同头数下调整兔数" "2" #[option "2", option "4", option "3"]
  ]

def level16 : Level := withMoves {
    id := "pm-23-16"
    title := "第 151A 关 · 任意头数下的额外两条腿"
    upstreamTitle := some "23；拓展整数方程｜定理"
    intro := "有 c 只鸡、r 只兔。先给每个头配两条腿，再把兔子缺的两条补回，证明这样恰好数完。"
    conclusion := "腿数减两倍头数总是两倍兔数。"
    prelude := classroom
    context := #["c r : Nat"]
    challenge := challenge% (c r : Nat) :
      2*c+4*r=2*(c+r)+2*r := by
        rw [Nat.mul_add]
        omega
    hints := #[hint "把四条兔腿拆作两条和两条。", correction "把四条兔腿拆作两条和两条。"]
    readings := #[concept23]
  } #[
    fact "把共有的两条腿分给两种动物",
    fact "将两批兔腿整理成四倍"
  ] (wrongMoves := #[{id := "other", label := "给每只兔再补四条", code := "have bad : 2*1+4*1=2*(1+1)+4*1 := by decide"}])

private def balanceCard : Reading where
  lang := "zh"
  title := "概念与例题 · 一次方程与天平"
  body := "用等号写出含未知数的数量关系，就得到了方程。使两边相等的取值叫作解。只有一个未知数、整理后能写成 ax＋b＝c 且 a 不为零的，叫一元一次方程，也叫一元线性方程。两边同时加减同一个数，或同时除以同一个非零数，可以保持平衡。\n\n**例**　两个相同盒子和 1 颗散珠一共 9 颗。每盒叫 x 颗，2x＋1＝9。两边各拿走 1 颗，2x＝8，再平分两份得到 x＝4。放回去检验，2×4＋1＝9。"

private def bagsCard : Reading where
  lang := "zh"
  title := "概念与例题 · 不定方程与找全装法"
  body := "用 x、y 记录两种袋数，2x＋3y＝总数是二元一次方程。“二元”表示有两个未知数，“一次”表示每种袋数都只乘固定数，两个未知数也不相乘。只找整数解的这类问题叫二元一次不定方程。题目问袋数时，两数还必须非负。解的个数要根据总数和限制来检查。\n\n**例**　要装 6 颗，3 颗一袋的大袋只能有 0、1、2 只。逐行查看：大袋 0 只时需 3 小袋；1 只时余 3 颗，不能用小袋装尽；2 只时需 0 小袋。故 (3,0)、(0,2) 正好是全部装法。"

private def twoCard : Reading where
  lang := "zh"
  title := "概念与例题 · 把两条数量关系一起使用"
  body := "列两条关系时，同一个字母在两行里要代表同一个量。一组答案只有同时满足两行条件，才能通过原题。\n\n**例**　大、小盘各放 5 个和 2 个果子，三盘共 12 个。先把三盘都看作小盘，共 6 个；每改一个大盘会增加 3 个，所以要两大一小。检验盘数 2＋1＝3，果数 2×5＋1×2＝12。"

def level17 : Level := withMoves {
    id := "pm-23-17"
    title := "第 146B 关 · 一只盒子用哪个字母表示"
    upstreamTitle := some "游戏拓展（小学方程）｜定义"
    intro := "三个相同的小盒，每盒有 x 支笔，桌上另有 2 支，一共 17 支。选出桌上的支数该怎样写，再找每盒的支数。"
    conclusion := "用 x 代表一盒，等号左边是 3x＋2。把 5 放回三个盒子再加 2，正好得到 17。"
    prelude := classroom
    challenge := challenge% :
      ∃ form : Nat × Nat, (form.2=2 ∧ form.1+form.2=1+1+1+2) ∧
      ∃ pens : Nat, form.1*pens+form.2=17 ∧ pens+pens+pens+2=17 := by
        pm_step form : Nat × Nat where form.2=2 ∧ form.1+form.2=1+1+1+2 using (3,2)
        pm_finish pens : Nat where form.1*pens+form.2=17 ∧ pens+pens+pens+2=17 using 5
    hints := #[hint "先想盒子全空时桌上还剩几支，再想每盒恰放一支的情形。", correction "“另有两支”是整张桌子多两支。若把它放进每个盒子，就会算三遍。"]
    readings := #[balanceCard]
  } #[
    pick "将盒内与盒外的笔写成算式" "(2,3)" #[option "(3,6)" "3(x＋2)", option "(3,2)" "3x＋2", option "(2,3)" "2x＋3"],
    pick "把每盒的支数代回原题" "3" #[option "5", option "3", option "7"]
  ]

def level18 : Level := withMoves {
    id := "pm-23-18"
    title := "第 146C 关 · 先平分，再打开每份"
    upstreamTitle := some "游戏拓展（小学方程）｜例题"
    intro := "两份相同的礼物合计 18 元。每份都有一本价格未知的本子和一支 3 元的笔。写作 2(x＋3)＝18。怎样倒着找出本子的价格？"
    conclusion := "一份 9 元，本子 6 元。两条路都能用 2×(6＋3)＝18 验回。"
    prelude := classroom
    challenge := challenge% :
      ∃ bundle : Nat, (2*bundle=18) ∧
      ∃ book : Nat, book+3=bundle ∧ 2*(book+3)=18 := by
        pm_step bundle : Nat where 2*bundle=18 using 9
        pm_finish book : Nat where book+3=bundle ∧ 2*(book+3)=18 using 6
    hints := #[hint "每一份都含笔。先求一整份的价格，再在这一份里扣去 3 元。", correction "从总价只扣一支笔的钱会漏掉另一支。也可以先扣两支，再均分。"]
    readings := #[balanceCard]
  } #[
    pick "把总价平分给两份" "15" #[option "9", option "15", option "6"],
    pick "扣去一支笔并验回" "12" #[option "12", option "9", option "6"]
  ]

def level19 : Level := withMoves {
    id := "pm-23-19"
    title := "第 146D 关 · 天平两边都有盒子"
    upstreamTitle := some "游戏拓展（小学方程）｜性质"
    intro := "左盘是三个同样重的盒子加 2 克，右盘是一个盒子加 12 克。天平平衡。请说明每盒必重 5 克，也检查 5 克确实能使天平平衡。"
    conclusion := "两盒共重 10 克，一盒重 5 克。代回时两边都是 17 克。"
    prelude := classroom
    context := #["x : Nat"]
    challenge := challenge% (x : Nat) :
      3*x+2=x+12 ↔ x=5 := by
        constructor
        intro balance
        have fewer : 2*x+2=12 := by omega
        have two : 2*x=10 := by omega
        omega
        rintro rfl; decide
    hints := #[hint "先从两盘各搬走一个盒子，再从两盘各拿去 2 克。", correction "只移一盘会改变平衡。每次操作都要说明两边移走的是同样的重量。"]
    readings := #[balanceCard]
  } #[
    fact "把“只能是五”和“五确实可行”分开",
    fact "取出两盘平衡的记录",
    fact "两边各移走一盒",
    fact "两边各去两克，两盒十克",
    fact "由两盒等重确定一盒",
    fact "将五克放回两盘检查"
  ] (wrongMoves := #[{id := "other", label := "只从左边搬走一盒", code := "have bad : 2*5+2=5+12 := by decide"}])

def level20 : Level := withMoves {
    id := "pm-23-20"
    title := "第 146E 关 · 一次方程里的“一次”"
    upstreamTitle := some "游戏拓展（小学方程）｜定义"
    intro := "卖一盒彩笔收 3 元，每单再收 2 元。多买一盒总价总多 3 元。方形拼图的边长多一格，面积也总多同一个数吗？比较边长 2 到 3、3 到 4，再说明彩笔为什么每次都只多 3 元。"
    conclusion := "一次式里每多一盒都增加同样的单价。x×x 的增加量会随 x 改变。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Nat, (2^2+a=3^2) ∧
      ∃ b : Nat, (3^2+b=4^2 ∧ b≠a) ∧
      ∀ x : Nat, 3*(x+1)+2=(3*x+2)+3 := by
        pm_step a : Nat where 2^2+a=3^2 using 5
        pm_step b : Nat where 3^2+b=4^2 ∧ b≠a using 7
        intro x
        rw [Nat.mul_add, Nat.mul_one]
    hints := #[hint "彩笔总价是 3x＋2。方形面积是 x×x，两个因数一起变。", correction "检查新增的一圈有几格。两次增加量只要不同，就不能说每次增加相同。"]
    readings := #[balanceCard]
  } #[
    pick "数第一道新增边" "1" #[option "3", option "5", option "1"],
    pick "比较第二道新增边" "5" #[option "7", option "5", option "1"],
    fact "让原有盒数任意改变",
    fact "把新盒拆出，固定收费只保留一次"
  ]

def level21 : Level := withMoves {
    id := "pm-23-21"
    title := "第 147A 关 · 十二颗糖有几种装法"
    upstreamTitle := some "游戏拓展（小学方程）｜定义"
    intro := "小袋装 2 颗，大袋装 3 颗，正好装完 12 颗。用 x 表示小袋数，y 表示大袋数。请交出两种不同的装法。某种袋子可以不用。"
    conclusion := "一个总数条件可以容得下多组整数解。找到一组并不表示已经找全。"
    prelude := classroom
    challenge := challenge% :
      ∃ first : Nat × Nat, (2*first.1+3*first.2=12) ∧
      ∃ other : Nat × Nat, 2*other.1+3*other.2=12 ∧ other≠first := by
        pm_step first : Nat × Nat where 2*first.1+3*first.2=12 using (6,0)
        pm_finish other : Nat × Nat where 2*other.1+3*other.2=12 ∧ other≠first using (3,2)
    hints := #[hint "卡片 (x,y) 先写小袋数，再写大袋数。从全用小袋或全用大袋都可以开始。", correction "每张卡都要满足 2x＋3y＝12。第二张还得和第一张不同。"]
    readings := #[bagsCard]
  } #[
    pick "选一种装法" "(3,3)" #[option "(3,3)" "3小3大", option "(3,2)" "3小2大", option "(0,4)" "0小4大", option "(6,0)" "6小0大"],
    pick "再选一种不同的装法" "(1,3)" #[option "(0,4)" "0小4大", option "(6,0)" "6小0大", option "(3,2)" "3小2大", option "(1,3)" "1小3大"]
  ] (alternatives := #[#["(0,4)", "(6,0)"]])

def level22 : Level := withMoves {
    id := "pm-23-22"
    title := "第 147B 关 · 保持糖数不变的换袋法"
    upstreamTitle := some "游戏拓展（小学方程）｜性质"
    intro := "三只小袋与两只大袋都装 6 颗。桌上还可能有别的袋子。说明只要换掉这三只小袋，桌上的糖总数就不变。"
    conclusion := "小袋少三只、大袋多两只，可以从一组解走到另一组解。"
    prelude := classroom
    context := #["s b : Nat"]
    challenge := challenge% (s b : Nat) :
      2*(s+3)+3*b=2*s+3*(b+2) := by
        rw [Nat.mul_add 2 s 3]
        rw [Nat.mul_add 3 b 2]
        omega
    hints := #[hint "把没动的袋子叫作 s 只小袋、b 只大袋。只展开发生变化的那部分。", correction "换一只小袋成一只大袋会多一颗。相换的两组必须装同样多颗。"]
    readings := #[bagsCard]
  } #[
    fact "把要换掉的三小袋单独拿出来",
    fact "把新换来的两大袋也单独放好",
    fact "保留原袋并核对两边都多六颗"
  ] (wrongMoves := #[{id := "other", label := "用一只小袋换一只大袋", code := "have bad : 2*1=3*1 := by decide"}])

def level23 : Level := withMoves {
    id := "pm-23-23"
    title := "第 147C 关 · 怎样知道十二颗糖的装法找全了"
    upstreamTitle := some "游戏拓展（小学方程）｜定理"
    intro := "小袋装 2 颗，大袋装 3 颗，不许拆袋。你已经找出 12 颗糖的几个解。按大袋数从少到多检查，说明为什么正好只有三种，再把三种都代回验算。"
    conclusion := "大袋数只能为 0、2、4，对应小袋数 6、3、0。范围和奇偶性合在一起，就排除了遗漏。"
    prelude := classroom
    context := #["s b : Nat"]
    challenge := challenge% (s b : Nat) :
      2*s+3*b=12 ↔ ((s=6 ∧ b=0) ∨ (s=3 ∧ b=2) ∨ (s=0 ∧ b=4)) := by
        constructor
        intro packed
        have bound : b≤4 := by omega
        have even : b%2=0 := by omega
        have rows : b=0 ∨ b=2 ∨ b=4 := by omega
        rcases rows with h | h | h <;> omega
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
    hints := #[hint "大袋最多四只。12 是偶数，而小袋总是装偶数颗，想一想大袋数能不能取 1 或 3。", correction "“找全”有两个方向：列出的每行都行，没列出的都不行。"]
    readings := #[bagsCard, {lang := "zh", title := "按大袋数逐行查", body := "一只大袋用掉三颗糖。逐列看余下的糖能否两颗一组装完。\n\n```\n大袋数       0   1   2   3   4\n余下的糖    12   9   6   3   0\n小袋数       ?   ?   ?   ?   ?\n```"}]
  } #[
    fact "先找出所有可能，再检验清单",
    fact "从任意一种正好装完的方案开始",
    fact "只用大袋也放不下第五袋",
    fact "奇数只大袋会使总颗数变奇",
    fact "在零到四中只留下三行",
    fact "给每一行补出唯一的小袋数",
    fact "把清单上的三种装法都乘回去"
  ] (wrongMoves := #[{id := "other", label := "漏掉零只小袋的装法", code := "have bad : 2*0+3*4≠12 := by decide"}])

def level24 : Level := withMoves {
    id := "pm-23-24"
    title := "第 147D 关 · 每种袋子至少用一只"
    upstreamTitle := some "游戏拓展（小学方程）｜应用"
    intro := "还是这 12 颗糖，现在老师又要求两种袋子都用。用上一关已经查全的清单，说明还能剩下哪种装法。"
    conclusion := "能用零时有三种，两栏都为正时只剩三小两大。答案个数随允许的范围而改变。"
    prelude := classroom ++ "\n\n" ++ provedEarlier "PMath.twelveBagWays" level23
    context := #["s b : Nat", "packed : 2*s+3*b=12", "smallUsed : 0<s", "bigUsed : 0<b"]
    challenge := challenge% (s b : Nat) (packed : 2*s+3*b=12) (smallUsed : 0<s) (bigUsed : 0<b) :
      s=3 ∧ b=2 := by
        have rows := (PMath.twelveBagWays s b).mp packed
        rcases rows with first | middle | last
        omega
        exact middle
        omega
    hints := #[hint "删去有一栏是零的行。先前合法的解会因为新条件变得不合题意。", correction "“可以不用”和“至少一只”是两种不同要求。要同时检查小袋栏和大袋栏。"]
    readings := #[bagsCard]
  } #[
    fact "调用刚才查全的三行清单",
    fact "将三种方案逐行摊开",
    fact "第一行没有大袋，排除",
    fact "中间一行符合要求",
    fact "最后一行没有小袋，排除"
  ] (wrongMoves := #[{id := "other", label := "把零袋也算作至少一袋", code := "have bad : 0<(0:Nat) := by decide"}])

def level25 : Level := withMoves {
    id := "pm-23-25"
    title := "第 148B 关 · 同时知道颗数和袋数"
    upstreamTitle := some "游戏拓展（小学方程）｜例题"
    intro := "18 颗糖装了恰好 7 袋，仍是小袋每袋 2 颗、大袋每袋 3 颗。先假设全是小袋，再找实际袋数。过关时两个等式都要成立。"
    conclusion := "四大三小既满足 3＋4＝7，也满足 2×3＋3×4＝18。这和固定头数再数鸡兔腿数是同一种办法。"
    prelude := classroom
    challenge := challenge% :
      ∃ base : Nat, (base=7*2) ∧
      ∃ big : Nat, (base+big*(3-2)=18) ∧
      ∃ small : Nat, small+big=7 ∧ 2*small+3*big=18 := by
        pm_step base : Nat where base=7*2 using 14
        pm_step big : Nat where base+big*(3-2)=18 using 4
        pm_finish small : Nat where small+big=7 ∧ 2*small+3*big=18 using 3
    hints := #[hint "总袋数不动，换成一只大袋会多装一颗。", correction "只让糖数相等还不够，把算出的两种袋数加起来，看是否正好为七。"]
    readings := #[twoCard]
  } #[
    pick "先给七只袋子各装两颗" "9" #[option "9", option "21", option "14"],
    pick "从额外的糖数还原大袋数" "7" #[option "3", option "4", option "7"],
    pick "补上小袋并验两个总数" "4" #[option "3", option "4", option "7"]
  ]

def level26 : Level := withMoves {
    id := "pm-23-26"
    title := "第 150B 关 · 为什么换多少次也凑不出十五"
    upstreamTitle := some "游戏拓展（小学方程）｜反例"
    intro := "小盒装 4 颗，大盒装 6 颗。想不拆盒凑 15 颗。试几组失败还不够，怎样一次说明所有装法都不行？"
    conclusion := "4x＋6y 一定是偶数，15 是奇数。这个整数方程无解。"
    prelude := classroom
    challenge := challenge% :
      ¬∃ x y : Nat, 4*x+6*y=15 := by
        rintro ⟨x,y,made⟩
        have pairs : 2*(2*x+3*y)=15 := by omega
        omega
    hints := #[hint "两种盒子都能分成整对。把任意装法的总数改写为“两倍的某个整数”。", correction "只查小盒为零的一行不能排除其他行。要找每种装法都保留的性质。"]
    readings := #[bagsCard]
  } #[
    fact "假设两种盒数真的能凑成十五",
    fact "每盒都分成对，合计也是两倍",
    fact "整数个“对”不可能多出单独一颗"
  ] (wrongMoves := #[{id := "other", label := "只要十五比两种盒量都大就一定可装", code := "have bad : 15%2=0 := by decide"}])

def level27 : Level := withMoves {
    id := "pm-23-27"
    title := "第 152B 关 · 用和与差找两个人的年龄"
    upstreamTitle := some "游戏拓展（小学方程）｜应用"
    intro := "姐弟今年的整岁数相加为 18，姐姐大 4 岁。如果先把姐姐多出的 4 岁放一边，剩下的是两份谁的年龄？求两人的年龄并验算。"
    conclusion := "弟弟 7 岁，姐姐 11 岁。7＋11＝18，11＝7＋4。"
    prelude := classroom
    challenge := challenge% :
      ∃ twice : Nat, (twice+4=18) ∧
      ∃ younger : Nat, (2*younger=twice) ∧
      ∃ older : Nat, older=younger+4 ∧ older+younger=18 := by
        pm_step twice : Nat where twice+4=18 using 14
        pm_step younger : Nat where 2*younger=twice using 7
        pm_finish older : Nat where older=younger+4 ∧ older+younger=18 using 11
    hints := #[hint "“多四岁”和“合计十八岁”要用在同一道题里。", correction "把十八直接平分会把两个人算成同龄。先去掉年龄差再均分。"]
    readings := #[twoCard]
  } #[
    pick "先拿走多出的四岁" "18" #[option "14", option "18", option "22"],
    pick "把剩下的两份均分" "9" #[option "9", option "14", option "7"],
    pick "恢复姐姐的年龄，核对总和" "7" #[option "9", option "11", option "7"]
  ]

private def cardsystem : Reading where
  lang := "zh"
  title := "概念与例题 · 二元一次方程组与消元"
  body := "两种数量同时未知时，用两个字母记。把两条一次方程放在一起，叫二元一次方程组，也属于线性方程组。同一对数要让两行同时成立，才是方程组的解。消元就是把两个条件合起来，先让一个未知数消失。\n\n**例**　3 个头、8 条腿。先算每头配两条腿共 6 条，多出 2 条来自一只兔，因此有 2 鸡 1 兔。也可从全兔的 12 条腿开始，每换一鸡少两条，同样得到 2 鸡 1 兔。"

def level28 : Level := withMoves {
    id := "pm-23-28"
    title := "第 148C 关 · 头数和腿数怎样写在同一组里"
    upstreamTitle := some "游戏拓展（二元一次方程组）｜定义"
    intro := "笼里有 12 个头、34 条腿。黄牌 c 表示鸡数，白牌 r 表示兔数。先给两行中的 c、r 选系数，再找同一对数同时验两行。"
    conclusion := "方程组是 c＋r＝12、2c＋4r＝34。七鸡五兔把两行都变成真等式。"
    prelude := classroom
    challenge := challenge%  :
      ∃ head : Nat × Nat, (head.1=1 ∧ head.2=1) ∧
      ∃ leg : Nat × Nat, (leg.1=2 ∧ leg.2=4) ∧
      ∃ pair : Nat × Nat, head.1*pair.1+head.2*pair.2=12 ∧ leg.1*pair.1+leg.2*pair.2=34 := by
        pm_step head : Nat × Nat where head.1=1 ∧ head.2=1 using (1,1)
        pm_step leg : Nat × Nat where leg.1=2 ∧ leg.2=4 using (2,4)
        pm_finish pair : Nat × Nat where head.1*pair.1+head.2*pair.2=12 ∧ leg.1*pair.1+leg.2*pair.2=34 using (7,5)
    hints := #[hint "一只鸡和一只兔都各贡献一个头。数腿时，鸡和兔分别贡献两条、四条。", correction "检查两行中字母是否一直表示同一种动物。只验头数会让许多错误方案也过关。"]
    readings := #[cardsystem]
  } #[
    pick "每只动物在头数行占几份" "(2,4)" #[option "(2,4)" "2c＋4r", option "(1,2)" "c＋2r", option "(1,1)" "c＋r"],
    pick "写出腿数行" "(4,2)" #[option "(1,1)" "c＋r", option "(2,4)" "2c＋4r", option "(4,2)" "4c＋2r"],
    pick "让同一对鸡兔数通过两行检验" "(5,7)" #[option "(7,5)" "7鸡5兔", option "(5,7)" "5鸡7兔", option "(9,4)" "9鸡4兔"]
  ]

def level29 : Level := withMethods (withMoves {
    id := "pm-23-29"
    title := "第 149A 关 · 鸡兔同笼，同一题三种走法"
    upstreamTitle := some "游戏拓展（二元一次方程组）｜定理"
    intro := "用两张已知卡“12 个头、34 条腿”说明只能有 7 只鸡、5 只兔。可以从全鸡开始，也可以从全兔倒推，或把鸡数换成“12 减兔数”。"
    conclusion := "同一组方程可以由不同方向消元。7＋5＝12，2×7＋4×5＝34。"
    prelude := classroom
    context := #["c r : Nat", "heads : c+r=12", "legs : 2*c+4*r=34"]
    challenge := challenge% (c r : Nat) (heads : c+r=12) (legs : 2*c+4*r=34) :
      c=7 ∧ r=5 := by
        have base : 2*c+2*r=24 := by omega
        have extra : 2*r=10 := by omega
        have rabbits : r=5 := by omega
        exact ⟨by omega,rabbits⟩
    hints := #[hint "先想一种办法，让一行里只剩同一种动物的数量。", correction "全鸡时每换一兔多两腿，全兔时每换一鸡少两腿。两次的差所数的动物不同。"]
    readings := #[cardsystem]
  } #[
    fact "把头数行乘二，先给每头配两条腿",
    fact "从腿数行扣去公共的腿",
    fact "每兔带来两条额外的腿",
    fact "由头数补回鸡数，交出两数"
  ] (wrongMoves := #[{id := "other", label := "把全部腿直接除以四当兔数", code := "have wrong : r=34/4 := by omega"}])) "全当鸡" "头数行乘二，与腿数行相减。" #[
    {
      name := "全当兔"
      tip := "给每个头先配四条腿，算实际少了几条。"
      steps := #[
        ("用四倍头数计算全兔的腿", "have allRabbit : 4*c+4*r=48 := by omega"),
        ("同实际腿数对照，每鸡少两腿", "have fewer : 2*c=14 := by omega"),
        ("先还原鸡，再扣头数找兔", "have chicken : c=7 := by omega"),
        ("同时报告两种动物", "exact ⟨chicken,by omega⟩")
      ]
    },
    {
      name := "代入"
      tip := "从头数行单独写出鸡数，再代入腿数行。"
      steps := #[
        ("从第一行得到鸡数", "have replace : c=12-r := by omega"),
        ("把鸡数的表达式代入第二行", "have single := legs; rw [replace] at single"),
        ("用头数限定兔数的范围", "have bounded : r≤12 := by omega"),
        ("用这个范围解只剩兔数的那一行", "have rabbit : r=5 := by clear heads legs replace; omega"),
        ("把兔数代回刚才的鸡数式", "exact ⟨by rw [replace,rabbit],rabbit⟩")
      ]
    }
  ]

def level30 : Level := withMethods (withMoves {
    id := "pm-23-30"
    title := "第 151B 关 · 两张购物小票也能消元"
    upstreamTitle := some "游戏拓展（二元一次方程组）｜应用"
    intro := "两本红本和一本蓝本共 13 元，一本红本和两本蓝本共 14 元。用 x、y 表示两种单价，解出两种价格。试试“倍乘消元”或“先求价差”。"
    conclusion := "红本 4 元、蓝本 5 元。2×4＋5＝13，4＋2×5＝14，两张小票都对得上。"
    prelude := classroom
    context := #["x y : Nat", "first : 2*x+y=13", "second : x+2*y=14"]
    challenge := challenge% (x y : Nat) (first : 2*x+y=13) (second : x+2*y=14) :
      x=4 ∧ y=5 := by
        have doubled : 2*x+4*y=28 := by omega
        have blueTotal : 3*y=15 := by omega
        have blue : y=5 := by omega
        exact ⟨by omega,blue⟩
    hints := #[hint "如果先把第二张小票买两份，就能与第一张对齐红本数量。也可以比较两张小票中替换掉的那一本。", correction "两行固定的是两种单价。不能把第一张的 x 当作两本红本的总价。"]
    readings := #[cardsystem]
  } #[
    fact "把第二张小票复制两份",
    fact "减去第一张，只余三本蓝本",
    fact "先求蓝本，再从第一张恢复红本",
    fact "两种单价一并提交"
  ] (wrongMoves := #[{id := "other", label := "总价相差一元就断言蓝本只值一元", code := "have wrong : y=1 := by omega"}])) "倍乘消元" "复制第二张小票后，两行的红本数相同。" #[
    {
      name := "比较价差"
      tip := "将一张小票换成另一张，正好少一本红本、多一本蓝本。"
      steps := #[
        ("由两张小票相差一元求单价差", "have gap : y=x+1 := by omega"),
        ("用红本加一元代替蓝本", "have oneKind := first; rw [gap] at oneKind"),
        ("在只剩一种本子的行里求红本", "have red : x=4 := by omega"),
        ("再把价差加回去", "exact ⟨red,by rw [gap,red]⟩")
      ]
    }
  ]

def level31 : Level := withMoves {
    id := "pm-23-31"
    title := "第 152C 关 · 第二行带来了新消息吗"
    upstreamTitle := some "游戏拓展（二元一次方程组）｜反例"
    intro := "第一行说两筐合计 6 个苹果。第二行若说两倍总数是 12，只重复了原消息；若说两倍总数是 13，就互相矛盾。分别给出两种可行分法，并排除矛盾的两行。"
    conclusion := "重复同一条件时可有多解；两条消息相互冲突时无解。鸡兔题的腿数行则能挑出唯一一组。"
    prelude := classroom
    challenge := challenge%  :
      ∃ pickA : Nat × Nat, (pickA.1+pickA.2=6 ∧ 2*pickA.1+2*pickA.2=12) ∧
      ∃ pickB : Nat × Nat, (pickB≠pickA ∧ pickB.1+pickB.2=6 ∧ 2*pickB.1+2*pickB.2=12) ∧
      ¬∃ x y : Nat, x+y=6 ∧ 2*x+2*y=13 := by
        pm_step pickA : Nat × Nat where pickA.1+pickA.2=6 ∧ 2*pickA.1+2*pickA.2=12 using (1,5)
        pm_step pickB : Nat × Nat where pickB≠pickA ∧ pickB.1+pickB.2=6 ∧ 2*pickB.1+2*pickB.2=12 using (2,4)
        rintro ⟨x,y,total,other⟩
        have twice : 2*x+2*y=12 := by omega
        omega
    hints := #[hint "先代入两组不同的非负数。要排除另一组条件，把第一行的总数翻倍。", correction "写了两行并不保证唯一解。要看第二张卡能否筛掉一些方案，或是否与第一张冲突。"]
    readings := #[cardsystem]
  } #[
    pick "试第一种分法" "(3,4)" #[option "(3,4)", option "(2,4)", option "(1,5)"],
    pick "再试一种不同分法" "(5,2)" #[option "(1,5)", option "(2,4)", option "(5,2)"],
    fact "暂取一组声称满足两张冲突卡的数",
    fact "把合计六个翻倍应为十二",
    fact "同一数量不能既是十二又是十三"
  ]

def level32 : Level := withMoves {
    id := "pm-23-32"
    title := "第 156A 关 · 给定头数腿数，怎样判断可解"
    upstreamTitle := some "游戏拓展（二元一次方程组）｜定理"
    intro := "不指定笼里有几只。设 H 是头数、L 是腿数。证明恰能摆出非负整数只鸡兔的条件是：L 在 2H 到 4H 之间并且为偶数；条件满足时，实际构造鸡和兔。"
    conclusion := "兔数为 (L−2H)/2，鸡数为 H 减兔数。这个公式来自等量替换，并要连同整数性和范围一起使用。"
    prelude := classroom
    context := #["h l : Nat"]
    challenge := challenge% (h l : Nat) :
      (∃ c r : Nat, c+r=h ∧ 2*c+4*r=l) ↔ (2*h≤l ∧ l≤4*h ∧ l%2=0) := by
        constructor
        rintro ⟨c,r,heads,legs⟩
        omega
        rintro ⟨lower,upper,even⟩
        refine ⟨h-(l-2*h)/2,(l-2*h)/2,?_,?_⟩
        omega
        omega
    hints := #[hint "从全鸡起点出发，每换一只多两条腿。多出的腿数必须是偶数，可换次数也不能超过总头数。", correction "若只检查奇偶，就会把两个头和十条腿也放进来。记得上、下界。"]
    readings := #[cardsystem]
  } #[
    fact "分“已有摆法”和“用条件造摆法”两边",
    fact "拿出鸡、兔与两份数数记录",
    fact "用每只两至四腿、腿成对得到限制",
    fact "反向拿到上下界与偶数条件",
    fact "用额外腿数构造兔数，再由总头数补鸡数",
    fact "检验构造出的头数",
    fact "检验构造出的腿数"
  ] (wrongMoves := #[{id := "other", label := "只要腿数是偶数就一定能摆", code := "have wrong : 10≤4*2 := by decide"}])

def world : World where
  id := "pm-23"
  title := "第23章　建模应用题"
  group := "分数"
  description := "原书第23章，拓展小学方程与鸡兔同笼。由天平列一次方程，用列表与替换找全整数解，再用第二条条件筛选。"
  prerequisites := #["pm-22"]
  levels := #[
    level01, level12, level17, level18, level19, level20, level02,
    level21, level22, level23, level24, level03, level15, level25,
    level28, level04, level29, level05, level13, level26, level06,
    level16, level30, level07, level14, level27, level31, level08,
    level09, level10, level11, level32
  ]

end PrimaryMath.C23
