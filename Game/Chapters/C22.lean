import Game.Support

/-! 第22章　比例、比率与合作 · §22.1–22.5。弄清两量关系，写单位，用每小时完成量相加。 -/

namespace PrimaryMath.C22
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-22-1"
    title := "第 141 关 · 红蓝同时放大"
    upstreamTitle := some "22.1–22.2"
    intro := "红蓝珠数之比恒为 2 比 3。有 8 颗红珠，要几颗蓝珠？"
    conclusion := "同一比例对应成对变化的量。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (2*scale=8) ∧
      ∃ blue : Nat, blue=3*scale ∧ 2*blue=8*3 := by
        pm_step scale : Nat where 2*scale=8 using 4
        pm_finish blue : Nat where blue=3*scale ∧ 2*blue=8*3 using 3*scale
    hints := #[hint "两种颜色都放大相同倍数。", correction "两种颜色都放大相同倍数。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "比写出两量怎样相配。每 2 杯水配 1 杯果汁，放大配方要让两者同时乘同一个数。带单位的比率如“每分钟几米”则由路程除以时间得到。"}
    ]
  } #[
    pick "求红珠放大的倍数" "3" #[option "4", option "3", option "6"],
    pick "把蓝珠按同一倍数放大" "3+scale" #[option "3+scale" "只把倍数加上去", option "2*scale" "用红珠的每份数", option "3*scale" "蓝珠与红珠按同一倍数变化"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-22-2"
    title := "第 142 关 · 先求一小时的路程"
    upstreamTitle := some "22.3–22.4"
    intro := "骑车 3 小时行 36 千米，平均每小时几千米？再按同一速度推算两小时的路程。"
    conclusion := "单位是千米/小时。"
    prelude := classroom
    challenge := challenge% :
      ∃ speed : Rat, (3*speed=36) ∧
      ∃ twoHours : Rat, twoHours=2*speed := by
        pm_step speed : Rat where 3*speed=36 using 12
        pm_finish twoHours : Rat where twoHours=2*speed using 24
    hints := #[hint "把距离除以时间，保留单位。", correction "把距离除以时间，保留单位。"]
  } #[
    pick "等分三小时的路程" "108" #[option "108", option "3", option "12"],
    pick "用同一单位率推算两小时" "6" #[option "36", option "24", option "6"]
  ]
  (previous := some "refine ⟨12, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-22-3"
    title := "第 143 关 · 合作时相加的是什么"
    upstreamTitle := some "22.5"
    intro := "甲单做 6 小时、乙单做 3 小时完成同一工作。合作一小时做几份工作？"
    conclusion := "1/6＋1/3＝1/2，两小时完成。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Rat, (6*a=1) ∧
      ∃ b : Rat, (3*b=1) ∧
      ∃ rate : Rat, rate=a+b := by
        pm_step a : Rat where 6*a=1 using 1/6
        pm_step b : Rat where 3*b=1 using 1/3
        pm_finish rate : Rat where rate=a+b using a+b
    hints := #[hint "把整项工作作单位 1，按小时加进度。", correction "把整项工作作单位 1，按小时加进度。"]
  } #[
    pick "换成甲每小时完成的份额" "6" #[option "1/3", option "1/6", option "6"],
    pick "换成乙每小时完成的份额" "3" #[option "1/3", option "3", option "1/6"],
    pick "合并两人每小时的进度" "1/(6+3)" #[option "1/(6+3)" "把完成总时数相加再取倒数", option "a*b" "把两人的进度相乘", option "a+b" "同一小时两份进度相加"]
  ]
  (previous := some "refine ⟨1/2, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-22-4"
    title := "第 144 关 · 固定运费不会翻倍"
    upstreamTitle := some "22.1"
    intro := "一本本子 4 元，另有每单固定运费 3 元。买 2 本付 11 元，买 4 本付几元？"
    conclusion := "有固定费用时总价与数量不成正比例。"
    prelude := classroom
    challenge := challenge% :
      ∃ books : Nat, (books=4*4) ∧
      ∃ bill : Nat, bill=books+3 ∧ bill≠2*11 := by
        pm_step books : Nat where books=4*4 using 16
        pm_finish bill : Nat where bill=books+3 ∧ bill≠2*11 using 19
    hints := #[hint "只把商品数量翻倍。", correction "只把商品数量翻倍。"]
  } #[
    pick "只把四本书的单价相加" "19" #[option "16", option "19", option "22"],
    pick "加一份固定运费后比较" "22" #[option "22", option "16", option "19"]
  ]
  (previous := some "refine ⟨19, ?_⟩\ndecide +kernel")

def level05 : Level := withMoves {
    id := "pm-22-5"
    title := "第 145 关 · 固定速度才有固定比例"
    upstreamTitle := some "22.1–22.4"
    intro := "一辆车在两段路上都以 v 米每分钟行驶，各用 s 和 t 分钟。拼接两段路程。"
    conclusion := "同一个单位率是从两段路推广到整段路的前提。"
    prelude := classroom
    context := #["v s t : Nat"]
    challenge := challenge% (v s t : Nat) :
      v*s+v*t=v*(s+t) := by
        exact (Nat.mul_add v s t).symm
    hints := #[hint "先核对两次使用的单位和速度相同，再合并时间。", correction "两个路段的速度都是 v，一分钟走的距离没有翻倍。"]
  } #[
    fact "提取共同的每分钟路程"
  ] (wrongMoves := #[{id := "other", label := "在相加时间的同时把速度也加倍", code := "have doubled : v*s+v*t=(v+v)*(s+t) := by omega"}])

private def concept22 : Reading where
  lang := "zh"
  title := "概念与例题 · 比、单位率和共同时间"
  body := "比记录两量的相对大小；单位率说明每一个单位对应多少。合作时先统一“每单位时间做多少”。\n\n**例**　甲每小时做 1/6 项、乙每小时做 1/2 项，同时工作时一小时完成 2/3 项。"

def level06 : Level := withMoves {
    id := "pm-22-6"
    title := "第 141A 关 · 从配方找不变量"
    upstreamTitle := some "22.1｜例题"
    intro := "果汁与水按 3 比 5 调配。总共要 24 杯混合液，先求一份几杯，再求要多少水果汁。"
    conclusion := "总量改变时每种成分随同一个倍率变化。"
    prelude := classroom
    challenge := challenge%  :
      ∃ part : Nat, (part*(3+5)=24) ∧
      ∃ juice : Nat, juice=3*part := by
        pm_step part : Nat where part*(3+5)=24 using 3
        pm_finish juice : Nat where juice=3*part using 9
    hints := #[hint "先把两种份数加起来。", correction "先把两种份数加起来。"]
    readings := #[concept22]
  } #[
    pick "定一份大小" "8" #[option "3", option "8", option "5"],
    pick "重建果汁量" "15" #[option "15", option "3", option "9"]
  ]

def level07 : Level := withMoves {
    id := "pm-22-7"
    title := "第 142A 关 · 不同单位的速度能比较吗"
    upstreamTitle := some "22.3–22.4｜应用"
    intro := "甲每秒 3 米，乙每分钟 150 米。先把甲统一成每分钟，再求一分钟领先的距离。"
    conclusion := "比较比率要同时核对分子和分母的单位。"
    prelude := classroom
    challenge := challenge%  :
      ∃ rate : Nat, (rate=3*60) ∧
      ∃ lead : Nat, 150+lead=rate := by
        pm_step rate : Nat where rate=3*60 using 180
        pm_finish lead : Nat where 150+lead=rate using 30
    hints := #[hint "一分钟有六十秒。", correction "一分钟有六十秒。"]
    readings := #[concept22]
  } #[
    pick "换成每分钟米数" "50" #[option "50", option "3", option "180"],
    pick "求同样一分钟的差" "147" #[option "330", option "30", option "147"]
  ]

def level08 : Level := withMoves {
    id := "pm-22-8"
    title := "第 143A 关 · 一人中途加入"
    upstreamTitle := some "22.5｜性质"
    intro := "甲单独 4 小时做完，先做 1 小时。乙单独 6 小时做完，再与甲合作。合作阶段还需要几小时？"
    conclusion := "分段合作要分别核对各段的工作量。"
    prelude := classroom
    challenge := challenge%  :
      ∃ left : Rat, (left+1/4=1) ∧
      ∃ time : Rat, time*(1/4+1/6)=left := by
        pm_step left : Rat where left+1/4=1 using 3/4
        pm_finish time : Rat where time*(1/4+1/6)=left using 9/5
    hints := #[hint "先扣掉已完成的部分，再除以共同效率。", correction "先扣掉已完成的部分，再除以共同效率。"]
    readings := #[concept22]
  } #[
    pick "求剩余工作" "1/4" #[option "1", option "3/4", option "1/4"],
    pick "由共同效率求时间" "3/10" #[option "9/5", option "3/10", option "12/5"]
  ]

def level09 : Level := withMoves {
    id := "pm-22-9"
    title := "第 144A 关 · 合作的进度随时间相加"
    upstreamTitle := some "22.5｜定理"
    intro := "两人每小时分别做 a、b 份工作，合作 t 小时。说明先各算工作量或先加效率得到相同的结果。"
    conclusion := "效率相加以工作单位相同、时间重叠为条件。"
    prelude := classroom
    context := #["a b t : Rat"]
    challenge := challenge% (a b t : Rat) :
      a*t+b*t=(a+b)*t := by
        rw [Rat.add_mul]
    hints := #[hint "找出两段计算中相同的工作时间。", correction "找出两段计算中相同的工作时间。"]
    readings := #[concept22]
  } #[
    fact "展开合并后的共同时间"
  ] (wrongMoves := #[{id := "other", label := "把两人的时间也加在一起", code := "have bad : (1/3+1/6:Rat)*2=(1/3+1/6)*4 := by decide +kernel"}])

def world : World where
  id := "pm-22"
  title := "第22章　比例、比率与合作"
  group := "分数"
  description := "§22.1–22.5。弄清两量关系，写单位，用每小时完成量相加。"
  prerequisites := #["pm-21"]
  levels := #[
    level01, level06, level02, level07, level03, level08, level04,
    level09, level05
  ]

end PrimaryMath.C22
