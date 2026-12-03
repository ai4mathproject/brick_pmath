import Game.Support

/-! 第20章　百分数 · §20.1–20.2。确定比较的基数，区分增加量与增加率。 -/

namespace PrimaryMath.C20
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-20-1"
    title := "第 135 关 · 把二十五人换成一百人"
    upstreamTitle := some "20.1"
    intro := "25 人有 5 人戴帽子，戴帽的占百分之几？只填百分号前的数。"
    conclusion := "每百人同样比例就是 20 人。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (25*scale=100) ∧
      ∃ percent : Nat, percent=5*scale ∧ 25*percent=5*100 := by
        pm_step scale : Nat where 25*scale=100 using 4
        pm_finish percent : Nat where percent=5*scale ∧ 25*percent=5*100 using 5*scale
    hints := #[hint "5/25 换成百分之几。", correction "5/25 换成百分之几。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "百分数把一个基数看成一百份。折扣、增长和误差都有各自的基数。先在题中圈出“谁的百分之几”，再计算那一份代表多少。"}
    ]
  } #[
    pick "找相同构成的百人组" "5" #[option "4", option "5", option "25"],
    pick "同步放大戴帽人数" "5+scale" #[option "5+scale" "把倍率加到人数上", option "5" "原样照搬人数", option "5*scale" "让戴帽人数与总人数同比放大"]
  ]
  (previous := some "refine ⟨20, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-20-2"
    title := "第 136 关 · 涨价用原价作基数"
    upstreamTitle := some "20.1"
    intro := "80 元涨价 25% 后是多少钱？"
    conclusion := "增加量 20 元，现价 100 元。"
    prelude := classroom
    challenge := challenge% :
      ∃ increase : Rat, (increase=80*(25/100)) ∧
      ∃ newPrice : Rat, newPrice=80+increase := by
        pm_step increase : Rat where increase=80*(25/100) using 20
        pm_finish newPrice : Rat where newPrice=80+increase using 80+increase
    hints := #[hint "先求 80 的四分之一。", correction "先求 80 的四分之一。"]
  } #[
    pick "求增加的金额" "25" #[option "25", option "100", option "20"],
    pick "把涨价加回原价" "80-increase" #[option "increase" "只报增加金额", option "80+increase" "把涨价额加回原价", option "80-increase" "从原价扣掉增加额"]
  ]
  (previous := some "refine ⟨100, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-20-3"
    title := "第 137 关 · 相对误差该除以谁"
    upstreamTitle := some "20.2"
    intro := "实际 80 克，估计 84 克。相对误差是百分之几？"
    conclusion := "4/80＝5%。"
    prelude := classroom
    challenge := challenge% :
      ∃ error : Nat, (80+error=84) ∧
      ∃ percent : Nat, 80*percent=error*100 := by
        pm_step error : Nat where 80+error=84 using 4
        pm_finish percent : Nat where 80*percent=error*100 using 5
    hints := #[hint "用误差的绝对值除以实际值。", correction "用误差的绝对值除以实际值。"]
  } #[
    pick "量估计点到真值的距离" "84" #[option "80", option "4", option "84"],
    pick "用真值作分母写百分数" "4" #[option "5", option "4", option "20"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level04 : Level := withMoves {
    id := "pm-20-4"
    title := "第 138 关 · 第二次的基数变了"
    upstreamTitle := some "20.1"
    intro := "100 元先涨 20%，再降 20%，最后几元？"
    conclusion := "同样的百分比作用在不同基数上。"
    prelude := classroom
    challenge := challenge% :
      ∃ afterUp : Rat, (afterUp=100*(1+20/100)) ∧
      ∃ discount : Rat, (discount=afterUp*(20/100)) ∧
      ∃ finalPrice : Rat, finalPrice=afterUp-discount := by
        pm_step afterUp : Rat where afterUp=100*(1+20/100) using 120
        pm_step discount : Rat where discount=afterUp*(20/100) using afterUp*(20/100)
        pm_finish finalPrice : Rat where finalPrice=afterUp-discount using 96
    hints := #[hint "第二次以 120 元为基数。", correction "第二次降价时，商店的标签已经是新价格。用原来的 100 元会少减一部分。"]
  } #[
    pick "算涨价后的新基数" "100" #[option "120", option "100", option "80"],
    pick "以新基数算降价额" "100*(20/100)" #[option "100*(20/100)" "两次都用最初价格", option "afterUp+20" "把百分数当金额加", option "afterUp*(20/100)" "用涨完的价格算本次降幅"],
    pick "从新价格扣除优惠" "100" #[option "104", option "96", option "100"]
  ]
  (previous := some "refine ⟨96, ?_⟩\ndecide +kernel")

private def concept20 : Reading where
  lang := "zh"
  title := "概念与例题 · 百分率的基数"
  body := "百分数表示相对于某个基数的百分之几。先圈出哪个量代表整整 100%。\n\n**例**　50 人中有 15 人骑车，骑车率是 15/50＝30%。再来 10 人会改变基数，原来的百分率需要重算。"

def level05 : Level := withMoves {
    id := "pm-20-5"
    title := "第 135A 关 · 百分数也可能大于一百"
    upstreamTitle := some "20.1｜定义"
    intro := "今年读 15 本，去年读 12 本。分别求今年是去年的百分之几，以及多读了百分之几。"
    conclusion := "现量比例与增长比例相差一个百分之百。"
    prelude := classroom
    challenge := challenge%  :
      ∃ multiple : Nat, (12*multiple=15*100) ∧
      ∃ growth : Nat, 100+growth=multiple := by
        pm_step multiple : Nat where 12*multiple=15*100 using 125
        pm_finish growth : Nat where 100+growth=multiple using 25
    hints := #[hint "两个问题都以去年的 12 本为基数。", correction "两个问题都以去年的 12 本为基数。"]
    readings := #[concept20]
  } #[
    pick "把现量换成每百份" "25" #[option "80", option "125", option "25"],
    pick "扣回原来的一百份" "125" #[option "25", option "125", option "3"]
  ]

def level06 : Level := withMoves {
    id := "pm-20-6"
    title := "第 137A 关 · 百分点和百分比"
    upstreamTitle := some "20.1–20.2｜反例"
    intro := "班级参与率从 40% 到 50%。先求增加的百分点，再以原参与率为基数求相对增长率。"
    conclusion := "百分点是百分率之差，相对增长率另有分母。"
    prelude := classroom
    challenge := challenge%  :
      ∃ points : Nat, (40+points=50) ∧
      ∃ percent : Nat, 40*percent=points*100 := by
        pm_step points : Nat where 40+points=50 using 10
        pm_finish percent : Nat where 40*percent=points*100 using 25
    hints := #[hint "同一个差可以除以原基数来得到另一种读法。", correction "同一个差可以除以原基数来得到另一种读法。"]
    readings := #[concept20]
  } #[
    pick "求百分点之差" "25" #[option "10", option "25", option "90"],
    pick "把差比到原参与率" "10" #[option "10", option "20", option "25"]
  ]

def level07 : Level := withMoves {
    id := "pm-20-7"
    title := "第 136A 关 · 反求打折前的原价"
    upstreamTitle := some "20.1｜应用"
    intro := "一本书打八折后 36 元。先求原价的十分之一，再找原价。"
    conclusion := "反求基数应除以保留比例。"
    prelude := classroom
    challenge := challenge%  :
      ∃ one : Rat, (8*one=36) ∧
      ∃ price : Rat, price=10*one ∧ price*0.8=36 := by
        pm_step one : Rat where 8*one=36 using 4.5
        pm_finish price : Rat where price=10*one ∧ price*0.8=36 using 45
    hints := #[hint "现价等于原价的八份十分之一。", correction "现价等于原价的八份十分之一。"]
    readings := #[concept20]
  } #[
    pick "求一成的金额" "3.6" #[option "3.6", option "8", option "4.5"],
    pick "还原原价" "28.8" #[option "44", option "45", option "28.8"]
  ]

def level08 : Level := withMoves {
    id := "pm-20-8"
    title := "第 138A 关 · 加价再打折的基数"
    upstreamTitle := some "20.1｜定理"
    intro := "商品原价为 x，涨幅为 r，随后按同样比例降价。证明差额恰好是原价的 r² 倍。"
    conclusion := "相等涨跌幅的合成系数是 1−r²。"
    prelude := classroom
    context := #["x r : Rat"]
    challenge := challenge% (x r : Rat) :
      x-(x*(1+r)*(1-r))=x*r^2 := by
        have scale : (1+r)*(1-r)=1-r^2 := by grind
        rw [Rat.mul_assoc, scale]; grind
    hints := #[hint "把两步写成乘 (1＋r) 和乘 (1−r)。", correction "把两步写成乘 (1＋r) 和乘 (1−r)。"]
    readings := #[concept20]
  } #[
    fact "先展开两次倍率的乘积",
    fact "按同一原价收集差额"
  ] (wrongMoves := #[{id := "other", label := "相同涨跌幅总会回到原价", code := "have bad : (100:Rat)*(1+1/10)*(1-1/10)=100 := by decide +kernel"}])

def world : World where
  id := "pm-20"
  title := "第20章　百分数"
  group := "分数"
  description := "§20.1–20.2。确定比较的基数，区分增加量与增加率。"
  prerequisites := #["pm-19"]
  levels := #[
    level01, level05, level02, level07, level03, level06, level04,
    level08
  ]

end PrimaryMath.C20
