import Game.Support

/-! 第37章　勾股数组 · 原书第37章。验证平方和、约去公因数、按公式造新组。 -/

namespace PrimaryMath.C37
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-37-1"
    title := "第 234 关 · 验证一组三角形整数边"
    upstreamTitle := some "37"
    intro := "3²＋4²＝□²，取正整数填空。"
    conclusion := "3、4、5 构成一组正整数边长。"
    prelude := classroom
    challenge := challenge% :
      ∃ area : Nat, (area=3^2+4^2) ∧
      ∃ side : Nat, 0<side ∧ side^2=area := by
        pm_step area : Nat where area=3^2+4^2 using 25
        pm_finish side : Nat where 0<side ∧ side^2=area using 5
    hints := #[hint "9＋16＝25。", correction "9＋16＝25。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "勾股数组是满足 a²＋b²＝c² 的三个正整数。先逐一验证，再试着把一组边都乘同样的数。三数的最大公因数为 1 时称作本原组。"}
    ]
  } #[
    pick "先合并两块正方形面积" "7" #[option "25", option "7", option "49"],
    pick "找面积相同的大正方形边长" "25" #[option "25" "边长二十五，验平方", option "7" "边长七，验平方", option "5" "边长五，验平方"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-37-2"
    title := "第 235 关 · 三条边同时缩小"
    upstreamTitle := some "37"
    intro := "把 (9,12,15) 同除一个最大公因数化成最简组。除数是几？"
    conclusion := "得到本原三元组 (3,4,5)。"
    prelude := classroom
    challenge := challenge% :
      ∃ scale : Nat, (scale=Nat.gcd (Nat.gcd 9 12) 15) ∧
      ∃ sides : List Nat, sides.map (fun x => scale*x)=[9,12,15] ∧ sides=[9/scale,12/scale,15/scale] := by
        pm_step scale : Nat where scale=Nat.gcd (Nat.gcd 9 12) 15 using 3
        pm_finish sides : List Nat where sides.map (fun x => scale*x)=[9,12,15] ∧ sides=[9/scale,12/scale,15/scale] using [3,4,5]
    hints := #[hint "先找 9 和 12 的公因子，再看 15。", correction "先找 9 和 12 的公因子，再看 15。"]
  } #[
    pick "确定能同时约掉的最大倍数" "6" #[option "6", option "1", option "3"],
    pick "同时缩小三条边" "[3,4,15]" #[option "[6,8,10]" "6、8、10", option "[3,4,5]" "3、4、5", option "[3,4,15]" "3、4、15"]
  ]
  (previous := some "refine ⟨3, ?_⟩\ndecide +kernel")

def level03 : Level := withMoves {
    id := "pm-37-3"
    title := "第 236 关 · 用两个参数造勾股数组"
    upstreamTitle := some "37"
    intro := "取 m＝3、n＝2，用 m²－n²、2mn、m²＋n² 造三元组。最长边是多少？不只验这组数。把两个整数参数换成 m 和 n，用平方和平方差的关系核对同一个勾股等式。"
    conclusion := "得到 (5,12,13)；互素且奇偶不同的 m、n 生成本原组。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Nat, (a=3^2-2^2) ∧
      ∃ b : Nat, (b=2*3*2) ∧
      ∃ c : Nat, (c=3^2+2^2 ∧ a^2+b^2=c^2) ∧
      (∀ m n : Int, (m^2-n^2)^2+(2*m*n)^2=(m^2+n^2)^2) := by
        pm_step a : Nat where a=3^2-2^2 using 5
        pm_step b : Nat where b=2*3*2 using 12
        pm_step c : Nat where c=3^2+2^2 ∧ a^2+b^2=c^2 using 13
        intro m n
        have difference : (m^2+n^2)^2-(m^2-n^2)^2=4*(m^2*n^2) := by grind
        have otherLeg : (2*m*n)^2=4*(m^2*n^2) := by grind
        omega
    hints := #[hint "检查前两个平方和是否等于第三个平方。", correction "检查前两个平方和是否等于第三个平方。"]
  } #[
    pick "取两平方的差" "1" #[option "13", option "5", option "1"],
    pick "取两数乘积的两倍" "6" #[option "12", option "6", option "10"],
    pick "求最长边并检验勾股等式" "17" #[option "17", option "25", option "13"],
    fact "把两参数当成任意整数",
    fact "比较两块平方的差得到四倍乘积",
    fact "把另一条边的平方认成同一块面积",
    fact "把两片剩余面积拼成斜边正方形"
  ]
  (previous := some "refine ⟨13, ?_⟩\ndecide +kernel")

private def concept37 : Reading where
  lang := "zh"
  title := "概念与例题 · 勾股数组"
  body := "三条正整数边满足 a²＋b²＝c² 时组成勾股数组，c 是最长边。三边没有大于一的公因数时称作本原组。\n\n**例**　7²＋24²＝49＋576＝625＝25²，因此 (7,24,25) 通过检验。"

def level04 : Level := withMoves {
    id := "pm-37-4"
    title := "第 234A 关 · 勾股式中的平方单位"
    upstreamTitle := some "37｜例题"
    intro := "直角三角形两短边 8 与 15。先算两个方形的面积之和，再反求斜边。"
    conclusion := "长度和面积要分清，最后才开平方。"
    prelude := classroom
    challenge := challenge%  :
      ∃ squares : Nat, (squares=8^2+15^2) ∧
      ∃ long : Nat, 0<long ∧ long^2=squares := by
        pm_step squares : Nat where squares=8^2+15^2 using 289
        pm_finish long : Nat where 0<long ∧ long^2=squares using 17
    hints := #[hint "不能把边长直接相加当斜边。", correction "不能把边长直接相加当斜边。"]
    readings := #[concept37]
  } #[
    pick "合并两块面积" "23" #[option "23", option "529", option "289"],
    pick "找斜边" "23" #[option "289", option "17", option "23"]
  ]

def level05 : Level := withMoves {
    id := "pm-37-5"
    title := "第 235A 关 · 看着接近直角就能验算吗"
    upstreamTitle := some "37｜反例"
    intro := "拿 5、6、8 与 5、12、13 两组长度验平方和。第一组差多少，第二组差多少？"
    conclusion := "整数精确检验能区分接近和相等。"
    prelude := classroom
    challenge := challenge%  :
      ∃ gap : Nat, (5^2+6^2+gap=8^2) ∧
      ∃ other : Nat, 5^2+12^2+other=13^2 := by
        pm_step gap : Nat where 5^2+6^2+gap=8^2 using 3
        pm_finish other : Nat where 5^2+12^2+other=13^2 using 0
    hints := #[hint "长边放在等式的同一侧。", correction "长边放在等式的同一侧。"]
    readings := #[concept37]
  } #[
    pick "核对第一组" "0" #[option "5", option "3", option "0"],
    pick "核对第二组" "1" #[option "0", option "1", option "3"]
  ]

def level06 : Level := withMoves {
    id := "pm-37-6"
    title := "第 236A 关 · 腿长相同地扩大三倍"
    upstreamTitle := some "37｜应用"
    intro := "从 5、12、13 得一组斜边为 39 的三元组。先求倍率，再求扩大后三角形两直角边乘积。"
    conclusion := "面积按倍率平方变化。"
    prelude := classroom
    challenge := challenge%  :
      ∃ k : Nat, (13*k=39) ∧
      ∃ product : Nat, product=(5*k)*(12*k) ∧ product=60*k^2 := by
        pm_step k : Nat where 13*k=39 using 3
        pm_finish product : Nat where product=(5*k)*(12*k) ∧ product=60*k^2 using 540
    hints := #[hint "长度都按同一倍率放大。", correction "长度都按同一倍率放大。"]
    readings := #[concept37]
  } #[
    pick "从斜边还原倍率" "26" #[option "3", option "26", option "2"],
    pick "核对两直角边乘积" "180" #[option "180", option "60", option "540"]
  ]

def level07 : Level := withMoves {
    id := "pm-37-7"
    title := "第 235B 关 · 勾股数组能整组放大"
    upstreamTitle := some "37｜定理"
    intro := "若 a²＋b²＝c²，用同一个正整数 k 缩放三条边。证明新组也满足勾股等式。"
    conclusion := "本原组三边同时放大可以产生更多整数解。"
    prelude := classroom
    context := #["a b c k : Nat", "h : a^2+b^2=c^2"]
    challenge := challenge% (a b c k : Nat) (h : a^2+b^2=c^2) :
      (k*a)^2+(k*b)^2=(k*c)^2 := by
        have area : (k*a)^2+(k*b)^2=k^2*(a^2+b^2) := by grind
        rw [area,h]; grind
    hints := #[hint "每块正方形的面积都乘了 k²。", correction "每块正方形的面积都乘了 k²。"]
    readings := #[concept37]
  } #[
    fact "把三块面积中的共同倍率提出",
    fact "代入短边平方和再还原长边"
  ] (wrongMoves := #[{id := "other", label := "每条边都加一也必然保留关系", code := "have bad : 4^2+5^2=6^2 := by decide"}])

def world : World where
  id := "pm-37"
  title := "第37章　勾股数组"
  group := "初等数论"
  description := "原书第37章。验证平方和、约去公因数、按公式造新组。"
  prerequisites := #["pm-36"]
  levels := #[
    level01, level04, level02, level05, level07, level03, level06
  ]

end PrimaryMath.C37
