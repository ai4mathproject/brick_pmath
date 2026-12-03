import Game.Support

/-! 第24章　你来教分数 · 原书第24章。把给教师的讨论改成给同伴诊错、补图的小任务。 -/

namespace PrimaryMath.C24
open Lean4Bricks

def level01 : Level := withMoves {
    id := "pm-24-1"
    title := "第 157 关 · 什么条件才可以叫作一半"
    upstreamTitle := some "24"
    intro := "一张纸分为两片，面积分别为 a 格、b 格。向同伴说明“每片的两倍都等于整张”与“两片等大”为什么是同一条件。"
    conclusion := "只数出两片还不足以说明平分；面积相等是这里不可少的条件。"
    prelude := classroom
    context := #["a b : Nat"]
    challenge := challenge% (a b : Nat) :
      (2*a=a+b ∧ 2*b=a+b) ↔ a=b := by
        constructor
        intro halves
        omega
        intro equal
        subst b; omega
    hints := #[hint "要说明两句话等价，先从双倍面积推出两片等大，再从等大推出两片都恰占一半。", correction "要说明两句话等价，先从双倍面积推出两片等大，再从等大推出两片都恰占一半。"]
    readings := #[
      {lang := "zh", title := "开始这一章", body := "这一章请你给别人讲一道题。先找到单位“1”，再检查等分，然后把计算对应到图中的长度。用一个能推翻错误说法的小例子也能帮助同伴。"}
    ]
  } #[
    fact "从两个方向说明平分的条件",
    fact "先假定两片的两倍都是整张",
    fact "由其中一片的双倍面积消去共同部分",
    fact "反过来假定两片等大",
    fact "用同面积替换另一片再核对两式"
  ] (wrongMoves := #[{id := "other", label := "切成两片就断定它们相等", code := "have same : a=b := by omega"}])
  (previous := some "refine ⟨1, ?_⟩\ndecide +kernel")

def level02 : Level := withMoves {
    id := "pm-24-2"
    title := "第 158 关 · 帮同伴找出错误单位"
    upstreamTitle := some "24"
    intro := "同伴说 1/2＋1/3＝2/5。给他画一根六格纸条，正确结果涂几格？"
    conclusion := "先教对方怎样得到共同单位，再让他独立解释答案。"
    prelude := classroom
    challenge := challenge% :
      ∃ a : Nat, (a*2=6) ∧
      ∃ b : Nat, (b*3=6) ∧
      ∃ shaded : Nat, shaded=a+b ∧ (shaded:Rat)/6≠2/5 := by
        pm_step a : Nat where a*2=6 using 3
        pm_step b : Nat where b*3=6 using 2
        pm_finish shaded : Nat where shaded=a+b ∧ (shaded:Rat)/6≠2/5 using 5
    hints := #[hint "用同一张纸条表示同一个整体。", correction "用同一张纸条表示同一个整体。"]
  } #[
    pick "在六格纸条上涂出一半" "2" #[option "1", option "3", option "2"],
    pick "在同一整体上量三分之一" "3" #[option "2", option "3", option "1"],
    pick "用图检验相加后的说法" "2" #[option "2", option "6", option "5"]
  ]
  (previous := some "refine ⟨5, ?_⟩\ndecide +kernel")

private def concept24 : Reading where
  lang := "zh"
  title := "概念与例题 · 给解释找反例"
  body := "反例应满足原说法要求的条件，并给出不同于所声称的结果。一个例子成立，只说明那一次正确。\n\n**例**　若有人说“每两个分数的和小于一”，可以让两个分数都取 3/4。它们各小于一，和却是 3/2。"

def level03 : Level := withMoves {
    id := "pm-24-3"
    title := "第 157A 关 · 判断哪幅图能说明同一整体"
    upstreamTitle := some "24｜反例"
    intro := "甲画 8 厘米纸条的一半，乙画 12 厘米纸条的一半。若要用两图说明长度相等，先验出两段实际长度。"
    conclusion := "给同伴解释时先标单位整体和单位长度。"
    prelude := classroom
    challenge := challenge%  :
      ∃ a : Nat, (2*a=8) ∧
      ∃ b : Nat, 2*b=12 ∧ a≠b := by
        pm_step a : Nat where 2*a=8 using 4
        pm_finish b : Nat where 2*b=12 ∧ a≠b using 6
    hints := #[hint "分数相同不保证整体相同。", correction "分数相同不保证整体相同。"]
    readings := #[concept24]
  } #[
    pick "量甲的涂色段" "8" #[option "4", option "8", option "6"],
    pick "用同样的厘米量乙" "4" #[option "4", option "12", option "6"]
  ]

def level04 : Level := withMoves {
    id := "pm-24-4"
    title := "第 158A 关 · 用一个等式找出错误教法"
    upstreamTitle := some "24｜反例"
    intro := "有人提出所有分数相加都可“分子加分子，分母加分母”。选两个半份检测这条普遍说法。"
    conclusion := "一个能检查的反例足以说明教法须修改。"
    prelude := classroom
    challenge := challenge%  :
      ¬∀ a b c d : Rat, b≠0 → d≠0 → a/b+c/d=(a+c)/(b+d) := by
        intro rule
        have test := rule 1 2 1 2 (by decide +kernel) (by decide +kernel)
        exact (by decide +kernel : ¬((1/2+1/2:Rat)=(1+1)/(2+2))) test
    hints := #[hint "真正的两半要拼回一整。", correction "真正的两半要拼回一整。"]
    readings := #[concept24]
  } #[
    fact "先暂且接受所有输入都成立",
    fact "让两张牌都表示一半",
    fact "核对一整和二分之一的矛盾"
  ] (wrongMoves := #[{id := "other", label := "只验证一次正确例子就能保证这条律", code := "exact True.intro"}])

def world : World where
  id := "pm-24"
  title := "第24章　你来教分数"
  group := "分数"
  description := "原书第24章。把给教师的讨论改成给同伴诊错、补图的小任务。"
  prerequisites := #["pm-23"]
  levels := #[
    level01, level03, level02, level04
  ]

end PrimaryMath.C24
