/-! A checked arithmetic move records the player's quantity in the local Lean context.
The next move can use that value, including when the player chose a different
valid common denominator, decomposition, or mathematical expression. -/

macro "pm_step " x:ident " : " ty:term " where " condition:term " using " v:term : tactic =>
  `(tactic| (
    let $x : $ty := $v
    refine ⟨$x, (show $condition by decide +kernel), ?_⟩))

macro "pm_finish " x:ident " : " ty:term " where " condition:term " using " v:term : tactic =>
  `(tactic| (
    let $x : $ty := $v
    exact ⟨$x, (show $condition by decide +kernel)⟩))

/-- Replace a concrete arithmetic expression inside the current target. The learner
chooses the replacement; its exact value is checked before the rewrite. -/
macro "pm_rewrite " before:term " using " after:term : tactic =>
  `(tactic| rewrite [show $before = $after by decide +kernel])
