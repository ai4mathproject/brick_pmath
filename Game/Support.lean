import Lean4Bricks
import Game.Arithmetic
import Game.Fractions
import Game.Powers
import Game.NumberKinds
import Game.Tools

namespace PrimaryMath
open Lean4Bricks

/-- The same Lean source serves native verification and the in-browser compiler. -/
def classroom : String := String.intercalate "\n\n"
  [include_str "Tools.lean", include_str "Arithmetic.lean", include_str "Fractions.lean",
   include_str "Powers.lean", include_str "NumberKinds.lean", include_str "../数位模型.lean"]

/-- Reuse a preceding playable proof as an ordinary theorem, including its actual premises. -/
def provedEarlier (name : String) (level : Level) : String :=
  (level.challenge.theoremHeader.replace "theorem brickChallenge " ("theorem " ++ name ++ " ")) ++
  "\n" ++ String.intercalate "\n" ((level.challenge.proof.splitOn "\n").map ("  " ++ ·))

structure Move where
  label : String
  choices : Array Choice := #[]
  wrongValue : Option String := none
  deriving Inhabited

def fact (label : String) : Move := ⟨label, #[], none⟩

def pick (label wrongValue : String) (choices : Array Choice) : Move :=
  ⟨label, choices, some wrongValue⟩

def option (value : String) (label : String := value) : Choice := ⟨value,label⟩

def hint (text : String) : Hint := {text, anchor := some "stage", trigger := some "help"}
def correction (text : String) : Hint := {text, anchor := some "workspace", trigger := some "error"}

/-- Source of a brick comes from its line in the checked route. Only the chosen
witness becomes editable. `核验.mjs` verifies each route and each intermediate goal. -/
def withMoves (lesson : Level) (moves : Array Move) (wrongMoves : Array Brick := #[])
    (alternatives : Array (Array String) := #[]) (previous : Option String := none) : Level := Id.run do
  let lines := (lesson.challenge.proof.splitOn "\n").toArray
  if moves.size != lines.size then
    panic! s!"{lesson.id}: every proof step needs its own move"
  let mut bricks : Array Brick := #[]
  let mut invalid := lesson.fixtures.invalid ++ wrongMoves.map (·.code)
  for i in [:moves.size] do
    let move := moves[i]!
    let line := lines[i]!
    match move.wrongValue with
    | none =>
      bricks := bricks.push {id := s!"reason-{i+1}", label := move.label, code := line}
    | some wrong =>
      let parts := line.splitOn " using "
      if parts.length != 2 then panic! s!"{lesson.id}: expected one editable witness at step {i+1}"
      let before := parts.head! ++ " using "
      bricks := bricks.push {
        id := s!"move-{i+1}", label := move.label, code := before ++ "{arg}", args := some move.choices
      }
      let attempt := (lines.extract 0 i).push (before ++ wrong)
      invalid := invalid.push (String.intercalate "\n" attempt.toList)
  let mut valid : Array String := lesson.fixtures.valid
  for values in alternatives do
    if values.size != bricks.size then panic! s!"{lesson.id}: incomplete alternative route"
    let steps := (bricks.zip values).map fun (b,v) => b.code.replace "{arg}" v
    valid := valid.push (String.intercalate "\n" steps.toList)
  let cards := bricks ++ wrongMoves
  let palette := if moves.all (·.choices.isEmpty) then cards.qsort (fun a b => a.label < b.label) else cards
  let updates := previous.toList.map fun old => (old, lesson.challenge.proof)
  return {lesson with blocks := palette, fixtures := {valid, invalid}, completedDraftUpdates := updates}

/-- A genuinely different worked method for the very same challenge. Each
label names one mathematical action and its code is one playable tactic. -/
structure SolutionMethod where
  name : String
  tip : String
  steps : Array (String × String)

/-- Add alternate routes without forcing their lengths or sequence of bricks to
match the primary route. Reuse identical actions already present in the palette. -/
def withMethods (lesson : Level) (firstName firstTip : String)
    (methods : Array SolutionMethod) : Level := Id.run do
  let mut blocks : Array Brick := lesson.blocks
  let mut valid : Array String := lesson.fixtures.valid
  let mut readings := lesson.readings.push {lang := "zh", title := "解法 · " ++ firstName, body := firstTip}
  for method in methods do
    let route := valid.size + 2
    for i in [:method.steps.size] do
      let (label, code) := method.steps[i]!
      unless blocks.any (fun b => b.code == code && b.label == label) do
        blocks := blocks.push {id := s!"method-{route}-{i+1}", label, code}
    valid := valid.push (String.intercalate "\n" (method.steps.map Prod.snd).toList)
    readings := readings.push {lang := "zh", title := "解法 · " ++ method.name, body := method.tip}
  return {lesson with blocks := blocks, readings := readings, fixtures := {valid := valid, invalid := lesson.fixtures.invalid}}

end PrimaryMath
