/-! Classification on a number line. The arguments below work in any field of
characteristic zero, so no real number is coerced to a rational in these tests.
Integer coefficient lists are written in order of increasing powers. -/
namespace PMath

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

def evalIntegerPoly {K : Type} [Lean.Grind.Field K] (cs : List Int) (x : K) : K :=
  cs.foldr (fun (a : Int) (tail : K) => (a : K) + x*tail) 0

def RootEvidence {K : Type} [Lean.Grind.Field K] (cs : List Int) (x : K) : Prop :=
  cs.any (fun c => c != 0) = true ∧ evalIntegerPoly cs x = 0

instance {K : Type} [Lean.Grind.Field K] [DecidableEq K] (cs : List Int) (x : K) :
    Decidable (RootEvidence cs x) := by unfold RootEvidence; infer_instance

def Represents {K : Type} [Lean.Grind.Field K] (r : Rat) (x : K) : Prop :=
  (r.den : K)*x = (r.num : K)

def HasRatio {K : Type} [Lean.Grind.Field K] (x : K) : Prop :=
  ∃ r : Rat, Represents r x

def Algebraic {K : Type} [Lean.Grind.Field K] (x : K) : Prop :=
  ∃ cs : List Int, RootEvidence cs x

def Irrational {K : Type} [Lean.Grind.Field K] (x : K) : Prop := ¬ HasRatio x

def Transcendental {K : Type} [Lean.Grind.Field K] (x : K) : Prop := ¬ Algebraic x

theorem linearEvidence {K : Type} [Lean.Grind.Field K] {x : K} (r : Rat)
    (reading : (r.den : K)*x = (r.num : K)) : RootEvidence [-r.num, r.den] x := by
  constructor
  · simp [r.den_nz]
  · simp only [evalIntegerPoly, List.foldr, Lean.Grind.Ring.intCast_natCast]
    grind

theorem squareEvidence {K : Type} [Lean.Grind.Field K] {x : K}
    (two : x*x=2) : RootEvidence [-2,0,1] x := by
  refine ⟨by decide, ?_⟩
  simp only [evalIntegerPoly, List.foldr]
  grind

/-- Clearing a hypothetical reduced fraction for a root of X² − 2 recovers
exactly the natural-number equation disproved in level 231. -/
theorem clearSquareTwo {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    {x : K} (two : x*x=2) (r : Rat) (reading : (r.den : K)*x=(r.num : K)) :
    r.num.natAbs*r.num.natAbs = 2*(r.den*r.den) := by
  have castEq : ((r.num*r.num : Int) : K) = ((2*((r.den:Int)*r.den) : Int) : K) := by
    simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast]
    have squared := congrArg (fun t : K => t*t) reading
    grind
  have inInts : r.num*r.num = 2*((r.den:Int)*r.den) := by
    simpa using (Lean.Grind.IsCharP.intCast_ext_iff (α:=K) 0).mp castEq
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, show (2:Int).natAbs = 2 by decide] using congrArg Int.natAbs inInts

end PMath

namespace PMath

/-- Replace X by X² in ascending-order coefficients. The inserted zero slots
are exactly the odd degrees. Trailing zero coefficients are harmless. -/
def substituteSquare : List Int → List Int
  | [] => []
  | c :: cs => c :: 0 :: substituteSquare cs

theorem squareSubstitutionKeepsCoefficient (cs : List Int) :
    (substituteSquare cs).any (· != 0) = cs.any (· != 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [substituteSquare, ih]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem evalIntegerPoly_cons {K : Type} [Lean.Grind.Field K]
    (c : Int) (cs : List Int) (x : K) :
    evalIntegerPoly (c::cs) x = (c:K) + x*evalIntegerPoly cs x := rfl

theorem evalSquareSubstitution {K : Type} [Lean.Grind.Field K] (cs : List Int) (x : K) :
    evalIntegerPoly (substituteSquare cs) x = evalIntegerPoly cs (x*x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [substituteSquare, evalIntegerPoly_cons, ih]
    grind

end PMath

namespace PMath

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- Negating a reduced rational keeps its denominator and negates its numerator. -/
theorem negateReading {K : Type} [Lean.Grind.Field K] {x : K} (r : Rat)
    (reading : Represents r x) : Represents (-r) (-x) := by
  unfold Represents at *
  simp only [Rat.neg_num, Rat.neg_den, Lean.Grind.Ring.intCast_neg]
  grind

end PMath
