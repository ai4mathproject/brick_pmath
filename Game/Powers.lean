/-! Exact certificates for primary-school roots and rational logarithm readings.
For a log card with exponent m/d, we check x^d = b^m. Keeping the two counts
separate lets a learner refine a scale before comparing or adding readings. -/
namespace PMath

structure LogCard (base value : Rat) (num : Int) (den : Nat) : Prop where
  basePos : 0 < base
  baseNotOne : base ≠ 1
  valuePos : 0 < value
  denPos : 0 < den
  power : value ^ den = base ^ num

instance (b x : Rat) (p : Int) (q : Nat) : Decidable (LogCard b x p q) :=
  decidable_of_iff (0<b ∧ b≠1 ∧ 0<x ∧ 0<q ∧ x^q=b^p)
    ⟨fun ⟨hb,h₁,hx,hq,eq⟩ => ⟨hb,h₁,hx,hq,eq⟩,
     fun h => ⟨h.basePos,h.baseNotOne,h.valuePos,h.denPos,h.power⟩⟩

theorem LogCard.withValue {b x : Rat} {p : Int} {q : Nat} (h : LogCard b x p q)
    {y : Rat} {n : Int} (pos : 0<y) (eq : y^q=b^n) : LogCard b y n q :=
  ⟨h.basePos, h.baseNotOne, pos, h.denPos, eq⟩


theorem productPower (x y : Rat) (n : Nat) : (x*y)^n = x^n * y^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, ih, Rat.pow_succ, Rat.pow_succ]
    grind

theorem quotientPower (x y : Rat) (hy : 0 < y) (n : Nat) :
    (x/y)^n = x^n / y^n := by
  have nz : y^n ≠ 0 := Rat.ne_of_gt (Rat.pow_pos hy)
  have restore : (x/y)^n * y^n = x^n := by
    rw [← productPower, Rat.div_mul_cancel (Rat.ne_of_gt hy)]
  rw [← restore, Rat.mul_div_cancel nz]

theorem appendFactors (b : Rat) (m n : Nat) : b^(m+n) = b^m * b^n := by
  induction n with
  | zero => simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ b n, Rat.mul_assoc]

theorem repeatBlock (b : Rat) (m n : Nat) : b^(m*n) = (b^m)^n := by
  induction n with
  | zero => simp only [Nat.mul_zero, Rat.pow_zero]
  | succ n ih => rw [Nat.mul_succ, appendFactors, ih, Rat.pow_succ]

theorem repeatIntegerPower {b : Rat} (hb : b ≠ 0) (m : Int) (k : Nat) :
    (b^m)^k = b^(m*(k : Int)) := by
  induction k with
  | zero => simp only [Int.natCast_zero, Int.mul_zero, Rat.pow_zero, Rat.zpow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, ih, Int.natCast_succ, Int.mul_add, Int.mul_one, Rat.zpow_add hb]

/-- Replacing m/d by (mk)/(dk) raises the checking equation to the kth power. -/
theorem LogCard.refineScale {b x : Rat} {m : Int} {d : Nat}
    (h : LogCard b x m d) (k : Nat) (hk : 0 < k) : LogCard b x (m*k) (d*k) := by
  refine ⟨h.basePos, h.baseNotOne, h.valuePos, Nat.mul_pos h.denPos hk, ?_⟩
  rw [repeatBlock x, h.power, repeatIntegerPower (Rat.ne_of_gt h.basePos)]

/-- A strictly increasing sequence indexed by integers cannot visit one value twice. -/
private theorem distinctSteps (f : Int → Rat) (step : ∀ z, f z < f (z+1))
    (i j : Int) (same : f i = f j) : i=j := by
  have later (a : Int) (n : Nat) : f a < f (a + 1 + (n:Int)) := by
    induction n with
    | zero => simpa using step a
    | succ n ih =>
      have next := step (a+1+(n:Int))
      rw [Int.natCast_succ, ← Int.add_assoc]
      grind
  have impossible (a c : Int) (lt : a<c) (eq : f a=f c) : False := by
    have h := later a (c-a-1).toNat
    have dest : a+1+((c-a-1).toNat:Int)=c := by omega
    rw [dest,eq] at h
    exact Rat.lt_irrefl h
  by_cases lt : i<j
  · exact False.elim (impossible i j lt same)
  · by_cases gt : j<i
    · exact False.elim (impossible j i gt same.symm)
    · omega

theorem exponentUnique {b : Rat} (pos : 0<b) (notOne : b≠1)
    {i j : Int} (same : b^i=b^j) : i=j := by
  by_cases up : 1<b
  · apply distinctSteps (fun z => b^z) _ i j same
    intro z
    have h := Rat.mul_lt_mul_of_pos_left up (Rat.zpow_pos (n:=z) pos)
    simpa only [Rat.zpow_add_one (Rat.ne_of_gt pos), Rat.mul_one] using h
  · have down : b<1 := by grind
    apply distinctSteps (fun z => -(b^z)) _ i j (congrArg Neg.neg same)
    intro z
    have h := Rat.mul_lt_mul_of_pos_left down (Rat.zpow_pos (n:=z) pos)
    rw [Rat.mul_one] at h
    change -(b^z) < -(b^(z+1))
    rw [Rat.zpow_add_one (Rat.ne_of_gt pos)]
    grind

private theorem squarePositive (t : Rat) (ht : t≠0) : 0<t*t := by
  by_cases h : 0<t
  · exact Rat.mul_pos h h
  · have neg : 0 < -t := by grind
    have h := Rat.mul_pos neg neg
    grind

theorem squareNonneg (t : Rat) : 0≤t^2 := by
  by_cases h : t=0
  · subst t; decide +kernel
  · have := squarePositive t h
    grind

/-- Four times the second factor is the sum of the square of the difference
and three times the square of the sum. The first is positive for distinct inputs. -/
theorem cubeFactorPositive (x y : Rat) (ne : x≠y) : 0<x^2+x*y+y^2 := by
  have pos := squarePositive (x-y) (by grind)
  have nonneg := squareNonneg (x+y)
  have pieces : 4*(x^2+x*y+y^2)=(x-y)*(x-y)+3*(x+y)^2 := by grind
  grind

theorem integerPowerOfPower {b : Rat} (hb : b≠0) (m k : Int) :
    (b^m)^k = b^(m*k) := by
  cases k with
  | ofNat n => exact repeatIntegerPower hb m n
  | negSucc n =>
    change (b^m)^(-(n+1 : Nat) : Int) = b^(m*(-(n+1 : Nat) : Int))
    rw [Rat.zpow_neg, Rat.zpow_natCast, repeatIntegerPower hb, Int.mul_neg, Rat.zpow_neg]

theorem swapPowers {x : Rat} (pos : 0<x) (k : Int) (d : Nat) :
    (x^k)^d = (x^d)^k := by
  have nz := Rat.ne_of_gt pos
  change (x^k)^d = (x^(d:Int))^k
  rw [repeatIntegerPower nz, integerPowerOfPower nz, Int.mul_comm]

end PMath

namespace PMath

/-- Exact root predicates on rational candidates; bracketing an irrational root
does not require constructing a rational value for that root. -/
abbrev SquareRootOf (value candidate : Rat) : Prop := candidate^2 = value
abbrev PrincipalRootOf (value candidate : Rat) : Prop :=
  0 ≤ candidate ∧ SquareRootOf value candidate
abbrev CubeRootOf (value candidate : Rat) : Prop := candidate^3 = value

end PMath
