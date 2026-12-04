import Lean
set_option maxRecDepth 8000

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


/-! Definitions used by the student challenges. Digits in `readsAs` are written
from most to least significant, just as on a printed card. -/

namespace PMath

def readIn (base : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun value digit => base * value + digit) 0

def readsAs (base : Nat) (digits : List Nat) (value : Nat) : Prop :=
  2 ≤ base ∧ digits ≠ [] ∧ (digits = [0] ∨ digits.head? ≠ some 0) ∧
    digits.all (fun d => d < base) = true ∧ readIn base digits = value

instance (b : Nat) (ds : List Nat) (n : Nat) : Decidable (readsAs b ds n) := by
  unfold readsAs
  infer_instance

/-- In written order, the number of digits to the right of a digit is its exponent. -/
def decimalTerms : List Nat → List Nat
  | [] => []
  | d :: ds => d * 10^ds.length :: decimalTerms ds

private theorem decimalWithPrefix (ds : List Nat) (p : Nat) :
    ds.foldl (fun n d => 10*n+d) p = p*10^ds.length + (decimalTerms ds).sum := by
  induction ds generalizing p with
  | nil => simp [decimalTerms]
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons, decimalTerms, List.sum_cons]
    rw [ih, Nat.pow_succ, Nat.add_mul]
    ac_rfl

/-- Reading the card gives the sum of every digit times its place value. -/
theorem decimalExpansion (ds : List Nat) : readIn 10 ds = (decimalTerms ds).sum := by
  simpa [readIn] using decimalWithPrefix ds 0

/-- Remainder after producing `places` further digits in decimal long division. -/
def remainderAt (d start places : Nat) : Nat := (start * 10^places) % d

/-- The return must be the first one. A period of length zero is excluded. -/
def firstReturn (d start len : Nat) : Prop :=
  0 < start ∧ start < d ∧ 0 < len ∧ remainderAt d start len = start ∧
    ∀ i : Fin (len-1), remainderAt d start (i.val+1) ≠ start

instance (d r k : Nat) : Decidable (firstReturn d r k) := by unfold firstReturn; infer_instance

def prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (prime p) := by unfold prime; infer_instance

def factors (n : Nat) (xs : List Nat) : Prop :=
  xs.prod = n ∧ xs.all (fun p => decide (prime p)) = true

instance (n : Nat) (xs : List Nat) : Decidable (factors n xs) := by unfold factors; infer_instance

theorem primeDivisor {p d : Nat} (hp : prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  have bound := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) hd
  by_cases h : d < p
  · exact Or.inl (hp.2 ⟨d,h⟩ hd)
  · exact Or.inr (by omega)

theorem primeDvdMul {p a b : Nat} (hp : prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have g := primeDivisor hp (Nat.gcd_dvd_left p a)
    have cop : Nat.Coprime p a := g.resolve_right (fun eq => ha (eq ▸ Nat.gcd_dvd_right p a))
    exact Or.inr (cop.dvd_of_dvd_mul_left h)

/-- A nonprime greater than one has two proper factors, each greater than one. -/
theorem splitComposite (n : Nat) (hn : 1 < n) (hc : ¬ prime n) :
    ∃ a b, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ a*b=n := by
  classical
  have witness : ∃ d : Fin n, d.val ∣ n ∧ d.val ≠ 1 := by
    apply Classical.byContradiction
    intro nope
    apply hc
    refine ⟨hn, fun d hd => ?_⟩
    exact Classical.byContradiction (fun ne => nope ⟨d, hd, ne⟩)
  obtain ⟨d, divides, ne⟩ := witness
  have dp := Nat.pos_of_dvd_of_pos divides (by omega)
  obtain ⟨b, eq⟩ := divides
  have db := d.isLt
  have apos : 1 < d.val := by omega
  have bpos : 1 < b := by
    cases b with
    | zero => simp at eq; omega
    | succ b => cases b with
      | zero => simp at eq; omega
      | succ b => omega
  have lt := Nat.mul_lt_mul_of_pos_right apos (by omega : 0 < b)
  simp only [Nat.one_mul] at lt
  exact ⟨d.val, b, apos, db, bpos, by omega, eq.symm⟩

theorem oneFactor {p : Nat} (h : prime p) : factors p [p] := by simp [factors, h]

theorem joinFactors {a b : Nat} {xs ys : List Nat} (hx : factors a xs) (hy : factors b ys) :
    factors (a*b) (xs++ys) := by
  exact ⟨by rw [List.prod_append, hx.1, hy.1], by simp [List.all_append, hx.2, hy.2]⟩

theorem matchPrime {p : Nat} (hp : prime p) (ys : List Nat)
    (good : ys.all (fun a => decide (prime a)) = true) (divides : p ∣ ys.prod) : p ∈ ys := by
  induction ys with
  | nil =>
    have hp1 : p=1 := Nat.eq_one_of_dvd_one divides
    have := hp.1
    omega
  | cons a tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at good
    rcases primeDvdMul hp divides with ha | ht
    · have eq := (primeDivisor good.1 ha).resolve_left (by have := hp.1; omega)
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih good.2 ht)

theorem allAfterErase {ys : List Nat} {p : Nat} (good : ys.all (fun a => decide (prime a)) = true) :
    (ys.erase p).all (fun a => decide (prime a)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  exact fun a h => good a (List.mem_of_mem_erase h)

/-- If a nonempty list contains primes only, its product is greater than one. -/
theorem productLarge {p : Nat} {ps : List Nat} (good : (p::ps).all (fun a => decide (prime a)) = true) :
    1 < (p::ps).prod := by
  have pos : ∀ xs : List Nat, xs.all (fun a => decide (prime a)) = true → 0 < xs.prod := by
    intro xs
    induction xs with
    | nil => intro; decide
    | cons a as ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.mul_pos (Nat.zero_lt_of_lt h.1.1) (ih h.2)
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at good
  have := Nat.mul_le_mul_left p (pos ps good.2)
  simp only [Nat.mul_one] at this
  simpa only [List.prod_cons] using Nat.lt_of_lt_of_le good.1.1 this

/-- Matching equal prime products leaves equal products after deleting one copy. -/
theorem cancelMatched {p : Nat} {ps qs : List Nat} (hp : prime p)
    (member : p ∈ qs) (eq : (p::ps).prod=qs.prod) : ps.prod=(qs.erase p).prod := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hp.1)
  exact eq.trans (List.perm_cons_erase member).prod_nat

theorem evenOfEvenSquare (a : Nat) (h : 2 ∣ a*a) : 2 ∣ a := by
  exact (primeDvdMul (by decide +kernel : prime 2) h).elim id id

theorem twoSquareOther {a b k : Nat} (h : a*a=2*(b*b)) (ha : a=2*k) :
    2 ∣ b*b := by
  refine ⟨k*k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    2*(b*b) = a*a := h.symm
    _ = (2*k)*(2*k) := by rw [ha]
    _ = 2*(2*(k*k)) := by ac_rfl

end PMath

namespace PMath

/-- Keep both written digits of a fraction, so that the lowest-terms task can
distinguish a correct value from the requested reduced representation. -/
def lowest (pair : Nat × Nat) (x : Rat) : Prop :=
  0 < pair.2 ∧ Nat.Coprime pair.1 pair.2 ∧ (pair.1 : Rat) / pair.2 = x

instance (pair : Nat × Nat) (x : Rat) : Decidable (lowest pair x) := by
  unfold lowest
  infer_instance

end PMath

namespace PMath

abbrev primeList (xs : List Nat) := xs.all (fun p => decide (prime p)) = true

theorem unconsPrimes {p : Nat} {xs : List Nat} (h : primeList (p::xs)) :
    prime p ∧ primeList xs := by simpa [primeList] using h

theorem emptyOfProductOne {xs : List Nat} (h : primeList xs) (one : xs.prod=1) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    have large := productLarge h
    omega

theorem dividesOtherProduct {p : Nat} {ps qs : List Nat} (h : (p::ps).prod=qs.prod) :
    p ∣ qs.prod := by rw [← h]; exact ⟨ps.prod, rfl⟩

theorem factorProductPos {xs : List Nat} (good : primeList xs) : 0<xs.prod := by
  cases xs with
  | nil => decide
  | cons p tail => exact Nat.zero_lt_of_lt (productLarge good)

theorem primeFromFactors {n : Nat} (hn : 1<n) {xs : List Nat} (hs : factors n xs) :
    ∃ p, prime p ∧ p∣n := by
  cases xs with
  | nil => have eq : 1=n := hs.1; omega
  | cons p ps => exact ⟨p, (unconsPrimes hs.2).1, ps.prod, hs.1.symm⟩

theorem dividesProductOfMember {p : Nat} {xs : List Nat} (h : p∈xs) : p∣xs.prod := by
  exact ⟨(xs.erase p).prod, (List.perm_cons_erase h).prod_nat⟩

end PMath

namespace PMath

/-- Every power of ten has digit sum one; the same fact follows by multiplying
the preceding power by ten, which is one modulo three. -/
theorem powTenModThree (k : Nat) : 10^k%3=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

end PMath

namespace PMath

/-- The answer and the successive remainders, including the final zero when a
division is performed. The second input strictly decreases on every recursion. -/
def euclidRun (a b : Nat) : Nat × List Nat :=
  if _stop : b = 0 then (a, [])
  else
    let tail := euclidRun b (a % b)
    (tail.1, (a % b) :: tail.2)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _stop)

theorem euclidStop (a : Nat) : euclidRun a 0 = (a, []) := by
  rw [euclidRun]; simp

theorem euclidNext (a b : Nat) (positive : 0 < b) :
    (euclidRun a b).1 = (euclidRun b (a%b)).1 := by
  rw [euclidRun.eq_def a b]; simp [Nat.ne_of_gt positive]

/-- Remove every copy of p from a prime list. The remaining product is p-free. -/
theorem splitPrimeCards {p : Nat} (hp : prime p) (xs : List Nat) (good : primeList xs) :
    ∃ rest, xs.prod = p^(xs.count p)*rest ∧ ¬ p∣rest := by
  induction xs with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    intro divides
    have one := Nat.eq_one_of_dvd_one divides
    have := hp.1
    omega
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := unconsPrimes good
    obtain ⟨r, product, clean⟩ := ih hs
    by_cases hit : a=p
    · subst a
      refine ⟨r, ?_, clean⟩
      rw [List.prod_cons, List.count_cons_self, Nat.pow_succ, product]; ac_rfl
    · refine ⟨a*r, ?_, ?_⟩
      · rw [List.prod_cons, List.count_cons_of_ne hit, product]; ac_rfl
      · intro divides
        rcases primeDvdMul hp divides with bad | bad
        · have same := (primeDivisor ha bad).resolve_left (by have := hp.1; omega)
          exact hit same.symm
        · exact clean bad

theorem powerFits {p r : Nat} (hp : prime p) (absent : ¬p∣r) (i k : Nat) :
    p^k ∣ p^i*r ↔ k≤i := by
  constructor
  · intro fits
    apply Classical.byContradiction
    intro bigger
    have next := Nat.dvd_trans (Nat.pow_dvd_pow p (show i+1≤k by omega)) fits
    rw [Nat.pow_succ] at next
    exact absent ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (Nat.zero_lt_of_lt hp.1))).mp next)
  · intro le
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p le) r

theorem countTest {a p : Nat} {xs : List Nat} (hp : prime p) (cards : factors a xs) (k : Nat) :
    p^k∣a ↔ k≤xs.count p := by
  obtain ⟨r, eq, clean⟩ := splitPrimeCards hp xs cards.2
  rw [←cards.1, eq]
  exact powerFits hp clean _ k

/-- One common multiple whose p-exponent is exactly the larger count. Only
p-free remainders are multiplied. This bounds the exponent in the LCM. -/
theorem capForCommonMultiple {a b p : Nat} {xs ys : List Nat}
    (hp : prime p) (hx : factors a xs) (hy : factors b ys) :
    ∃ m, a∣m ∧ b∣m ∧ ∀ k, p^k∣m ↔ k≤max (xs.count p) (ys.count p) := by
  obtain ⟨u, hu, cleanU⟩ := splitPrimeCards hp xs hx.2
  obtain ⟨v, hv, cleanV⟩ := splitPrimeCards hp ys hy.2
  let top := max (xs.count p) (ys.count p)
  refine ⟨p^top*(u*v), ?_, ?_, ?_⟩
  · rw [←hx.1, hu]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (Nat.le_max_left ..)) (Nat.dvd_mul_right u v)
  · rw [←hy.1, hv]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (Nat.le_max_right ..)) (Nat.dvd_mul_left v u)
  · exact fun k => powerFits hp (fun h => (primeDvdMul hp h).elim cleanU cleanV) top k

end PMath

namespace PMath

/-- Divisibility certificates also give the greatest divisor and the least
positive multiple for positive inputs. -/
def GcdAnswer (a b g : Nat) : Prop := g∣a ∧ g∣b ∧ ∀ d, d∣a → d∣b → d∣g

def LcmAnswer (a b l : Nat) : Prop := a∣l ∧ b∣l ∧ ∀ m, a∣m → b∣m → l∣m

theorem gcdCertificate (a b : Nat) : GcdAnswer a b (Nat.gcd a b) :=
  ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, fun _ => Nat.dvd_gcd⟩

theorem lcmCertificate (a b : Nat) : LcmAnswer a b (Nat.lcm a b) :=
  ⟨Nat.dvd_lcm_left a b, Nat.dvd_lcm_right a b, fun _ => Nat.lcm_dvd⟩

end PMath

namespace PMath

/-- Restoring the dividend proves that the old and new pair have the same gcd. -/
theorem gcdRecord {a b q r : Nat} (row : a=b*q+r) : Nat.gcd a b=Nat.gcd b r := by
  obtain ⟨ha,hb⟩ := Nat.gcd_dvd a b
  obtain ⟨kb,kr⟩ := Nat.gcd_dvd b r
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd hb ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hb q)).mpr (row ▸ ha))
  · exact Nat.dvd_gcd (row ▸ Nat.dvd_add (Nat.dvd_mul_right_of_dvd kb q) kr) kb

end PMath

namespace PMath

/-- Adding two equal-length rows by matching columns gives their combined sum. -/
theorem addRowSums (xs : List Nat) (second : Nat → Nat) :
    xs.sum+(xs.map second).sum=(xs.map (fun x => x+second x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem backwardsRow (n : Nat) :
    (List.range (n+1)).reverse=(List.range (n+1)).map (fun i => n-i) := by
  calc
    _ = (List.range' 0 (n+1)).reverse := congrArg List.reverse List.range_eq_range'
    _ = _ := by simpa using (List.reverse_range' (s:=0) (n:=n+1))

end PMath


/-! Number-line certificates for the primary-school fraction worlds. A zero
denominator never supplies a mark, including when the numerator is zero. -/
namespace PMath

/-- At position x on the number line, measuring in q-ths counts p ticks. -/
def Mark (p q : Nat) (x : Rat) : Prop :=
  0 < q ∧ x * (q : Rat) = (p : Rat)

instance (p q : Nat) (x : Rat) : Decidable (Mark p q x) := by
  unfold Mark
  infer_instance

theorem positiveScale {q : Nat} (h : 0 < q) : (0 : Rat) < q :=
  Rat.natCast_lt_natCast.mpr h

theorem nonzeroScale {q : Nat} (h : 0 < q) : (q : Rat) ≠ 0 := by
  exact fun eq => Nat.ne_of_gt h (Rat.natCast_eq_zero_iff.mp eq)

theorem readMark {p q : Nat} {x : Rat} (h : Mark p q x) : x = (p : Rat) / q := by
  rw [← h.2, Rat.mul_div_cancel (nonzeroScale h.1)]

theorem countDifference {m n : Nat} (fits : n ≤ m) :
    ((m - n : Nat) : Rat) = (m : Rat) - n := by
  apply Rat.add_right_cancel (n : Rat)
  rw [← Rat.natCast_add, Nat.sub_add_cancel fits, Rat.sub_add_cancel]

theorem differenceTimes (x y u : Rat) : (x-y)*u = x*u-y*u := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

/-- A number of q-ths measured on a finer kq-grid. -/
theorem moreTicks {p q : Nat} {x : Rat} (mark : Mark p q x) (k : Nat) :
    x * ((q*k : Nat) : Rat) = ((p*k : Nat) : Rat) := by
  rw [Rat.natCast_mul, ← Rat.mul_assoc, mark.2, Rat.natCast_mul]

/-- Express three arbitrary rational values in one unit before invoking the
integer laws on their tick counts. The shared scale is the product of their denominators. -/
theorem threeOnOneGrid (x y z : Rat) :
    ∃ (q : Nat) (a b c : Int), 0 < q ∧ x = mkRat a q ∧ y = mkRat b q ∧ z = mkRat c q := by
  let q := x.den * (y.den*z.den)
  refine ⟨q, x.num*(y.den*z.den : Nat), y.num*(x.den*z.den : Nat),
    z.num*(x.den*y.den : Nat), Nat.mul_pos x.den_pos (Nat.mul_pos y.den_pos z.den_pos), ?_, ?_, ?_⟩
  · exact (Rat.mkRat_mul_right (Nat.mul_ne_zero y.den_nz z.den_nz) |>.trans (Rat.mkRat_self x)).symm
  · have arrange : q = y.den*(x.den*z.den) := by dsimp [q]; ac_rfl
    rw [arrange, Rat.mkRat_mul_right (Nat.mul_ne_zero x.den_nz z.den_nz), Rat.mkRat_self]
  · have arrange : q = z.den*(x.den*y.den) := by dsimp [q]; ac_rfl
    rw [arrange, Rat.mkRat_mul_right (Nat.mul_ne_zero x.den_nz y.den_nz), Rat.mkRat_self]

/-- On a common grid, joining two segments adds their tick counts. -/
theorem joinTicks (a b : Int) {q : Nat} (hq : 0 < q) :
    mkRat a q + mkRat b q = mkRat (a+b) q := by
  rw [Rat.mkRat_add_mkRat a b (Nat.ne_of_gt hq) (Nat.ne_of_gt hq),
      ← Int.add_mul, Rat.mkRat_mul_right (Nat.ne_of_gt hq)]

end PMath

namespace PMath

/-- Regroup four factors when counting the rows and columns of a fraction rectangle. -/
theorem groupRectangle (a b c d : Rat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b c d, Rat.mul_comm b c, Rat.mul_assoc c b d,
      ← Rat.mul_assoc a c (b*d)]

end PMath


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


-- 计算用的数位列表从个位往左读。空列表代表零，显示时写作 0。
namespace PMath

abbrev Digit := Fin 10

def value : List Digit → Nat
  | [] => 0
  | u :: left => 10 * value left + u.val

def standard : List Digit → Prop
  | [] => True
  | u :: left => 0 < value (u :: left) ∧ standard left

def digitSum : List Digit → Nat
  | [] => 0
  | u :: left => digitSum left + u.val

theorem units (u : Digit) (left : List Digit) : value (u :: left) % 10 = u.val := by
  simp only [value]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt u.isLt]

theorem tens (u : Digit) (left : List Digit) : value (u :: left) / 10 = value left := by
  simp only [value]
  rw [Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt u.isLt, Nat.add_zero]

theorem existsDigits (n : Nat) : ∃ ds, standard ds ∧ value ds = n := by
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    by_cases hz : n = 0
    · exact ⟨[], trivial, hz.symm⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero hz
      obtain ⟨left, good, eqn⟩ := smaller (n/10) (Nat.div_lt_self hn (by decide))
      let u : Digit := ⟨n%10, Nat.mod_lt _ (by decide)⟩
      have restore : value (u :: left) = n := by
        change 10 * value left + n%10 = n
        rw [eqn, Nat.add_comm, Nat.mod_add_div]
      exact ⟨u :: left, ⟨restore ▸ hn, good⟩, restore⟩

theorem uniqueDigits (a b : List Digit) (ha : standard a) (hb : standard b)
    (same : value a = value b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons v vs => exact False.elim ((Nat.ne_of_gt hb.1) same.symm)
  | cons u us ih =>
    cases b with
    | nil => exact False.elim ((Nat.ne_of_gt ha.1) same)
    | cons v vs =>
      have endDigit : u = v := Fin.ext (by
        rw [← units u us, ← units v vs, same])
      have leftValue : value us = value vs := by
        rw [← tens u us, ← tens v vs, same]
      rw [endDigit, ih vs ha.2 hb.2 leftValue]

theorem digitTest (m : Nat) (base : 10 % m = 1 % m) (ds : List Digit) :
    value ds % m = digitSum ds % m := by
  induction ds with
  | nil => rfl
  | cons u left ih =>
    simp only [value, digitSum]
    rw [Nat.add_mod, Nat.mul_mod, base, ih, ← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod]

end PMath


/- 第 1 关 · 把十格盒装满 · 参考解 -/
example :
      ∃ gap : Nat, (9+gap=10) ∧
      ∃ full : Nat, full=9+gap := by
  pm_step gap : Nat where 9+gap=10 using 1
  pm_finish full : Nat where full=9+gap using 10

/- 第 1A 关 · 402 退位时，那个十去了哪里 · 参考解 -/
example :
    ∃ opened : Nat × Nat, (opened.1 + 1 = 4 ∧ 100*opened.1 + 10*opened.2 + 2 = 402) ∧
    ∃ loose : Nat × Nat, (loose.1 + 1 = opened.2 ∧ loose.2 = 2 + 10 ∧
      100*opened.1 + 10*loose.1 + loose.2 = 402) ∧
    ∃ extra : Nat, 402 + extra = 100*opened.1 + 10*opened.2 + loose.2 := by
  pm_step opened : Nat × Nat where opened.1 + 1 = 4 ∧ 100*opened.1 + 10*opened.2 + 2 = 402 using (3,10)
  pm_step loose : Nat × Nat where loose.1 + 1 = opened.2 ∧ loose.2 = 2 + 10 ∧ 100*opened.1 + 10*loose.1 + loose.2 = 402 using (9,12)
  pm_finish extra : Nat where 402 + extra = 100*opened.1 + 10*opened.2 + loose.2 using 10

/- 第 1B 关 · 好几种拆法，几种写法 · 参考解 -/
example :
    ∃ ledger : List Nat, (ledger.head? ≠ some 0 ∧ PMath.readIn 10 ledger = 402 ∧
      ¬ PMath.readsAs 10 ledger 402) ∧
    ∃ digits : List Nat, (PMath.readsAs 10 digits (PMath.readIn 10 ledger)) ∧
    ∃ zero : List Nat, PMath.readsAs 10 zero 0 := by
  pm_step ledger : List Nat where ledger.head? ≠ some 0 ∧ PMath.readIn 10 ledger = 402 ∧ ¬ PMath.readsAs 10 ledger 402 using [3,9,12]
  pm_step digits : List Nat where PMath.readsAs 10 digits (PMath.readIn 10 ledger) using [4,0,2]
  pm_finish zero : List Nat where PMath.readsAs 10 zero 0 using [0]

/- 第 1C 关 · 对调两位，差里为什么有九 · 参考解 -/
example :
    ∃ pairs : Nat, (pairs + 2 = 5) ∧
    ∃ gap : Nat, (52 = 25 + gap ∧ gap = pairs*9) ∧
    ∀ b d : Nat, 10*(b+d)+b = 10*b+(b+d)+9*d := by
  pm_step pairs : Nat where pairs + 2 = 5 using 3
  pm_step gap : Nat where 52 = 25 + gap ∧ gap = pairs*9 using pairs*9
  intro b d
  rw [Nat.mul_add]
  omega

/- 第 1D 关 · 一批铅笔怎样记成一串数字 · 参考解 -/
example :
    ∃ loose : Nat × Nat, (10*loose.1+loose.2 = 23*10+16 ∧ loose.2 < 10) ∧
    ∃ packed : Nat × Nat, (10*packed.1+packed.2 = loose.1 ∧ packed.2 < 10) ∧
    ∃ ds : List Nat, ds = [packed.1,packed.2,loose.2] ∧ PMath.readsAs 10 ds (23*10+16) := by
  pm_step loose : Nat × Nat where 10*loose.1+loose.2 = 23*10+16 ∧ loose.2 < 10 using (24,6)
  pm_step packed : Nat × Nat where 10*packed.1+packed.2 = loose.1 ∧ packed.2 < 10 using (2,4)
  pm_finish ds : List Nat where ds = [packed.1,packed.2,loose.2] ∧ PMath.readsAs 10 ds (23*10+16) using [2,4,6]

/- 第 1E 关 · 507 中的零在记录什么 · 参考解 -/
example :
    ∃ total : Nat, (total = PMath.readIn 10 [6,0,8]) ∧
    ∃ ds : List Nat, (PMath.readsAs 10 ds total) ∧
    ∃ parts : Nat × Nat, parts.1 = 6*100 ∧ parts.2 = 6*10 := by
  pm_step total : Nat where total = PMath.readIn 10 [6,0,8] using 6*100+0*10+8*1
  pm_step ds : List Nat where PMath.readsAs 10 ds total using [6,0,8]
  pm_finish parts : Nat × Nat where parts.1 = 6*100 ∧ parts.2 = 6*10 using (600,60)

/- 第 1F 关 · 怎样把任意长的数读回去 · 参考解 -/
example :
    ∃ contribution : Nat, (contribution = 3*10^2) ∧
    ∃ ds : List Nat, (PMath.readsAs 10 ds (4*10^3 + contribution + 6*10^0)) ∧
    ∀ (digits : List Nat) (n : Nat), PMath.readsAs 10 digits n → n = (PMath.decimalTerms digits).sum := by
  pm_step contribution : Nat where contribution = 3*10^2 using 3*10^2
  pm_step ds : List Nat where PMath.readsAs 10 ds (4*10^3 + contribution + 6*10^0) using [4,3,0,6]
  intro digits n standard
  exact standard.2.2.2.2.symm.trans (PMath.decimalExpansion digits)

/- 第 2 关 · 十三颗怎样装盒 · 参考解 -/
example :
      ∃ boxes : Nat, (boxes*10≤13 ∧ 13<(boxes+1)*10) ∧
      ∃ loose : Nat, 10*boxes+loose=13 ∧ loose<10 := by
  pm_step boxes : Nat where boxes*10≤13 ∧ 13<(boxes+1)*10 using 1
  pm_finish loose : Nat where 10*boxes+loose=13 ∧ loose<10 using 3

/- 第 2A 关 · 一捆作为一个计数单位 · 参考解 -/
example :
      ∃ bundles : Nat, (10*bundles≤17 ∧ 17<10*(bundles+1)) ∧
      ∃ loose : Nat, bundles*10+loose=17 := by
  pm_step bundles : Nat where 10*bundles≤17 ∧ 17<10*(bundles+1) using 1
  pm_finish loose : Nat where bundles*10+loose=17 using 7

/- 第 3 关 · 哪一桌有两盒 · 参考解 -/
example :
      ∃ ones : Nat, (2*10+ones=21 ∧ ones<10) ∧
      ∃ digits : List Nat, PMath.readsAs 10 digits (2*10+ones) := by
  pm_step ones : Nat where 2*10+ones=21 ∧ ones<10 using 1
  pm_finish digits : List Nat where PMath.readsAs 10 digits (2*10+ones) using [2,1]

/- 第 4 关 · 空栏挂哪张牌 · 参考解 -/
example :
      ∃ loose : Nat, (2*10+loose=20 ∧ loose<10) ∧
      ∃ digits : List Nat, PMath.readsAs 10 digits (2*10+loose) := by
  pm_step loose : Nat where 2*10+loose=20 ∧ loose<10 using 0
  pm_finish digits : List Nat where PMath.readsAs 10 digits (2*10+loose) using [2,0]

/- 第 4A 关 · 号码牌上的零能擦在哪里 · 参考解 -/
example :
      ∃ a : Nat, (32+a=PMath.readIn 10 [3,0,2]) ∧
      ∃ b : Nat, 32+b=PMath.readIn 10 [3,2,0] := by
  pm_step a : Nat where 32+a=PMath.readIn 10 [3,0,2] using 270
  pm_finish b : Nat where 32+b=PMath.readIn 10 [3,2,0] using 288

/- 第 5 关 · 十一颗散珠再换盒 · 参考解 -/
example :
      ∃ packed : Nat, (packed*10≤11 ∧ 11<(packed+1)*10) ∧
      ∃ leftover : Nat, (packed*10+leftover=11) ∧
      ∃ total : Nat, total=(1+packed)*10+leftover := by
  pm_step packed : Nat where packed*10≤11 ∧ 11<(packed+1)*10 using 1
  pm_step leftover : Nat where packed*10+leftover=11 using 1
  pm_finish total : Nat where total=(1+packed)*10+leftover using (1+packed)*10+leftover

/- 第 5A 关 · 一只盒子与一颗珠子同叫一吗 · 参考解 -/
example :
      ∃ first : Nat, (first=10+1) ∧
      ∃ need : Nat, 2+need=first := by
  pm_step first : Nat where first=10+1 using 11
  pm_finish need : Nat where 2+need=first using 9

/- 第 6 关 · 九加四先凑十 · 参考解 -/
example :
      ∃ move : Nat, (9+move=10) ∧
      ∃ rest : Nat, (move+rest=4) ∧
      ∃ total : Nat, (total=10+rest) ∧
      (∀ r : Nat, 9+(1+r)=10+r) := by
  pm_step move : Nat where 9+move=10 using 1
  pm_step rest : Nat where move+rest=4 using 3
  pm_step total : Nat where total=10+rest using 10+rest
  intro r
  pm_rewrite (10 : Nat) using (9+1)
  exact (Nat.add_assoc 9 1 r).symm

/- 第 7 关 · 换个数也能凑十 · 参考解 -/
example :
      ∃ move : Nat, (8+move=10) ∧
      ∃ rest : Nat, (move+rest=7) ∧
      ∃ total : Nat, total=10+rest := by
  pm_step move : Nat where 8+move=10 using 2
  pm_step rest : Nat where move+rest=7 using 5
  pm_finish total : Nat where total=10+rest using 15

/- 第 8 关 · 进的一个十 · 参考解 -/
example :
      ∃ carry : Nat, (carry=(7+5)/10) ∧
      ∃ tens : Nat, (tens=2+carry) ∧
      ∃ ones : Nat, ones<10 ∧ tens*10+ones=27+5 := by
  pm_step carry : Nat where carry=(7+5)/10 using 1
  pm_step tens : Nat where tens=2+carry using 2+carry
  pm_finish ones : Nat where ones<10 ∧ tens*10+ones=27+5 using 2

/- 第 9 关 · 打开一盒再减 · 参考解 -/
example :
      ∃ boxes : Nat, (boxes+1=3) ∧
      ∃ singles : Nat, (10*boxes+singles=32) ∧
      ∃ result : Nat, result=10*boxes+(singles-5) := by
  pm_step boxes : Nat where boxes+1=3 using 2
  pm_step singles : Nat where 10*boxes+singles=32 using 12
  pm_finish result : Nat where result=10*boxes+(singles-5) using 10*boxes+(singles-5)

/- 第 10 关 · 修正四十五 · 参考解 -/
example :
      ∃ tens : Nat, (10*tens+11=41) ∧
      ∃ ones : Nat, (ones+6=11) ∧
      ∃ result : Nat, result=10*tens+ones ∧ result+6=41 := by
  pm_step tens : Nat where 10*tens+11=41 using 3
  pm_step ones : Nat where ones+6=11 using 5
  pm_finish result : Nat where result=10*tens+ones ∧ result+6=41 using 10*tens+ones

/- 第 11 关 · 给数轴定刻度 · 参考解 -/
example :
      ∃ stride : Nat, (5*stride=40-30) ∧
      ∃ point : Nat, point=30+3*stride := by
  pm_step stride : Nat where 5*stride=40-30 using 2
  pm_finish point : Nat where point=30+3*stride using 30+3*stride

/- 第 11A 关 · 断掉的尺还可以量长度吗 · 参考解 -/
example :
      ∃ gap : Nat, (17+gap=32) ∧
      ∃ moved : Nat, 17+8+moved=32+8 ∧ moved=gap := by
  pm_step gap : Nat where 17+gap=32 using 15
  pm_finish moved : Nat where 17+8+moved=32+8 ∧ moved=gap using 15

/- 第 12 关 · 读出空十位 · 参考解 -/
example :
      ∃ digits : List Nat, (digits=[4,0,6]) ∧
      ∃ number : Nat, PMath.readIn 10 digits=number := by
  pm_step digits : List Nat where digits=[4,0,6] using [4,0,6]
  pm_finish number : Nat where PMath.readIn 10 digits=number using 406

/- 第 12A 关 · 倒着读三位展开式 · 参考解 -/
example :
      ∃ c : Nat, (c=508%10) ∧
      ∃ b : Nat, b=(508/10)%10 := by
  pm_step c : Nat where c=508%10 using 8
  pm_finish b : Nat where b=(508/10)%10 using 0

/- 第 13 关 · 十个十再换一百 · 参考解 -/
example :
      ∃ hundreds : Nat, (hundreds=12/10) ∧
      ∃ tens : Nat, hundreds*10+tens=12 ∧ tens<10 := by
  pm_step hundreds : Nat where hundreds=12/10 using 1
  pm_finish tens : Nat where hundreds*10+tens=12 ∧ tens<10 using 2

/- 第 13A 关 · 读入两位等于先读十位再添个位 · 参考解 -/
example (p a b : Nat) :
      (10*p+a)*10+b=100*p+10*a+b := by
  rw [Nat.add_mul]
  grind

/- 第 14 关 · 同一个五移一栏 · 参考解 -/
example :
      ∃ before : Nat, (before=5*100) ∧
      ∃ factor : Nat, before*factor=5*1000 := by
  pm_step before : Nat where before=5*100 using 500
  pm_finish factor : Nat where before*factor=5*1000 using 10

/- 第 15 关 · 擦掉中间的零 · 参考解 -/
example :
      ∃ newValue : Nat, (PMath.readIn 10 [4,6]=newValue) ∧
      ∃ loss : Nat, newValue+loss=PMath.readIn 10 [4,0,6] := by
  pm_step newValue : Nat where PMath.readIn 10 [4,6]=newValue using 46
  pm_finish loss : Nat where newValue+loss=PMath.readIn 10 [4,0,6] using 360

/- 第 15A 关 · 三位号码的缺位 · 参考解 -/
example :
      ∃ page : Nat, (page+30=754) ∧
      ∃ digit : Nat, 700+10*digit+4=page := by
  pm_step page : Nat where page+30=754 using 724
  pm_finish digit : Nat where 700+10*digit+4=page using 2

/- 第 16 关 · 三个数字记九百九十九 · 参考解 -/
example :
      ∃ cards : List Nat, (PMath.readsAs 10 cards 999) ∧
      ∃ count : Nat, count=cards.length := by
  pm_step cards : List Nat where PMath.readsAs 10 cards 999 using [9,9,9]
  pm_finish count : Nat where count=cards.length using 3

/- 第 17 关 · 十个一换一十 · 参考解 -/
example (t u : Nat) :
      10*(t+1)+u=10*t+(10+u) := by
  rw [Nat.mul_add]
  rw [Nat.mul_one]
  rw [Nat.add_assoc]

/- 第 18 关 · 每向左一位为什么乘十 · 参考解 -/
example (k : Nat) :
      10^k*10=10^(k+1) := by
  exact (Nat.pow_succ 10 k).symm

/- 第 19 关 · 读出三栏 · 参考解 -/
example (h t u : Nat) :
      (h*10+t)*10+u=h*100+t*10+u := by
  rw [Nat.add_mul]
  rw [Nat.mul_assoc]

/- 第 20 关 · 中间的零占哪一栏 · 参考解 -/
example (h u : Nat) :
      (h*10+0)*10+u=h*100+u := by
  rw [Nat.add_zero]
  rw [Nat.mul_assoc]

/- 第 20A 关 · 高位相同时只比低位 · 参考解 -/
example (t a b : Nat) :
      10*t+a<10*t+b ↔ a<b := by
  constructor
  intro h; omega
  intro h; exact Nat.add_lt_add_left h _

/- 第 21 关 · 高位为何先比 · 参考解 -/
example (t u : Nat) (hu : u<10) :
      10*t+u<10*(t+1) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_lt_add_left hu _

/- 第 22 关 · 加数为什么可以换位 · 参考解 -/
example (a b : Nat) :
      a+b=b+a := by
  exact Nat.add_comm a b

/- 第 23 关 · 先合并成一个百 · 参考解 -/
example :
      ∃ hundred : Nat, (hundred=4*25) ∧
      ∃ result : Nat, (result=hundred*7 ∧ result=4*(25*7)) ∧
      (∀ k : Nat, 4*(25*k)=100*k) := by
  pm_step hundred : Nat where hundred=4*25 using 100
  pm_step result : Nat where result=hundred*7 ∧ result=4*(25*7) using 700
  intro k
  exact (Nat.mul_assoc 4 25 k).symm

/- 第 23A 关 · 把点阵横切或竖切 · 参考解 -/
example :
      ∃ columns : Nat, (6*10+columns=6*15) ∧
      ∃ rows : Nat, 2*15+rows=6*15 := by
  pm_step columns : Nat where 6*10+columns=6*15 using 30
  pm_finish rows : Nat where 2*15+rows=6*15 using 60

/- 第 24 关 · 把十二列分两块 · 参考解 -/
example :
      ∃ first : Nat, (first=7*10) ∧
      ∃ second : Nat, (second=7*2 ∧ first+second=7*12) ∧
      (∀ n : Nat, n*12=n*10+n*2) := by
  pm_step first : Nat where first=7*10 using 7*10
  pm_step second : Nat where second=7*2 ∧ first+second=7*12 using 14
  intro n
  pm_rewrite (12 : Nat) using (10+2)
  exact Nat.mul_add n 10 2

/- 第 24A 关 · 分配律也可以倒着用 · 参考解 -/
example (a b k : Nat) :
      (a+1)*k+(b+1)*k=(a+b+2)*k := by
  rw [← Nat.add_mul]
  congr 1; omega

/- 第 25 关 · 换位凑整百 · 参考解 -/
example :
      ∃ partner : Nat, ((partner=17 ∨ partner=62) ∧ 38+partner=100) ∧
      ∃ total : Nat, total=(38+partner)+17 ∧ total=38+17+62 := by
  pm_step partner : Nat where (partner=17 ∨ partner=62) ∧ 38+partner=100 using 62
  pm_finish total : Nat where total=(38+partner)+17 ∧ total=38+17+62 using (38+partner)+17

/- 第 25A 关 · 凑整百还要补多少 · 参考解 -/
example :
      ∃ move : Nat, (97+move=100) ∧
      ∃ rest : Nat, move+rest=46 ∧ 100+rest=97+46 := by
  pm_step move : Nat where 97+move=100 using 3
  pm_finish rest : Nat where move+rest=46 ∧ 100+rest=97+46 using 43

/- 第 26 关 · 十张数卡首尾配 · 参考解 -/
example :
      ∃ pair : Nat, (pair=1+10 ∧ pair=2+9) ∧
      ∃ pairs : Nat, (2*pairs=10) ∧
      ∃ total : Nat, total=pairs*pair ∧ total=(List.range' 1 10).sum := by
  pm_step pair : Nat where pair=1+10 ∧ pair=2+9 using 11
  pm_step pairs : Nat where 2*pairs=10 using 5
  pm_finish total : Nat where total=pairs*pair ∧ total=(List.range' 1 10).sum using pair*pairs

/- 第 27 关 · 落单的中间数 · 参考解 -/
example :
      ∃ middle : Nat, (2*middle=1+9) ∧
      ∃ pairs : Nat, (2*pairs+1=9) ∧
      ∃ total : Nat, total=pairs*(1+9)+middle ∧ total=(List.range' 1 9).sum := by
  pm_step middle : Nat where 2*middle=1+9 using 5
  pm_step pairs : Nat where 2*pairs+1=9 using 4
  pm_finish total : Nat where total=pairs*(1+9)+middle ∧ total=(List.range' 1 9).sum using pairs*(1+9)+middle

/- 第 27A 关 · 围绕中间数平均分 · 参考解 -/
example :
      ∃ avg : Nat, (2*avg=11+19 ∧ 2*avg=12+18) ∧
      ∃ total : Nat, total=9*avg ∧ total=(List.range' 11 9).sum := by
  pm_step avg : Nat where 2*avg=11+19 ∧ 2*avg=12+18 using 15
  pm_finish total : Nat where total=9*avg ∧ total=(List.range' 11 9).sum using 135

/- 第 28 关 · 正排倒排两行 · 参考解 -/
example :
      ∃ column : Nat, (column=1+100 ∧ column=2+99) ∧
      ∃ both : Nat, (both=100*column) ∧
      ∃ one : Nat, 2*one=both ∧ one=(List.range' 1 100).sum := by
  pm_step column : Nat where column=1+100 ∧ column=2+99 using 101
  pm_step both : Nat where both=100*column using 10100
  pm_finish one : Nat where 2*one=both ∧ one=(List.range' 1 100).sum using both/2

/- 第 28A 关 · 首尾相等还要查中间 · 参考解 -/
example :
      ∃ outside : Nat, (outside=2+17) ∧
      ∃ inside : Nat, inside=5+11 ∧ inside≠outside := by
  pm_step outside : Nat where outside=2+17 using 19
  pm_finish inside : Nat where inside=5+11 ∧ inside≠outside using 16

/- 第 29 关 · 五个等差项怎样配 · 参考解 -/
example :
      ∃ pair : Nat, (pair=4+16 ∧ pair=7+13) ∧
      ∃ middle : Nat, (2*middle=pair) ∧
      ∃ sum : Nat, sum=2*pair+middle ∧ sum=(List.range' 4 5 3).sum := by
  pm_step pair : Nat where pair=4+16 ∧ pair=7+13 using 20
  pm_step middle : Nat where 2*middle=pair using 10
  pm_finish sum : Nat where sum=2*pair+middle ∧ sum=(List.range' 4 5 3).sum using 2*pair+middle

/- 第 29A 关 · 首尾配对为什么保持等和 · 参考解 -/
example (a b d s : Nat) (enough : d≤b) (h : a+b=s) :
      (a+d)+(b-d)=s := by
  rw [← h]
  omega

/- 第 29B 关 · 五张连续号码牌，怎样巧算 · 首尾配对 -/
example (a : Nat) :
      a+(a+1)+(a+2)+(a+3)+(a+4)=5*(a+2) := by
  have outer : a+(a+4)=2*(a+2) := by omega
  have inner : (a+1)+(a+3)=2*(a+2) := by omega
  have pair : a+(a+1)+(a+2)+(a+3)+(a+4)=(a+(a+4))+((a+1)+(a+3))+(a+2) := by ac_rfl
  exact pair.trans (by omega)

/- 第 29B 关 · 五张连续号码牌，怎样巧算 · 拆共同底数 -/
example (a : Nat) :
      a+(a+1)+(a+2)+(a+3)+(a+4)=5*(a+2) := by
  have extras : 0+1+2+3+4=5*2 := by decide
  have parts : a+(a+1)+(a+2)+(a+3)+(a+4)=5*a+(0+1+2+3+4) := by omega
  exact parts.trans ((congrArg (fun n => 5*a+n) extras).trans (Nat.mul_add 5 a 2).symm)

/- 第 30 关 · 端点也要入列 · 参考解 -/
example :
      ∃ count : Nat, (38+count=62+1) ∧
      ∃ avg : Nat, (2*avg=38+62) ∧
      ∃ total : Nat, total=count*avg ∧ total=(List.range' 38 count).sum := by
  pm_step count : Nat where 38+count=62+1 using 25
  pm_step avg : Nat where 2*avg=38+62 using 50
  pm_finish total : Nat where total=count*avg ∧ total=(List.range' 38 count).sum using count*avg

/- 第 30A 关 · 数三角形座位 · 参考解 -/
example :
      ∃ width : Nat, (width=1+12 ∧ width=6+7) ∧
      ∃ seats : Nat, 2*seats=12*width ∧ seats=(List.range' 1 12).sum := by
  pm_step width : Nat where width=1+12 ∧ width=6+7 using 13
  pm_finish seats : Nat where 2*seats=12*width ∧ seats=(List.range' 1 12).sum using 78

/- 第 31 关 · 把配对法写成任意项数的规律 · 逐项归纳 -/
example (n : Nat) :
      2*(List.range (n+1)).sum=n*(n+1) := by
  induction n
  rfl
  rename_i k shorter
  rw [List.range_succ, List.sum_append]
  rw [show ([k+1] : List Nat).sum=k+1 by rfl, Nat.mul_add, shorter]
  rw [Nat.mul_succ (k+1) (k+1), Nat.succ_mul k (k+1)]
  omega

/- 第 31 关 · 把配对法写成任意项数的规律 · 正排倒排配对 -/
example (n : Nat) :
      2*(List.range (n+1)).sum=n*(n+1) := by
  have backwards := PMath.backwardsRow n
  have same := (congrArg List.sum backwards).symm.trans (List.sum_reverse_nat _)
  have columns := PMath.addRowSums (List.range (n+1)) (fun i => n-i)
  have equalCols : (List.range (n+1)).map (fun i => i+(n-i))=List.replicate (List.range (n+1)).length n := List.map_eq_replicate_iff.mpr (by intro i hi; have bound := List.mem_range.mp hi; omega)
  rw [same, equalCols, List.length_range, List.sum_replicate_nat] at columns; exact (Nat.two_mul _).trans (columns.trans (Nat.mul_comm _ _))

/- 第 32 关 · 给同位数贴标签 · 参考解 -/
example :
      ∃ ones : Nat, (ones=32%10+45%10) ∧
      ∃ tens : Nat, tens=32/10+45/10 ∧ 10*tens+ones=32+45 := by
  pm_step ones : Nat where ones=32%10+45%10 using 7
  pm_finish tens : Nat where tens=32/10+45/10 ∧ 10*tens+ones=32+45 using 7

/- 第 33 关 · 同一规则遇到进位 · 参考解 -/
example :
      ∃ pile : Nat, (pile=42%10+8) ∧
      ∃ digit : Nat, (digit=pile%10) ∧
      ∃ tens : Nat, tens=42/10+pile/10 ∧ 10*tens+digit=42+8 := by
  pm_step pile : Nat where pile=42%10+8 using 10
  pm_step digit : Nat where digit=pile%10 using 0
  pm_finish tens : Nat where tens=42/10+pile/10 ∧ 10*tens+digit=42+8 using 42/10+pile/10

/- 第 33A 关 · 算法的一步要留下什么 · 参考解 -/
example :
      ∃ written : Nat, (written=(6+7)%10) ∧
      ∃ carry : Nat, 10*carry+written=6+7 := by
  pm_step written : Nat where written=(6+7)%10 using 3
  pm_finish carry : Nat where 10*carry+written=6+7 using 1

/- 第 34 关 · 对齐错了会加多少 · 参考解 -/
example :
      ∃ wrongValue : Nat, (wrongValue=PMath.readIn 10 [5,0]) ∧
      ∃ sum : Nat, sum=43+5 ∧ sum≠43+wrongValue := by
  pm_step wrongValue : Nat where wrongValue=PMath.readIn 10 [5,0] using 50
  pm_finish sum : Nat where sum=43+5 ∧ sum≠43+wrongValue using 48

/- 第 34A 关 · 只挑顺手的输入够吗 · 参考解 -/
example :
      ∃ easy : Nat, (easy=1+2 ∧ easy<10) ∧
      ∃ hard : Nat, hard=8+7 ∧ 10≤hard := by
  pm_step easy : Nat where easy=1+2 ∧ easy<10 using 3
  pm_finish hard : Nat where hard=8+7 ∧ 10≤hard using 15

/- 第 34B 关 · 一个反例能否推翻算法 · 参考解 -/
example :
      ¬∀ a b : Nat, a<10 → b<10 → (a+b)/10=0 := by
  intro always
  have test := always 9 9 (by decide) (by decide)
  exact (by decide : (9+9)/10≠0) test

/- 第 35 关 · 同位的份量 · 参考解 -/
example :
      ∃ tens : Nat, (tens=34/10+25/10) ∧
      ∃ weight : Nat, weight=10*tens := by
  pm_step tens : Nat where tens=34/10+25/10 using 5
  pm_finish weight : Nat where weight=10*tens using 10*tens

/- 第 36 关 · 为什么同位对齐 · 参考解 -/
example (a b c d : Nat) :
      (10*a+b)+(10*c+d)=10*(a+c)+(b+d) := by
  rw [Nat.mul_add]
  ac_rfl

/- 第 37 关 · 两栏都有进位 · 参考解 -/
example :
      ∃ carry : Nat, (10*carry+5=8+7) ∧
      ∃ next : Nat, (next=5+6+carry) ∧
      ∃ hundreds : Nat, 10*hundreds+2=next ∧ 100*hundreds+25=58+67 := by
  pm_step carry : Nat where 10*carry+5=8+7 using 1
  pm_step next : Nat where next=5+6+carry using 5+6+carry
  pm_finish hundreds : Nat where 10*hundreds+2=next ∧ 100*hundreds+25=58+67 using 1

/- 第 37A 关 · 三项连加时能进二吗 · 参考解 -/
example :
      ∃ pile : Nat, (pile=8+7+9) ∧
      ∃ carry : Nat, 10*carry+4=pile := by
  pm_step pile : Nat where pile=8+7+9 using 24
  pm_finish carry : Nat where 10*carry+4=pile using 2

/- 第 38 关 · 进位要写到哪 · 参考解 -/
example (t u v r : Nat) (h : u+v=10+r) :
      10*t+(u+v)=10*(t+1)+r := by
  rw [h]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/- 第 38A 关 · 任意个位和最多进一 · 参考解 -/
example (u v : Nat) (hu : u<10) (hv : v<10) :
      (u+v)/10≤1 := by
  have top : u+v<20 := by omega
  omega

/- 第 39 关 · 连续换两次盒 · 参考解 -/
example :
      ∃ carry₁ : Nat, (10*carry₁+4=8+6) ∧
      ∃ carry₂ : Nat, (10*carry₂=9+0+carry₁) ∧
      ∃ total : Nat, total=100*(3+2+carry₂)+4 ∧ total=398+206 := by
  pm_step carry₁ : Nat where 10*carry₁+4=8+6 using 1
  pm_step carry₂ : Nat where 10*carry₂=9+0+carry₁ using 1
  pm_finish total : Nat where total=100*(3+2+carry₂)+4 ∧ total=398+206 using 100*(3+2+carry₂)+4

/- 第 39A 关 · 逐列相加的进位链 · 参考解 -/
example :
      ∃ n : Nat, (n+1=10^3) ∧
      ∃ digits : List Nat, PMath.readsAs 10 digits (n+1) ∧ digits.length=4 := by
  pm_step n : Nat where n+1=10^3 using 999
  pm_finish digits : List Nat where PMath.readsAs 10 digits (n+1) ∧ digits.length=4 using [1,0,0,0]

/- 第 40 关 · 连续进位也不丢量 · 参考解 -/
example (h : Nat) :
      100*h+99+1=100*(h+1) := by
  rw [Nat.add_assoc]
  rw [Nat.mul_add, Nat.mul_one]

/- 第 41 关 · 把八十六放在哪两栏 · 参考解 -/
example :
      ∃ ones : Nat, (ones=(405%10+86%10)%10) ∧
      ∃ tens : Nat, tens=0+8+(5+6)/10 ∧ 400+10*tens+ones=405+86 := by
  pm_step ones : Nat where ones=(405%10+86%10)%10 using 1
  pm_finish tens : Nat where tens=0+8+(5+6)/10 ∧ 400+10*tens+ones=405+86 using 9

/- 第 41A 关 · 用减法倒查遗漏的加数 · 参考解 -/
example :
      ∃ ones : Nat, (ones<10 ∧ (8+ones)%10=2) ∧
      ∃ missing : Nat, 468+missing=702 ∧ missing%10=ones := by
  pm_step ones : Nat where ones<10 ∧ (8+ones)%10=2 using 4
  pm_finish missing : Nat where 468+missing=702 ∧ missing%10=ones using 234

/- 第 42 关 · 查出漏掉的百 · 参考解 -/
example :
      ∃ tenPile : Nat, (tenPile=8+2+(6+9)/10) ∧
      ∃ total : Nat, total=100*(7+3+tenPile/10)+10*(tenPile%10)+(6+9)%10 ∧ total=786+329 := by
  pm_step tenPile : Nat where tenPile=8+2+(6+9)/10 using 11
  pm_finish total : Nat where total=100*(7+3+tenPile/10)+10*(tenPile%10)+(6+9)%10 ∧ total=786+329 using 100*(7+3+tenPile/10)+10*(tenPile%10)+5

/- 第 43 关 · 从二十八补到六十三 · 参考解 -/
example :
      ∃ toThirty : Nat, (28+toThirty=30) ∧
      ∃ missing : Nat, missing=toThirty+(63-30) ∧ 28+missing=63 := by
  pm_step toThirty : Nat where 28+toThirty=30 using 2
  pm_finish missing : Nat where missing=toThirty+(63-30) ∧ 28+missing=63 using 35

/- 第 44 关 · 量一段数轴距离 · 参考解 -/
example :
      ∃ first : Nat, (198+first=200) ∧
      ∃ distance : Nat, distance=first+(253-200) ∧ 198+distance=253 := by
  pm_step first : Nat where 198+first=200 using 2
  pm_finish distance : Nat where distance=first+(253-200) ∧ 198+distance=253 using first+(253-200)

/- 第 44A 关 · 相邻两天的里程表 · 参考解 -/
example :
      ∃ step : Nat, (989+step=1000) ∧
      ∃ total : Nat, total=step+(1021-1000) ∧ 989+total=1021 := by
  pm_step step : Nat where 989+step=1000 using 11
  pm_finish total : Nat where total=step+(1021-1000) ∧ 989+total=1021 using 32

/- 第 45 关 · 退位为什么可以 · 参考解 -/
example (t u : Nat) :
      10*(t+1)+u=10*t+(u+10) := by
  rw [Nat.mul_add, Nat.mul_one]
  ac_rfl

/- 第 46 关 · 跨空十位拆一百 · 参考解 -/
example :
      ∃ tens : Nat, (200+10*tens+12=302) ∧
      ∃ value : Nat, value=100*(2-1)+10*(tens-7)+(12-8) ∧ value+178=302 := by
  pm_step tens : Nat where 200+10*tens+12=302 using 9
  pm_finish value : Nat where value=100*(2-1)+10*(tens-7)+(12-8) ∧ value+178=302 using 100*(2-1)+10*(tens-7)+(12-8)

/- 第 47 关 · 为什么零十位也能借 · 参考解 -/
example (h u : Nat) :
      100*(h+1)+u=100*h+90+(10+u) := by
  rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_assoc (100*h) 90, ← Nat.add_assoc 90 10 u, Nat.add_assoc]

/- 第 48 关 · 借给个位后还剩几个十 · 参考解 -/
example :
      ∃ tens : Nat, (300+10*tens+12=402) ∧
      ∃ digit : Nat, digit+6=tens ∧ digit=(402-167)/10%10 := by
  pm_step tens : Nat where 300+10*tens+12=402 using 9
  pm_finish digit : Nat where digit+6=tens ∧ digit=(402-167)/10%10 using 3

/- 第 48A 关 · 能把两个减数对调吗 · 参考解 -/
example :
      ∃ leftover : Nat, (15+leftover=42) ∧
      ∃ shortage : Nat, 15+shortage=42 ∧ shortage>0 := by
  pm_step leftover : Nat where 15+leftover=42 using 27
  pm_finish shortage : Nat where 15+shortage=42 ∧ shortage>0 using 27

/- 第 49 关 · 借一串九巧算 · 参考解 -/
example :
      ∃ extra : Nat, (999+extra=1004) ∧
      ∃ part : Nat, (758+part=999) ∧
      ∃ result : Nat, result=part+extra ∧ result+758=1004 := by
  pm_step extra : Nat where 999+extra=1004 using 5
  pm_step part : Nat where 758+part=999 using 241
  pm_finish result : Nat where result=part+extra ∧ result+758=1004 using part+extra

/- 第 49A 关 · 补偿减去的整十 · 参考解 -/
example (a b c : Nat) (fits : b+c≤a) :
      (a-(b+c))+c=a-b := by
  have back := Nat.sub_add_cancel fits
  omega

/- 第 50 关 · 同时移动两个端点 · 参考解 -/
example :
      ∃ shift : Nat, (47+shift=50) ∧
      ∃ result : Nat, (50+result=83+shift ∧ 47+result=83) ∧
      (∀ a b shift : Nat, (a+shift)-(b+shift)=a-b) := by
  pm_step shift : Nat where 47+shift=50 using 3
  pm_step result : Nat where 50+result=83+shift ∧ 47+result=83 using 36
  intro a b shift
  exact Nat.add_sub_add_right a shift b

/- 第 50A 关 · 凑整减数应补还是扣 · 参考解 -/
example :
      ∃ temporary : Nat, (temporary+100=354) ∧
      ∃ result : Nat, result=temporary+2 ∧ result+98=354 := by
  pm_step temporary : Nat where temporary+100=354 using 254
  pm_finish result : Nat where result=temporary+2 ∧ result+98=354 using 256

/- 第 51 关 · 用加法验退位 · 参考解 -/
example (a b x : Nat) (h : x+b=a) :
      a-b=x := by
  rw [← h]
  exact Nat.add_sub_cancel x b

/- 第 52 关 · 把二十三捆拆开数 · 参考解 -/
example :
      ∃ big : Nat, (big=20*4) ∧
      ∃ total : Nat, total=big+3*4 ∧ total=23*4 := by
  pm_step big : Nat where big=20*4 using 80
  pm_finish total : Nat where total=big+3*4 ∧ total=23*4 using big+3*4

/- 第 53 关 · 乘十位的一行在哪里 · 参考解 -/
example :
      ∃ weight : Nat, (weight=10*(14/10)) ∧
      ∃ subTotal : Nat, subTotal=23*weight ∧ subTotal+23*4=23*14 := by
  pm_step weight : Nat where weight=10*(14/10) using 10
  pm_finish subTotal : Nat where subTotal=23*weight ∧ subTotal+23*4=23*14 using 23*weight

/- 第 53A 关 · 三位乘数的空十位 · 参考解 -/
example :
      ∃ hundred : Nat, (hundred=24*100) ∧
      ∃ loose : Nat, loose=24*3 ∧ hundred+loose=24*103 := by
  pm_step hundred : Nat where hundred=24*100 using 2400
  pm_finish loose : Nat where loose=24*3 ∧ hundred+loose=24*103 using 72

/- 第 54 关 · 第二行为什么错开一格 · 参考解 -/
example (a t u : Nat) :
      a*(t*10+u)=(a*t)*10+a*u := by
  rw [Nat.mul_add]
  rw [Nat.mul_assoc]

/- 第 55 关 · 两行为什么相加 · 参考解 -/
example (a t u p q : Nat) (hp : a*(10*t)=p) (hq : a*u=q) :
      a*(10*t+u)=p+q := by
  rw [Nat.mul_add]
  rw [hp]
  rw [hq]

/- 第 56 关 · 修好错位的部分积 · 参考解 -/
example :
      ∃ scale : Nat, (scale*1=10*(14/10)) ∧
      ∃ result : Nat, result=128+32*scale ∧ result=32*14 := by
  pm_step scale : Nat where scale*1=10*(14/10) using 10
  pm_finish result : Nat where result=128+32*scale ∧ result=32*14 using 448

/- 第 56A 关 · 两个两位数为什么有四块面积 · 参考解 -/
example (a b c d : Nat) :
      (a+b)*(c+d)=(a*c+a*d)+(b*c+b*d) := by
  rw [Nat.add_mul]
  rw [Nat.mul_add, Nat.mul_add]

/- 第 57 关 · 多算一排再退还 · 参考解 -/
example :
      ∃ rectangle : Nat, (rectangle=20*21) ∧
      ∃ extra : Nat, extra+19*21=rectangle := by
  pm_step rectangle : Nat where rectangle=20*21 using 420
  pm_finish extra : Nat where extra+19*21=rectangle using rectangle-19*21

/- 第 57A 关 · 接近一百的两条边 · 参考解 -/
example :
      ∃ product : Nat, (product=100*99+99 ∧ product=101*99) ∧
      ∃ hole : Nat, product+hole=100^2 := by
  pm_step product : Nat where product=100*99+99 ∧ product=101*99 using 9999
  pm_finish hole : Nat where product+hole=100^2 using 1

/- 第 58 关 · 两行合成一箱书 · 参考解 -/
example :
      ∃ tens : Nat, (tens=32*(24/10*10)) ∧
      ∃ ones : Nat, (ones=32*(24%10)) ∧
      ∃ total : Nat, total=tens+ones ∧ total=32*24 := by
  pm_step tens : Nat where tens=32*(24/10*10) using 640
  pm_step ones : Nat where ones=32*(24%10) using 128
  pm_finish total : Nat where total=tens+ones ∧ total=32*24 using 768

/- 第 59 关 · 除法倒着问乘法 · 参考解 -/
example :
      ∃ groups : Nat, (6*groups=54) ∧
      ∃ rest : Nat, 54=6*groups+rest ∧ rest<6 := by
  pm_step groups : Nat where 6*groups=54 using 9
  pm_finish rest : Nat where 54=6*groups+rest ∧ rest<6 using 0

/- 第 60 关 · 留一个装不满的袋子 · 参考解 -/
example :
      ∃ bags : Nat, (4*bags≤29 ∧ 29<4*(bags+1)) ∧
      ∃ rest : Nat, 29=4*bags+rest ∧ rest<4 := by
  pm_step bags : Nat where 4*bags≤29 ∧ 29<4*(bags+1) using 7
  pm_finish rest : Nat where 29=4*bags+rest ∧ rest<4 using 1

/- 第 60A 关 · 余数有哪几种可能 · 参考解 -/
example :
      ∃ before : Nat, (18=5*3+before ∧ before<5) ∧
      ∃ after : Nat, 20=5*4+after ∧ after<5 := by
  pm_step before : Nat where 18=5*3+before ∧ before<5 using 3
  pm_finish after : Nat where 20=5*4+after ∧ after<5 using 0

/- 第 61 关 · 余数够一组怎么办 · 参考解 -/
example :
      ∃ extra : Nat, (6*extra≤11 ∧ 11<6*(extra+1)) ∧
      ∃ quot : Nat, (quot=7+extra) ∧
      ∃ rest : Nat, 53=6*quot+rest ∧ rest<6 := by
  pm_step extra : Nat where 6*extra≤11 ∧ 11<6*(extra+1) using 1
  pm_step quot : Nat where quot=7+extra using 7+extra
  pm_finish rest : Nat where 53=6*quot+rest ∧ rest<6 using 5

/- 第 62 关 · 把十颗余珠继续分 · 参考解 -/
example :
      ∃ extra : Nat, (extra=10/7) ∧
      ∃ rest : Nat, 10=7*extra+rest ∧ rest<7 ∧ 59%7=rest := by
  pm_step extra : Nat where extra=10/7 using 1
  pm_finish rest : Nat where 10=7*extra+rest ∧ rest<7 ∧ 59%7=rest using 3

/- 第 62A 关 · 商余的标准写法为何唯一 · 参考解 -/
example (q r t s : Nat) (hr : r<6) (hs : s<6) (eq : 6*q+r=6*t+s) :
      q=t ∧ r=s := by
  have bags : q=t := by omega
  exact ⟨bags,by omega⟩

/- 第 63 关 · 先取十组再看够几组 · 参考解 -/
example :
      ∃ leftover : Nat, (12*10+leftover=156) ∧
      ∃ more : Nat, (12*more=leftover) ∧
      ∃ quot : Nat, quot=10+more ∧ 12*quot=156 := by
  pm_step leftover : Nat where 12*10+leftover=156 using 36
  pm_step more : Nat where 12*more=leftover using 3
  pm_finish quot : Nat where quot=10+more ∧ 12*quot=156 using 10+more

/- 第 63A 关 · 试商过大怎样退一格 · 参考解 -/
example :
      ∃ over : Nat, (75+over=8*10) ∧
      ∃ rem : Nat, 75=8*9+rem ∧ rem<8 := by
  pm_step over : Nat where 75+over=8*10 using 5
  pm_finish rem : Nat where 75=8*9+rem ∧ rem<8 using 3

/- 第 64 关 · 落下一位到底做了什么 · 参考解 -/
example (p d q r a : Nat) (h : p=d*q+r) :
      p*10+a=d*(q*10)+(r*10+a) := by
  rw [h]
  rw [Nat.add_mul]
  rw [Nat.mul_assoc, Nat.add_assoc]

/- 第 65 关 · 写下新商为什么成立 · 参考解 -/
example (d q s t v : Nat) (h : v=d*s+t) :
      d*(q*10)+v=d*(q*10+s)+t := by
  rw [h]
  rw [Nat.mul_add]
  rw [Nat.add_assoc]

/- 第 65A 关 · 验证长除的一行记录 · 参考解 -/
example :
      ∃ block : Nat, (block=10*(37%4)+2) ∧
      ∃ q : Nat, q=10*(37/4)+block/4 ∧ 4*q+block%4=372 := by
  pm_step block : Nat where block=10*(37%4)+2 using 12
  pm_finish q : Nat where q=10*(37/4)+block/4 ∧ 4*q+block%4=372 using 93

/- 第 66 关 · 试商为什么只需一位 · 参考解 -/
example (d r a : Nat) (rest : r<d) (digit : a<10) :
      (10*r+a)/d<10 := by
  have pos : 0<d := by omega
  apply (Nat.div_lt_iff_lt_mul pos).2
  omega

/- 第 67 关 · 不可跳过商的零 · 参考解 -/
example :
      ∃ hundreds : Nat, (4*hundreds=4) ∧
      ∃ tens : Nat, (tens=0/4) ∧
      ∃ ones : Nat, 10*(0%4)+8=4*ones ∧ 4*(100*hundreds+10*tens+ones)=408 := by
  pm_step hundreds : Nat where 4*hundreds=4 using 1
  pm_step tens : Nat where tens=0/4 using 0
  pm_finish ones : Nat where 10*(0%4)+8=4*ones ∧ 4*(100*hundreds+10*tens+ones)=408 using 2

/- 第 67A 关 · 商中间写零有数学条件 · 参考解 -/
example (n d : Nat) (small : n<d) :
      n/d=0 ∧ n%d=n := by
  constructor
  exact Nat.div_eq_of_lt small
  exact Nat.mod_eq_of_lt small

/- 第 68 关 · 十二作除数也要占位 · 参考解 -/
example :
      ∃ digit : Nat, (digit=3/12) ∧
      ∃ rest : Nat, (3=12*digit+rest ∧ rest<12) ∧
      ∃ last : Nat, 10*rest+6=12*last ∧ 1236=12*(100+10*digit+last) := by
  pm_step digit : Nat where digit=3/12 using 0
  pm_step rest : Nat where 3=12*digit+rest ∧ rest<12 using 3
  pm_finish last : Nat where 10*rest+6=12*last ∧ 1236=12*(100+10*digit+last) using (10*rest+6)/12

/- 第 68A 关 · 剩余物品与所需车辆 · 参考解 -/
example :
      ∃ full : Nat, (8*full≤43 ∧ 43<8*(full+1)) ∧
      ∃ cars : Nat, 8*cars≥43 ∧ 8*(cars-1)<43 := by
  pm_step full : Nat where 8*full≤43 ∧ 43<8*(full+1) using 5
  pm_finish cars : Nat where 8*cars≥43 ∧ 8*(cars-1)<43 using 6

/- 第 69 关 · 个位可以找回来 · 参考解 -/
example (n t u : Nat) (h : n=10*t+u) (hu : u<10) :
      n%10=u := by
  rw [h]
  rw [Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt hu

/- 第 70 关 · 其余数位可以找回来 · 参考解 -/
example (n t u : Nat) (h : n=10*t+u) (hu : u<10) :
      n/10=t := by
  rw [h]
  rw [Nat.mul_add_div (by decide : 0<10)]
  rw [Nat.div_eq_of_lt hu, Nat.add_zero]

/- 第 71 关 · 同一个数不能有两种个位 · 参考解 -/
example (n a b : Nat) (ha : n%10=a) (hb : n%10=b) :
      a=b := by
  rw [← ha]
  exact hb

/- 第 72 关 · 两次还原同一张位值表 · 参考解 -/
example (q a r b : Nat) (hr : r<10) (hb : b<10) (same : 10*q+r=10*a+b) :
      r=b ∧ q=a := by
  constructor
  have h := congrArg (fun n : Nat => n%10) same
  simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hb] using h
  have h := congrArg (fun n : Nat => n/10) same
  simpa only [Nat.mul_add_div (by decide : 0<10), Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hb, Nat.add_zero] using h

/- 第 73 关 · 任意自然数都能拆位 · 参考解 -/
example (n : Nat) :
      10*(n/10)+n%10=n := by
  rw [Nat.add_comm]
  exact Nat.mod_add_div n 10

/- 第 74 关 · 拆位为什么总会停 · 参考解 -/
example (n : Nat) (h : 10≤n) :
      n/10<n := by
  have hn : 0<n := by omega
  exact Nat.div_lt_self hn (by decide)

/- 第 75 关 · 给短前缀接上一位 · 参考解 -/
example (u v : PMath.Digit) (us vs : List PMath.Digit) (same : PMath.value (u::us)=PMath.value (v::vs)) (shorter : PMath.value us=PMath.value vs → us=vs) :
      u::us=v::vs := by
  have hu : u=v := Fin.ext (by rw [← PMath.units u us, ← PMath.units v vs, same])
  have hv : PMath.value us=PMath.value vs := by rw [← PMath.tens u us, ← PMath.tens v vs, same]
  have hs : us=vs := shorter hv
  rw [hu, hs]

/- 第 76 关 · 每个数确实有且只有一种写法 · 参考解 -/
example (n : Nat) :
      ∃ a, PMath.standard a ∧ PMath.value a=n ∧ ∀ b, PMath.standard b → PMath.value b=n → b=a := by
  obtain ⟨a, good, reads⟩ := PMath.existsDigits n
  refine ⟨a, good, reads, ?_⟩
  intro b other same
  exact PMath.uniqueDigits b a other good (same.trans reads.symm)

/- 第 77 关 · 数格还是数米 · 参考解 -/
example :
      ∃ steps : Nat, (steps+1=4) ∧
      ∃ metres : Nat, metres=steps*3 := by
  pm_step steps : Nat where steps+1=4 using 3
  pm_finish metres : Nat where metres=steps*3 using steps*3

/- 第 77A 关 · 一格的单位可以重新选 · 参考解 -/
example :
      ∃ metres : Nat, (metres=2*9) ∧
      ∃ cells : Nat, cells*3=metres := by
  pm_step metres : Nat where metres=2*9 using 18
  pm_finish cells : Nat where cells*3=metres using 6

/- 第 78 关 · 把一段线伸成三倍 · 参考解 -/
example :
      ∃ two : Nat, (two=4+4) ∧
      ∃ length : Nat, length=two+4 ∧ length=3*4 := by
  pm_step two : Nat where two=4+4 using 8
  pm_finish length : Nat where length=two+4 ∧ length=3*4 using 12

/- 第 79 关 · 用三米作量尺 · 参考解 -/
example :
      ∃ segments : Nat, (3*segments≤15 ∧ 15<3*(segments+1)) ∧
      ∃ remainder : Nat, 3*segments+remainder=15 := by
  pm_step segments : Nat where 3*segments≤15 ∧ 15<3*(segments+1) using 5
  pm_finish remainder : Nat where 3*segments+remainder=15 using 0

/- 第 79A 关 · 每份多少与能分几份 · 参考解 -/
example :
      ∃ segments : Nat, (segments*6=24) ∧
      ∃ each : Nat, 6*each=24 ∧ 3*each=12 := by
  pm_step segments : Nat where segments*6=24 using 4
  pm_finish each : Nat where 6*each=24 ∧ 3*each=12 using 4

/- 第 80 关 · 绳子对折 · 参考解 -/
example :
      ∃ piece : Nat, (piece+piece=8) ∧
      ∃ scale : Rat, scale*8=piece ∧ 0<scale ∧ scale<1 := by
  pm_step piece : Nat where piece+piece=8 using 4
  pm_finish scale : Rat where scale*8=piece ∧ 0<scale ∧ scale<1 using 1/2

/- 第 80A 关 · 将一段旅程换单位 · 参考解 -/
example (a b u : Nat) :
      (a+b)*u=a*u+b*u := by
  exact Nat.add_mul a b u

/- 第 81 关 · 面积单位与长度单位 · 参考解 -/
example :
      ∃ area : Nat, (area=2*3) ∧
      ∃ length : Nat, length=2+2+2 ∧ length=area := by
  pm_step area : Nat where area=2*3 using 6
  pm_finish length : Nat where length=2+2+2 ∧ length=area using 6

/- 第 82 关 · 一一配对后数量相同 · 参考解 -/
example :
      ∃ matched : Nat, (matched=[1,2,3,4,5].length) ∧
      ∃ leftover : Nat, (matched+leftover=5) ∧
      (∀ (items : List Nat) (label : Nat → Nat), (items.map label).length=items.length) := by
  pm_step matched : Nat where matched=[1,2,3,4,5].length using 5
  pm_step leftover : Nat where matched+leftover=5 using 0
  intro items label
  exact List.length_map label

/- 第 82A 关 · 排列改变了一一配对吗 · 参考解 -/
example :
      ∃ size : Nat, (size=([1,2,3,4,5,6,7]:List Nat).reverse.length) ∧
      ∃ spare : Nat, size+spare=7 := by
  pm_step size : Nat where size=([1,2,3,4,5,6,7]:List Nat).reverse.length using 7
  pm_finish spare : Nat where size+spare=7 using 0

/- 第 83 关 · 不同名字落在同一点 · 参考解 -/
example :
      ∃ walk : Nat, (3+walk=7) ∧
      ∃ point : Nat, point=3+walk ∧ point=4+3 := by
  pm_step walk : Nat where 3+walk=7 using 4
  pm_finish point : Nat where point=3+walk ∧ point=4+3 using 7

/- 第 83A 关 · 加一件物品为何数目加一 · 参考解 -/
example (xs : List Nat) (card : Nat) (name : Nat → Nat) :
      ((card::xs).map name).length=xs.length+1 := by
  rw [List.length_map]
  rfl

/- 第 84 关 · 哪一个整十更近 · 参考解 -/
example :
      ∃ lower : Nat, (lower%10=0 ∧ lower≤346 ∧ 346<lower+10) ∧
      ∃ rounded : Nat, (rounded=lower ∨ rounded=lower+10) ∧ rounded=((346+5)/10)*10 := by
  pm_step lower : Nat where lower%10=0 ∧ lower≤346 ∧ 346<lower+10 using 340
  pm_finish rounded : Nat where (rounded=lower ∨ rounded=lower+10) ∧ rounded=((346+5)/10)*10 using 350

/- 第 84A 关 · 正好一半时怎样取近似 · 参考解 -/
example :
      ∃ first : Nat, (first=(244+5)/10*10) ∧
      ∃ second : Nat, second=(245+5)/10*10 := by
  pm_step first : Nat where first=(244+5)/10*10 using 240
  pm_finish second : Nat where second=(245+5)/10*10 using 250

/- 第 85 关 · 误差是两个刻度间的距离 · 参考解 -/
example :
      ∃ direction : Nat, (48+direction=50) ∧
      ∃ percent : Rat, percent/100=(direction:Rat)/50 := by
  pm_step direction : Nat where 48+direction=50 using 2
  pm_finish percent : Rat where percent/100=(direction:Rat)/50 using 4

/- 第 86 关 · 同样差两厘米 · 参考解 -/
example :
      ∃ short : Rat, (short=2/10) ∧
      ∃ long : Rat, (long=2/100) ∧
      ∃ base : Nat, (base=10 ∨ base=100) ∧ ((2:Rat)/base)=max short long := by
  pm_step short : Rat where short=2/10 using 1/5
  pm_step long : Rat where long=2/100 using 1/50
  pm_finish base : Nat where (base=10 ∨ base=100) ∧ ((2:Rat)/base)=max short long using 10

/- 第 86A 关 · 误差相同，谁量得更准 · 参考解 -/
example :
      ∃ short : Rat, (short*5=0.1) ∧
      ∃ long : Rat, long*50=0.1 ∧ long<short := by
  pm_step short : Rat where short*5=0.1 using 1/50
  pm_finish long : Rat where long*50=0.1 ∧ long<short using 1/500

/- 第 87 关 · 一把公共的尺 · 参考解 -/
example :
      ∃ unit : Nat, (unit*10=100) ∧
      ∃ length : Nat, length=9*unit ∧ (length:Rat)/100=0.9 := by
  pm_step unit : Nat where unit*10=100 using 10
  pm_finish length : Nat where length=9*unit ∧ (length:Rat)/100=0.9 using 90

/- 第 87A 关 · 估到整十误差最多五 · 参考解 -/
example (n : Nat) :
      n≤((n+5)/10)*10+5 ∧ ((n+5)/10)*10≤n+5 := by
  have restore := Nat.mod_add_div (n+5) 10
  omega

/- 第 88 关 · 用同一单位重复量 · 参考解 -/
example :
      ∃ metres : Nat, (metres=10*1) ∧
      ∃ centimetres : Nat, centimetres=100*metres := by
  pm_step metres : Nat where metres=10*1 using 10
  pm_finish centimetres : Nat where centimetres=100*metres using 1000

/- 第 89 关 · 七颗就要进位 · 参考解 -/
example :
      ∃ boxes : Nat, (boxes=7/7) ∧
      ∃ digits : List Nat, PMath.readsAs 7 digits 7 ∧ digits.head?=some boxes := by
  pm_step boxes : Nat where boxes=7/7 using 1
  pm_finish digits : List Nat where PMath.readsAs 7 digits 7 ∧ digits.head?=some boxes using [1,0]

/- 第 89A 关 · 五进制的数字表 · 参考解 -/
example :
      ∃ digit : Nat, (digit+1=5) ∧
      ∃ nextDigits : List Nat, PMath.readsAs 5 nextDigits (digit+1) := by
  pm_step digit : Nat where digit+1=5 using 4
  pm_finish nextDigits : List Nat where PMath.readsAs 5 nextDigits (digit+1) using [1,0]

/- 第 90 关 · 展开七进制位值 · 参考解 -/
example :
      ∃ place : Nat, (place=7^2) ∧
      ∃ value : Nat, value=2*place+3 ∧ PMath.readsAs 7 [2,0,3] value := by
  pm_step place : Nat where place=7^2 using 49
  pm_finish value : Nat where value=2*place+3 ∧ PMath.readsAs 7 [2,0,3] value using 2*place+3

/- 第 90A 关 · 底数决定可用的刻度 · 参考解 -/
example :
      ∃ two : Nat, (PMath.readsAs 2 [1,0,0] two) ∧
      ∃ five : Nat, PMath.readsAs 5 [1,0,0] five := by
  pm_step two : Nat where PMath.readsAs 2 [1,0,0] two using 4
  pm_finish five : Nat where PMath.readsAs 5 [1,0,0] five using 25

/- 第 91 关 · 七进制从十六数下一位 · 参考解 -/
example :
      ∃ carry : Nat, (6+1=7*carry) ∧
      ∃ digits : List Nat, PMath.readsAs 7 digits (PMath.readIn 7 [1,6]+1) ∧ digits.head?=some (1+carry) := by
  pm_step carry : Nat where 6+1=7*carry using 1
  pm_finish digits : List Nat where PMath.readsAs 7 digits (PMath.readIn 7 [1,6]+1) ∧ digits.head?=some (1+carry) using [2,0]

/- 第 91A 关 · 七进制退位一次值多少 · 参考解 -/
example :
      ∃ singles : Nat, (2*7+singles=PMath.readIn 7 [3,0]) ∧
      ∃ digits : List Nat, PMath.readsAs 7 digits (2*7+singles-4) := by
  pm_step singles : Nat where 2*7+singles=PMath.readIn 7 [3,0] using 7
  pm_finish digits : List Nat where PMath.readsAs 7 digits (2*7+singles-4) using [2,3]

/- 第 92 关 · 二进制连续进位 · 参考解 -/
example :
      ∃ sum : Nat, (sum=PMath.readIn 2 [1,0,1]+PMath.readIn 2 [1,1]) ∧
      ∃ digits : List Nat, PMath.readsAs 2 digits sum := by
  pm_step sum : Nat where sum=PMath.readIn 2 [1,0,1]+PMath.readIn 2 [1,1] using 8
  pm_finish digits : List Nat where PMath.readsAs 2 digits sum using [1,0,0,0]

/- 第 92A 关 · 二进制左移一位为什么翻倍 · 参考解 -/
example (q u : Nat) :
      (2*q+u)*2+0=2*q*2+u*2 := by
  rw [Nat.add_zero]
  exact Nat.add_mul _ _ _

/- 第 93 关 · 二的整组与个位 · 参考解 -/
example :
      ∃ groups : Nat, (groups=PMath.readIn 2 [1,0,1]) ∧
      ∃ last : Nat, 2*groups+last=PMath.readIn 2 [1,0,1,1] ∧ last<2 := by
  pm_step groups : Nat where groups=PMath.readIn 2 [1,0,1] using 5
  pm_finish last : Nat where 2*groups+last=PMath.readIn 2 [1,0,1,1] ∧ last<2 using 1

/- 第 93A 关 · 把计数器从十进制译回二进制 · 参考解 -/
example :
      ∃ last : Nat, (last=13%2) ∧
      ∃ code : List Nat, PMath.readsAs 2 code 13 ∧ code.getLast?=some last := by
  pm_step last : Nat where last=13%2 using 1
  pm_finish code : List Nat where PMath.readsAs 2 code 13 ∧ code.getLast?=some last using [1,1,0,1]

/- 第 94 关 · 换个底数还能打包吗 · 参考解 -/
example (b q r : Nat) :
      b*(q+1)+r=b*q+(b+r) := by
  rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_assoc]

/- 第 94A 关 · 换一个底数，还能找回最后一位吗 · 参考解 -/
example (b q u n : Nat) (base : 2 ≤ b) (digit : u < b) (pos : 0 < n) :
    (b*q+u)%b = u ∧ (b*q+u)/b = q ∧ n/b < n := by
  have hb : 0 < b := by omega
  have last : (b*q+u)%b = u := by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt digit]
  have left : (b*q+u)/b = q := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt digit, Nat.add_zero]
  exact ⟨last, left, Nat.div_lt_self pos (by omega)⟩

/- 第 94B 关 · 把跨零退位搬到五进制 · 参考解 -/
example :
    ∃ counts : Nat × Nat, (counts.1+1 = 5 ∧ counts.2 = 2+5 ∧
      2*25 + 5*counts.1 + counts.2 = PMath.readIn 5 [3,0,2]) ∧
    ∃ result : List Nat, (PMath.readsAs 5 result (25*(2-1)+5*(counts.1-3)+(counts.2-4))) ∧
    ∃ checkDigits : List Nat, PMath.readsAs 5 checkDigits
      (PMath.readIn 5 result + PMath.readIn 5 [1,3,4]) := by
  pm_step counts : Nat × Nat where counts.1+1 = 5 ∧ counts.2 = 2+5 ∧ 2*25 + 5*counts.1 + counts.2 = PMath.readIn 5 [3,0,2] using (4,7)
  pm_step result : List Nat where PMath.readsAs 5 result (25*(2-1)+5*(counts.1-3)+(counts.2-4)) using [1,1,3]
  pm_finish checkDigits : List Nat where PMath.readsAs 5 checkDigits (PMath.readIn 5 result + PMath.readIn 5 [1,3,4]) using [3,0,2]

/- 第 95 关 · 从单位绳取出三份 · 参考解 -/
example :
      ∃ unit : Rat, (5*unit=1) ∧
      ∃ taken : Rat, taken=3*unit := by
  pm_step unit : Rat where 5*unit=1 using 1/5
  pm_finish taken : Rat where taken=3*unit using 3/5

/- 第 95A 关 · 零步、五步和走过一整条 · 参考解 -/
example :
      ∃ zeroPoint : Rat, (PMath.Mark 0 5 zeroPoint) ∧
      ∃ onePoint : Rat, (PMath.Mark 5 5 onePoint) ∧
      ∃ beyond : Rat, PMath.Mark 7 5 beyond ∧ onePoint < beyond ∧ ¬ PMath.Mark 7 0 beyond := by
  pm_step zeroPoint : Rat where PMath.Mark 0 5 zeroPoint using 0
  pm_step onePoint : Rat where PMath.Mark 5 5 onePoint using 1
  pm_finish beyond : Rat where PMath.Mark 7 5 beyond ∧ onePoint < beyond ∧ ¬ PMath.Mark 7 0 beyond using 7/5

/- 第 95B 关 · 切成四段，每段就一定是四分之一吗 · 参考解 -/
example :
      ∃ cut : List Nat, (cut.length=4 ∧ cut.sum=8 ∧ cut.all (fun n => n*4==8)) ∧
      ∃ share : Rat, share*8=5 ∧ share≠1/4 := by
  pm_step cut : List Nat where cut.length=4 ∧ cut.sum=8 ∧ cut.all (fun n => n*4==8) using [2,2,2,2]
  pm_finish share : Rat where share*8=5 ∧ share≠1/4 using 5/8

/- 第 95C 关 · 先选单位再开走 · 参考解 -/
example :
      ∃ cm : Nat, (cm=3*2) ∧
      ∃ a : Rat, (10*a=cm) ∧
      ∃ b : Rat, 6*b=cm := by
  pm_step cm : Nat where cm=3*2 using 6
  pm_step a : Rat where 10*a=cm using 3/5
  pm_finish b : Rat where 6*b=cm using 1

/- 第 96 关 · 百分位从哪里数 · 参考解 -/
example :
      ∃ unit : Rat, (100*unit=1) ∧
      ∃ count : Nat, count*unit=0.07 := by
  pm_step unit : Rat where 100*unit=1 using 1/100
  pm_finish count : Nat where count*unit=0.07 using 7

/- 第 96A 关 · 十分之一里面有几份千分之一 · 参考解 -/
example :
      ∃ hundred : Nat, ((hundred:Rat)/100=0.1) ∧
      ∃ thousand : Nat, (thousand:Rat)/1000=0.1 ∧ thousand=10*hundred := by
  pm_step hundred : Nat where (hundred:Rat)/100=0.1 using 10
  pm_finish thousand : Nat where (thousand:Rat)/1000=0.1 ∧ thousand=10*hundred using 100

/- 第 96B 关 · 零点二与五分之二 · 参考解 -/
example :
      ∃ a : Nat, (PMath.Mark a 5 0.2) ∧
      ∃ b : Nat, PMath.Mark b 10 (2/5) ∧ b≠2 := by
  pm_step a : Nat where PMath.Mark a 5 0.2 using 1
  pm_finish b : Nat where PMath.Mark b 10 (2/5) ∧ b≠2 using 4

/- 第 96C 关 · 步长可从一个单位验出来 · 参考解 -/
example (q : Nat) (pos : 0<q) (u v : Rat) (a : u*q=1) (b : v*q=1) :
      u=v := by
  have same := a.trans b.symm
  have divided := congrArg (fun x : Rat => x/q) same
  simpa only [Rat.mul_div_cancel (PMath.nonzeroScale pos)] using divided

/- 第 97 关 · 一半要看哪根绳 · 参考解 -/
example :
      ∃ first : Nat, (2*first=12) ∧
      ∃ second : Nat, (2*second=20) ∧
      ∃ gap : Nat, first+gap=second := by
  pm_step first : Nat where 2*first=12 using 6
  pm_step second : Nat where 2*second=20 using 10
  pm_finish gap : Nat where first+gap=second using second-first

/- 第 98 关 · 用相等小格约到最简 · 参考解 -/
example :
      ∃ allCells : Nat, (allCells=3*4) ∧
      ∃ fraction : Nat × Nat, PMath.lowest fraction ((8:Rat)/allCells) := by
  pm_step allCells : Nat where allCells=3*4 using 12
  pm_finish fraction : Nat × Nat where PMath.lowest fraction ((8:Rat)/allCells) using (2,3)

/- 第 98A 关 · 不同大小的格子能直接数吗 · 参考解 -/
example :
      ∃ whole : Nat, (whole=1+3) ∧
      ∃ part : Rat, part*whole=3 ∧ part≠1/2 := by
  pm_step whole : Nat where whole=1+3 using 4
  pm_finish part : Rat where part*whole=3 ∧ part≠1/2 using 3/4

/- 第 99 关 · 数轴上的第七小步 · 参考解 -/
example :
      ∃ whole : Nat, (4*whole≤7 ∧ 7<4*(whole+1)) ∧
      ∃ extra : Nat, (4*whole+extra=7) ∧
      ∃ written : Nat × Nat, written.2=4 ∧ (written.1:Rat)/written.2=whole+(extra:Rat)/4 := by
  pm_step whole : Nat where 4*whole≤7 ∧ 7<4*(whole+1) using 1
  pm_step extra : Nat where 4*whole+extra=7 using 3
  pm_finish written : Nat × Nat where written.2=4 ∧ (written.1:Rat)/written.2=whole+(extra:Rat)/4 using (7,4)

/- 第 99A 关 · 为什么分数在数轴上只有一个位置 · 参考解 -/
example (m n : Nat) (positive : 0 < n) :
      ∃ u : Rat, u * n = 1 ∧ PMath.Mark m n (m*u) ∧ ∀ y, PMath.Mark m n y → y = m*u := by
  refine ⟨1/(n : Rat), ?_⟩
  have step : (1/(n : Rat))*n=1 := Rat.div_mul_cancel (PMath.nonzeroScale positive)
  have here : PMath.Mark m n ((m : Rat)*(1/n)) := ⟨positive, by rw [Rat.mul_assoc, step, Rat.mul_one]⟩
  refine ⟨step, here, ?_⟩; intro y other
  exact (PMath.readMark other).trans (PMath.readMark here).symm

/- 第 99B 关 · 三张特殊分数牌和一张空尺 · 参考解 -/
example (p q : Nat) (positive : 0<q) :
      PMath.Mark 0 q 0 ∧ PMath.Mark q q 1 ∧ PMath.Mark q 1 (q:Rat) ∧ ¬∃ x, PMath.Mark p 0 x := by
  refine ⟨⟨positive, Rat.zero_mul _⟩, ?_⟩
  refine ⟨⟨positive, Rat.one_mul _⟩, ?_⟩
  refine ⟨⟨by decide, Rat.mul_one _⟩, ?_⟩
  rintro ⟨_,bad⟩; exact (Nat.lt_irrefl 0) bad.1

/- 第 99C 关 · 从一个刻度倒推整条单位 · 参考解 -/
example :
      ∃ one : Nat, (3*one=12) ∧
      ∃ whole : Nat, whole=4*one ∧ 3*whole=4*12 := by
  pm_step one : Nat where 3*one=12 using 4
  pm_finish whole : Nat where whole=4*one ∧ 3*whole=4*12 using 16

/- 第 100 关 · 五个标记有几段 · 参考解 -/
example :
      ∃ gaps : Nat, (gaps+1=5) ∧
      ∃ unit : Rat, gaps*unit=1 := by
  pm_step gaps : Nat where gaps+1=5 using 4
  pm_finish unit : Rat where gaps*unit=1 using 1/4

/- 第 101 关 · 每一份再细分 · 参考解 -/
example :
      ∃ fine : Nat, (fine=5*3) ∧
      ∃ colored : Nat, colored=2*3 ∧ (colored:Rat)/fine=2/5 := by
  pm_step fine : Nat where fine=5*3 using 15
  pm_finish colored : Nat where colored=2*3 ∧ (colored:Rat)/fine=2/5 using 2*3

/- 第 101A 关 · 同一点可以挂几张牌 · 参考解 -/
example :
      ∃ top : Nat, (5*top=3*20) ∧
      ∃ card : Nat × Nat, PMath.lowest card (15/25) ∧ PMath.lowest card ((top:Rat)/20) := by
  pm_step top : Nat where 5*top=3*20 using 12
  pm_finish card : Nat × Nat where PMath.lowest card (15/25) ∧ PMath.lowest card ((top:Rat)/20) using (3,5)

/- 第 102 关 · 把十分位换成百分位 · 参考解 -/
example :
      ∃ factor : Nat, (10*factor=100) ∧
      ∃ pieces : Nat, pieces=4*factor ∧ (pieces:Rat)/100=0.4 := by
  pm_step factor : Nat where 10*factor=100 using 10
  pm_finish pieces : Nat where pieces=4*factor ∧ (pieces:Rat)/100=0.4 using 40

/- 第 102A 关 · 小数尾零与整数尾零 · 参考解 -/
example :
      ∃ decimal : Rat, (2.5*decimal=2.50) ∧
      ∃ integer : Nat, 25*integer=250 := by
  pm_step decimal : Rat where 2.5*decimal=2.50 using 1
  pm_finish integer : Nat where 25*integer=250 using 10

/- 第 103 关 · 补上等值分数的分子 · 参考解 -/
example :
      ∃ scale : Nat, (7*scale=21) ∧
      ∃ top : Nat, top=4*scale ∧ (top:Rat)/21=4/7 := by
  pm_step scale : Nat where 7*scale=21 using 3
  pm_finish top : Nat where top=4*scale ∧ (top:Rat)/21=4/7 using 12

/- 第 103A 关 · 扩分与约分为什么互为逆操作 · 参考解 -/
example (p q k : Nat) (x : Rat) (hq : 0<q) (hk : 0<k) :
      PMath.Mark p q x ↔ PMath.Mark (p*k) (q*k) x := by
  constructor
  intro old
  exact ⟨Nat.mul_pos hq hk, PMath.moreTicks old k⟩
  intro fine
  have same : (x*(q : Rat))*(k : Rat)=(p : Rat)*(k : Rat) := by simpa only [Rat.natCast_mul, ← Rat.mul_assoc] using fine.2
  have cancel := congrArg (fun z : Rat => z/k) same
  exact ⟨hq, by simpa only [Rat.mul_div_cancel (PMath.nonzeroScale hk)] using cancel⟩

/- 第 103B 关 · 等值分数的传递 · 参考解 -/
example (x y z t : Rat) (a : x=y) (b : y=z) :
      x+t=z+t := by
  have same := a.trans b
  rw [same]

/- 第 104 关 · 做一把七十分之一的尺 · 参考解 -/
example :
      ∃ first : Nat, (first*7=5*70) ∧
      ∃ second : Nat, (second*10=7*70) ∧
      ∃ larger : Nat, larger=max first second := by
  pm_step first : Nat where first*7=5*70 using 50
  pm_step second : Nat where second*10=7*70 using 49
  pm_finish larger : Nat where larger=max first second using 50

/- 第 104A 关 · 选择更短的共同尺 · 参考解 -/
example :
      ∃ d : Nat, (0<d ∧ d%12=0 ∧ d%18=0) ∧
      ∃ p : Nat, (12*p=5*d) ∧
      ∃ q : Nat, 18*q=7*d := by
  pm_step d : Nat where 0<d ∧ d%12=0 ∧ d%18=0 using 36
  pm_step p : Nat where 12*p=5*d using 15
  pm_finish q : Nat where 18*q=7*d using 14

/- 第 104A 关 · 选择更短的共同尺 · 备选解 -/
example :
      ∃ d : Nat, (0<d ∧ d%12=0 ∧ d%18=0) ∧
      ∃ p : Nat, (12*p=5*d) ∧
      ∃ q : Nat, 18*q=7*d := by
  pm_step d : Nat where 0<d ∧ d%12=0 ∧ d%18=0 using 72
  pm_step p : Nat where 12*p=5*d using 30
  pm_finish q : Nat where 18*q=7*d using 28

/- 第 105 关 · 给错误的扩分找反例 · 参考解 -/
example :
      ∃ oldMark : Nat, (oldMark*3=2*12) ∧
      ∃ newMark : Nat, (newMark*4=3*12) ∧
      ∃ difference : Nat, oldMark+difference=newMark ∧ 0<difference := by
  pm_step oldMark : Nat where oldMark*3=2*12 using 8
  pm_step newMark : Nat where newMark*4=3*12 using 9
  pm_finish difference : Nat where oldMark+difference=newMark ∧ 0<difference using 1

/- 第 105A 关 · 任意两把分数尺都能通分 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (first : PMath.Mark a b x) (second : PMath.Mark c d y) :
      PMath.Mark (a*d) (b*d) x ∧ PMath.Mark (c*b) (b*d) y := by
  have positive := Nat.mul_pos first.1 second.1
  constructor
  exact ⟨positive, PMath.moreTicks first d⟩
  refine ⟨positive, ?_⟩
  rw [Nat.mul_comm b d]; exact PMath.moreTicks second b

/- 第 106 关 · 约分凭什么保留同一点 · 参考解 -/
example (a b k : Nat) (hb : 0<b) (hk : 0<k) :
      b*k>0 ∧ a*(b*k)=(a*k)*b := by
  constructor
  exact Nat.mul_pos hb hk
  ac_rfl

namespace PracticeEnv1

theorem PMath.onSharedGrid {a b c d : Nat} {x y : Rat} (first : PMath.Mark a b x) (second : PMath.Mark c d y) :
      PMath.Mark (a*d) (b*d) x ∧ PMath.Mark (c*b) (b*d) y := by
  have positive := Nat.mul_pos first.1 second.1
  constructor
  exact ⟨positive, PMath.moreTicks first d⟩
  refine ⟨positive, ?_⟩
  rw [Nat.mul_comm b d]; exact PMath.moreTicks second b

/- 第 106A 关 · 交叉相乘怎样判定同一个点 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x = y ↔ a*d = c*b := by
  obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
  constructor
  intro same; apply Rat.natCast_inj.mp; rw [← left.2, ← right.2, same]
  intro same; rw [PMath.readMark left, PMath.readMark right, same]

end PracticeEnv1

/- 第 107 关 · 自己选择共同刻度 · 参考解 -/
example :
      ∃ d : Nat, (0<d ∧ d%3=0 ∧ d%6=0) ∧
      ∃ a : Nat, (3*a=d) ∧
      ∃ b : Nat, (6*b=d) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer (((a+b:Nat):Rat)/d) := by
  pm_step d : Nat where 0<d ∧ d%3=0 ∧ d%6=0 using 6
  pm_step a : Nat where 3*a=d using d/3
  pm_step b : Nat where 6*b=d using d/6
  pm_finish answer : Nat × Nat where PMath.lowest answer (((a+b:Nat):Rat)/d) using (1,2)

/- 第 107 关 · 自己选择共同刻度 · 备选解 -/
example :
      ∃ d : Nat, (0<d ∧ d%3=0 ∧ d%6=0) ∧
      ∃ a : Nat, (3*a=d) ∧
      ∃ b : Nat, (6*b=d) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer (((a+b:Nat):Rat)/d) := by
  pm_step d : Nat where 0<d ∧ d%3=0 ∧ d%6=0 using 12
  pm_step a : Nat where 3*a=d using 4
  pm_step b : Nat where 6*b=d using 2
  pm_finish answer : Nat × Nat where PMath.lowest answer (((a+b:Nat):Rat)/d) using (1,2)

/- 第 107A 关 · 五分之一的格子怎样相接 · 参考解 -/
example :
      ∃ stay : Rat, (stay=3/5+0 ∧ PMath.Mark 3 5 stay) ∧
      ∃ whole : Rat, (whole=stay+2/5 ∧ PMath.Mark 5 5 whole) ∧
      ∃ last : Rat, last=stay+4/5 ∧ PMath.Mark 7 5 last := by
  pm_step stay : Rat where stay=3/5+0 ∧ PMath.Mark 3 5 stay using 3/5
  pm_step whole : Rat where whole=stay+2/5 ∧ PMath.Mark 5 5 whole using 1
  pm_finish last : Rat where last=stay+4/5 ∧ PMath.Mark 7 5 last using 7/5

/- 第 107B 关 · 同分母为何保持原刻度 · 参考解 -/
example {a b q : Nat} {x y : Rat} (hx : PMath.Mark a q x) (hy : PMath.Mark b q y) :
      x+y=((a+b : Nat) : Rat)/q ∧ x+0=x := by
  constructor
  apply PMath.readMark; refine ⟨hx.1, ?_⟩
  rw [Rat.add_mul, hx.2, hy.2, Rat.natCast_add]
  have still : PMath.Mark a q (x+0) := ⟨hx.1, by rw [Rat.add_mul, Rat.zero_mul, Rat.add_zero, hx.2]⟩
  exact (PMath.readMark still).trans (PMath.readMark hx).symm

/- 第 107C 关 · 一整减去余下的小段 · 参考解 -/
example :
      ∃ rest : Rat, (5/8+rest=1) ∧
      ∃ cells : Nat, ((cells:Rat)/16)=rest ∧ cells+10=16 := by
  pm_step rest : Rat where 5/8+rest=1 using 3/8
  pm_finish cells : Nat where ((cells:Rat)/16)=rest ∧ cells+10=16 using 6

/- 第 108 关 · 小数点对齐有何用 · 参考解 -/
example :
      ∃ first : Nat, ((first:Rat)/100=0.7) ∧
      ∃ total : Nat, (total=first+8) ∧
      ∃ value : Rat, value=total/100 := by
  pm_step first : Nat where (first:Rat)/100=0.7 using 70
  pm_step total : Nat where total=first+8 using 78
  pm_finish value : Rat where value=total/100 using (total:Rat)/100

/- 第 109 关 · 分数部分凑出一整 · 参考解 -/
example :
      ∃ quarters : Nat, ((quarters:Rat)/4=3/4+1/2) ∧
      ∃ carry : Nat, (4*carry+1=quarters) ∧
      ∃ whole : Nat, whole=1+1+carry := by
  pm_step quarters : Nat where (quarters:Rat)/4=3/4+1/2 using 5
  pm_step carry : Nat where 4*carry+1=quarters using 1
  pm_finish whole : Nat where whole=1+1+carry using 1+1+carry

/- 第 109A 关 · 接三段绳先把谁配一起 · 参考解 -/
example :
      ∃ pair : Rat, (pair=(2+3/7)+4/7) ∧
      ∃ total : Rat, total=pair+1/5 := by
  pm_step pair : Rat where pair=(2+3/7)+4/7 using 3
  pm_finish total : Rat where total=pair+1/5 using 16/5

/- 第 109B 关 · 带分数的整数部分可以先合并 · 参考解 -/
example (i j x y : Rat) :
      (i+x)+(j+y)=(i+j)+(x+y) := by
  rw [Rat.add_assoc i x]
  rw [Rat.add_left_comm x j, ← Rat.add_assoc]

/- 第 110 关 · 找到最小公分母 · 参考解 -/
example :
      ∃ d : Nat, (d=Nat.lcm 6 4) ∧
      ∃ a : Nat, (6*a=d) ∧
      ∃ top : Nat, top=a+d/4 ∧ (top:Rat)/d=1/6+1/4 := by
  pm_step d : Nat where d=Nat.lcm 6 4 using 12
  pm_step a : Nat where 6*a=d using 2
  pm_finish top : Nat where top=a+d/4 ∧ (top:Rat)/d=1/6+1/4 using 5

namespace PracticeEnv1

/- 第 110A 关 · 从共同尺推出异分母加法公式 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x+y = ((a*d+c*b : Nat) : Rat) / ((b*d : Nat) : Rat) := by
  obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
  apply PMath.readMark
  refine ⟨left.1, ?_⟩
  rw [Rat.add_mul, left.2, right.2]
  exact (Rat.natCast_add _ _).symm

end PracticeEnv1

/- 第 110B 关 · 只通分其中一个加数 · 参考解 -/
example :
      ∃ b : Nat, (6*b=12) ∧
      ∃ top : Nat, top=3+b ∧ (top:Rat)/12=1/4+1/6 := by
  pm_step b : Nat where 6*b=12 using 2
  pm_finish top : Nat where top=3+b ∧ (top:Rat)/12=1/4+1/6 using 5

/- 第 111 关 · 新卡出现在哪一组 · 参考解 -/
example :
      ∃ withNew : Nat, (withNew=(List.range 4).length) ∧
      ∃ total : Nat, total=6+withNew ∧ 2*total=5*4 := by
  pm_step withNew : Nat where withNew=(List.range 4).length using 4
  pm_finish total : Nat where total=6+withNew ∧ 2*total=5*4 using 10

/- 第 112 关 · 阶乘先约再相加 · 参考解 -/
example :
      ∃ leftTerm : Nat, (leftTerm*(2*2)=4*3*2*1) ∧
      ∃ rightTerm : Nat, (rightTerm*(1*6)=4*3*2*1) ∧
      ∃ total : Nat, total=leftTerm+rightTerm := by
  pm_step leftTerm : Nat where leftTerm*(2*2)=4*3*2*1 using 6
  pm_step rightTerm : Nat where rightTerm*(1*6)=4*3*2*1 using 4
  pm_finish total : Nat where total=leftTerm+rightTerm using 10

/- 第 113 关 · 同单位的份数为何能相加 · 参考解 -/
example (a b u : Nat) :
      a*u+b*u=(a+b)*u := by
  exact (Nat.add_mul a b u).symm

/- 第 113A 关 · 为什么分数加法可以换位、换括号 · 参考解 -/
example (x y z : Rat) :
      x+y=y+x ∧ (x+y)+z=x+(y+z) := by
  obtain ⟨q,a,b,c,hq,rfl,rfl,rfl⟩ := PMath.threeOnOneGrid x y z
  constructor
  simp only [PMath.joinTicks _ _ hq]
  exact congrArg (fun n => mkRat n q) (Int.add_comm a b)
  simp only [PMath.joinTicks _ _ hq]
  exact congrArg (fun n => mkRat n q) (Int.add_assoc a b c)

/- 第 113B 关 · 阶乘分母里的消去 · 参考解 -/
example :
      ∃ ordered : Nat, (ordered=6*5) ∧
      ∃ pairs : Nat, 2*pairs=ordered := by
  pm_step ordered : Nat where ordered=6*5 using 30
  pm_finish pairs : Nat where 2*pairs=ordered using 15

/- 第 114 关 · 三张饼四个人 · 参考解 -/
example :
      ∃ fromOne : Rat, (4*fromOne=1) ∧
      ∃ share : Rat, share=3*fromOne ∧ 4*share=3 := by
  pm_step fromOne : Rat where 4*fromOne=1 using 1/4
  pm_finish share : Rat where share=3*fromOne ∧ 4*share=3 using 3/4

/- 第 114A 关 · 两种平均分法落在同一点 · 参考解 -/
example :
      ∃ pieces : Nat, (pieces=5*8) ∧
      ∃ share : Rat, 8*share=5 ∧ share=5*(1/8) := by
  pm_step pieces : Nat where pieces=5*8 using 40
  pm_finish share : Rat where 8*share=5 ∧ share=5*(1/8) using 5/8

/- 第 115 关 · 换共同分母再比大小 · 参考解 -/
example :
      ∃ leftMark : Nat, (8*leftMark=24*5) ∧
      ∃ rightMark : Nat, (3*rightMark=24*2) ∧
      ∃ larger : Rat, (larger=(max leftMark rightMark:Nat)/ (24:Rat)) ∧
      (∀ a b unit : Rat, a<b → 0<unit → a*unit<b*unit) := by
  pm_step leftMark : Nat where 8*leftMark=24*5 using 15
  pm_step rightMark : Nat where 3*rightMark=24*2 using 16
  pm_step larger : Rat where larger=(max leftMark rightMark:Nat)/ (24:Rat) using 2/3
  intro a b unit order positive
  exact Rat.mul_lt_mul_of_pos_right order positive

/- 第 115A 关 · 分子相同，哪一份更长 · 参考解 -/
example :
      ∃ wide : Nat, (wide*3=2*15) ∧
      ∃ narrow : Nat, (narrow*5=2*15 ∧ narrow<wide) ∧
      ∃ empty : Rat, PMath.Mark 0 3 empty ∧ PMath.Mark 0 5 empty := by
  pm_step wide : Nat where wide*3=2*15 using 10
  pm_step narrow : Nat where narrow*5=2*15 ∧ narrow<wide using 6
  pm_finish empty : Rat where PMath.Mark 0 3 empty ∧ PMath.Mark 0 5 empty using 0

namespace PracticeEnv1

/- 第 115B 关 · 一般分数为什么可以交叉比大小 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x<y ↔ a*d<c*b := by
  obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
  have pos := PMath.positiveScale left.1
  rw [← Rat.mul_lt_mul_right (a:=x) (b:=y) pos, left.2, right.2]
  exact Rat.natCast_lt_natCast

end PracticeEnv1

namespace PracticeEnv1

/- 第 115C 关 · 同分子比较为什么要提到零 · 参考解 -/
example {p b d : Nat} {x y : Rat} (hx : PMath.Mark p b x) (hy : PMath.Mark p d y) (denOrder : b<d) :
      (0<p → y<x) ∧ (p=0 → y=x) := by
  obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
  constructor
  intro pos; have h := Nat.mul_lt_mul_of_pos_left denOrder pos
  apply (Rat.mul_lt_mul_right (PMath.positiveScale left.1)).mp; rw [left.2, right.2]; exact Rat.natCast_lt_natCast.mpr h
  intro zero; rw [PMath.readMark right, PMath.readMark left, zero, Nat.zero_mul, Nat.zero_mul]

end PracticeEnv1

/- 第 115D 关 · 两个分数，通分还是看半数 · 通分 -/
example (x y : Rat) (left : PMath.Mark 5 12 x) (right : PMath.Mark 7 13 y) :
      x<y := by
  have a : x*156=65 := PMath.moreTicks left 13
  have b : y*156=84 := PMath.moreTicks right 12
  apply (Rat.mul_lt_mul_right (c:=156) (by decide : (0:Rat)<156)).mp
  rw [a,b]; decide +kernel

/- 第 115D 关 · 两个分数，通分还是看半数 · 用一半作标记 -/
example (x y : Rat) (left : PMath.Mark 5 12 x) (right : PMath.Mark 7 13 y) :
      x<y := by
  have low : x<1/2 := by apply (Rat.mul_lt_mul_right (c:=12) (by decide : (0:Rat)<12)).mp; rw [show x*12=5 from left.2]; decide +kernel
  have high : (1/2:Rat)<y := by apply (Rat.mul_lt_mul_right (c:=13) (by decide : (0:Rat)<13)).mp; rw [show y*13=7 from right.2]; decide +kernel
  exact Std.lt_trans low high

/- 第 116 关 · 一段绳的三分之二 · 参考解 -/
example :
      ∃ onePart : Rat, (3*onePart=3/4) ∧
      ∃ answer : Rat, answer=2*onePart := by
  pm_step onePart : Rat where 3*onePart=3/4 using 1/4
  pm_finish answer : Rat where answer=2*onePart using 2*onePart

/- 第 116A 关 · 整体中的部分再取部分 · 参考解 -/
example :
      ∃ whole : Rat, (whole*(3/5)=12) ∧
      ∃ portion : Rat, portion*4=whole := by
  pm_step whole : Rat where whole*(3/5)=12 using 20
  pm_finish portion : Rat where portion*4=whole using 5

/- 第 116B 关 · 取一份再拼回原段 · 参考解 -/
example (w : Rat) :
      (w/4)*4=w ∧ w/4+w/4=w/2 := by
  constructor
  exact Rat.div_mul_cancel (by decide)
  grind

/- 第 117 关 · 两点之间差一小格 · 参考解 -/
example :
      ∃ first : Nat, (12*first=7*24) ∧
      ∃ second : Nat, (8*second=5*24) ∧
      ∃ distance : Nat, first+distance=second := by
  pm_step first : Nat where 12*first=7*24 using 14
  pm_step second : Nat where 8*second=5*24 using 15
  pm_finish distance : Nat where first+distance=second using 1

/- 第 118 关 · 剪去不同刻度的一段 · 参考解 -/
example :
      ∃ d : Nat, (0<d ∧ d%6=0 ∧ d%4=0) ∧
      ∃ leftCells : Nat, (leftCells=5*(d/6)-d/4) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((leftCells:Rat)/d) := by
  pm_step d : Nat where 0<d ∧ d%6=0 ∧ d%4=0 using 12
  pm_step leftCells : Nat where leftCells=5*(d/6)-d/4 using 5*(d/6)-d/4
  pm_finish answer : Nat × Nat where PMath.lowest answer ((leftCells:Rat)/d) using (7,12)

/- 第 118 关 · 剪去不同刻度的一段 · 备选解 -/
example :
      ∃ d : Nat, (0<d ∧ d%6=0 ∧ d%4=0) ∧
      ∃ leftCells : Nat, (leftCells=5*(d/6)-d/4) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((leftCells:Rat)/d) := by
  pm_step d : Nat where 0<d ∧ d%6=0 ∧ d%4=0 using 24
  pm_step leftCells : Nat where leftCells=5*(d/6)-d/4 using 14
  pm_finish answer : Nat × Nat where PMath.lowest answer ((leftCells:Rat)/d) using (7,12)

/- 第 118A 关 · 从带分数借来一整 · 参考解 -/
example :
      ∃ cells : Nat, (cells=6+1) ∧
      ∃ leftOver : Rat, (PMath.Mark (cells-5) 6 leftOver ∧ leftOver+5/6=1+1/6) ∧
      ∃ still : Rat, (still=leftOver-0) ∧
      ∃ endPoint : Rat, endPoint=still-still := by
  pm_step cells : Nat where cells=6+1 using 7
  pm_step leftOver : Rat where PMath.Mark (cells-5) 6 leftOver ∧ leftOver+5/6=1+1/6 using 1/3
  pm_step still : Rat where still=leftOver-0 using 1/3
  pm_finish endPoint : Rat where endPoint=still-still using 0

/- 第 118B 关 · 加回去的那一段为什么唯一 · 参考解 -/
example (x y : Rat) (fits : y≤x) :
      ∃ r : Rat, 0≤r ∧ y+r=x ∧ ∀ s, y+s=x → s=r := by
  refine ⟨x-y, (Rat.le_iff_sub_nonneg y x).mp fits, ?_⟩
  have back : y+(x-y)=x := by rw [Rat.add_comm, Rat.sub_add_cancel]
  refine ⟨back, ?_⟩; intro s same
  exact Rat.add_left_cancel y (same.trans back.symm)

namespace PracticeEnv1

/- 第 118C 关 · 从剪去的格数推出分数减法 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) (fits : y≤x) :
      x-y = ((a*d-c*b : Nat) : Rat) / ((b*d : Nat) : Rat) := by
  obtain ⟨left,right⟩ := PMath.onSharedGrid hx hy
  have order := Rat.mul_le_mul_of_nonneg_right fits (Rat.le_of_lt (PMath.positiveScale left.1))
  rw [left.2, right.2] at order; have enough := Rat.natCast_le_natCast.mp order
  apply PMath.readMark; refine ⟨left.1, ?_⟩
  rw [PMath.differenceTimes, left.2, right.2]
  exact (PMath.countDifference enough).symm

end PracticeEnv1

/- 第 118D 关 · 同分母相减和两种零情形 · 参考解 -/
example {a b q : Nat} {x y : Rat} (hx : PMath.Mark a q x) (hy : PMath.Mark b q y) (fits : b≤a) :
      x-y=((a-b : Nat) : Rat)/q ∧ x-0=x ∧ x-x=0 := by
  constructor
  apply PMath.readMark; refine ⟨hx.1, ?_⟩
  rw [PMath.differenceTimes, hx.2, hy.2, PMath.countDifference fits]
  constructor
  simpa only [Rat.add_zero] using (Rat.sub_add_cancel (a:=x) (b:=0))
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

/- 第 119 关 · 两个整换成百分位 · 参考解 -/
example :
      ∃ units : Nat, (units=2*100) ∧
      ∃ leftover : Nat, (leftover+38=units) ∧
      ∃ value : Rat, value=(leftover:Rat)/100 := by
  pm_step units : Nat where units=2*100 using 200
  pm_step leftover : Nat where leftover+38=units using 162
  pm_finish value : Rat where value=(leftover:Rat)/100 using (leftover:Rat)/100

/- 第 119A 关 · 过一个整数需要借几份 · 参考解 -/
example :
      ∃ borrow : Nat, (borrow=8+1) ∧
      ∃ length : Rat, length=(2-1:Rat)+(borrow-5:Nat)/(8:Rat) ∧ length+(1+5/8)=3+1/8 := by
  pm_step borrow : Nat where borrow=8+1 using 9
  pm_finish length : Rat where length=(2-1:Rat)+(borrow-5:Nat)/(8:Rat) ∧ length+(1+5/8)=3+1/8 using 3/2

/- 第 119B 关 · 给两条差同时加一段 · 参考解 -/
example (x y t : Rat) :
      (x+t)-(y+t)=x-y := by
  apply Rat.add_right_cancel (y+t)
  rw [Rat.sub_add_cancel, ← Rat.add_assoc, Rat.sub_add_cancel]

/- 第 120 关 · 同剪一段再比较 · 参考解 -/
example :
      ∃ a : Rat, (a=3/4-1/6) ∧
      ∃ b : Rat, (b=2/3-1/6) ∧
      ∃ gap : Rat, (b+gap=a ∧ gap=3/4-2/3) ∧
      (∀ a b t : Rat, (a-t)-(b-t)=a-b) := by
  pm_step a : Rat where a=3/4-1/6 using 7/12
  pm_step b : Rat where b=2/3-1/6 using 1/2
  pm_step gap : Rat where b+gap=a ∧ gap=3/4-2/3 using 1/12
  intro a b t
  apply Rat.add_right_cancel (b-t)
  rw [Rat.sub_add_cancel]
  grind

/- 第 120A 关 · 减号两侧和括号能随便挪吗 · 参考解 -/
example :
      ∃ forward : Rat, (forward+1/3=5/6 ∧ (1/3:Rat)<5/6) ∧
      ∃ twice : Rat, (twice=(1-1/2)-1/4) ∧
      ∃ once : Rat, once=1-(1/2-1/4) ∧ once≠twice := by
  pm_step forward : Rat where forward+1/3=5/6 ∧ (1/3:Rat)<5/6 using 1/2
  pm_step twice : Rat where twice=(1-1/2)-1/4 using 1/4
  pm_finish once : Rat where once=1-(1/2-1/4) ∧ once≠twice using 3/4

/- 第 120B 关 · 较大的点为什么多出一段正长 · 参考解 -/
example (x y : Rat) :
      x<y ↔ ∃ g : Rat, 0<g ∧ x+g=y := by
  constructor
  intro h; refine ⟨y-x, (Rat.lt_iff_sub_pos x y).mp h, ?_⟩
  rw [Rat.add_comm, Rat.sub_add_cancel]
  rintro ⟨g,positive,arrives⟩
  have move := (Rat.add_lt_add_left (c:=x)).mpr positive
  simpa only [Rat.add_zero, arrives] using move

/- 第 120C 关 · 看见分子大就一定能剪吗 · 参考解 -/
example :
      ∃ original : Nat, (9*original=4*45) ∧
      ∃ missing : Nat, original+missing=3*(45/5) ∧ 0<missing := by
  pm_step original : Nat where 9*original=4*45 using 20
  pm_finish missing : Nat where original+missing=3*(45/5) ∧ 0<missing using 7

/- 第 121 关 · 取一个分数的几分之几 · 参考解 -/
example :
      ∃ unit : Rat, (5*unit=2/3) ∧
      ∃ value : Nat × Nat, PMath.lowest value (3*unit) := by
  pm_step unit : Rat where 5*unit=2/3 using 2/15
  pm_finish value : Nat × Nat where PMath.lowest value (3*unit) using (2,5)

/- 第 121A 关 · 一个量的零倍和一半 · 参考解 -/
example :
      ∃ half : Rat, (half+half=3/8) ∧
      ∃ none : Rat, none=0*half := by
  pm_step half : Rat where half+half=3/8 using 3/16
  pm_finish none : Rat where none=0*half using 0

/- 第 122 关 · 小数点阵的面积单位 · 参考解 -/
example :
      ∃ cells : Nat, (cells=3*4) ∧
      ∃ cellArea : Rat, (100*cellArea=1) ∧
      ∃ area : Rat, area=cells*cellArea ∧ area=0.3*0.4 := by
  pm_step cells : Nat where cells=3*4 using 12
  pm_step cellArea : Rat where 100*cellArea=1 using 1/100
  pm_finish area : Rat where area=cells*cellArea ∧ area=0.3*0.4 using cells*cellArea

/- 第 122A 关 · 零份、一份与先约后乘 · 参考解 -/
example :
      ∃ zero : Rat, (zero=0*(7/12)) ∧
      ∃ one : Rat, (one=1*(7/12)) ∧
      ∃ red : Nat × Nat, (red.1*6=18 ∧ red.2*6=12) ∧
      ∃ value : Nat × Nat, PMath.lowest value ((red.1:Rat)/(5*red.2)) ∧ PMath.lowest value (one*(18/35)) := by
  pm_step zero : Rat where zero=0*(7/12) using 0
  pm_step one : Rat where one=1*(7/12) using 7/12
  pm_step red : Nat × Nat where red.1*6=18 ∧ red.2*6=12 using (3,2)
  pm_finish value : Nat × Nat where PMath.lowest value ((red.1:Rat)/(5*red.2)) ∧ PMath.lowest value (one*(18/35)) using (3,10)

/- 第 123 关 · 用面积解释分数乘法 · 参考解 -/
example :
      ∃ wholeCells : Nat, (wholeCells=4*3) ∧
      ∃ shade : Nat, (shade=3*2) ∧
      ∃ area : Rat, (area=(shade:Rat)/wholeCells ∧ area=(3/4)*(2/3)) ∧
      (∀ (a c : Int) (b d : Nat), 0<b → 0<d → (Rat.divInt a b)*(Rat.divInt c d)=Rat.divInt (a*c) ((b:Int)*d)) := by
  pm_step wholeCells : Nat where wholeCells=4*3 using 12
  pm_step shade : Nat where shade=3*2 using 6
  pm_step area : Rat where area=(shade:Rat)/wholeCells ∧ area=(3/4)*(2/3) using 1/2
  intro a c b d _hb _hd
  exact Rat.divInt_mul_divInt a c

/- 第 123A 关 · 用小格推导分数乘积 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) :
      x*y = ((a*c : Nat) : Rat) / ((b*d : Nat) : Rat) := by
  apply PMath.readMark; refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  simp only [Rat.natCast_mul]
  have grid : x*y*((b:Rat)*d)=(x*b)*(y*d) := PMath.groupRectangle _ _ _ _
  rw [grid, hx.2, hy.2]

/- 第 123B 关 · 把一张面积图转过来 · 参考解 -/
example :
      ∃ shaded : Nat, (shaded=2*3) ∧
      ∃ size : Rat, size*30=shaded ∧ size=(2/5)*(3/6) := by
  pm_step shaded : Nat where shaded=2*3 using 6
  pm_finish size : Rat where size*30=shaded ∧ size=(2/5)*(3/6) using 1/5

/- 第 123C 关 · 把一个长方形再放大一倍 · 参考解 -/
example (x y : Rat) :
      x*(y+y)=x*y+x*y := by
  exact Rat.mul_add x y y

/- 第 124 关 · 留下的是哪一份 · 参考解 -/
example :
      ∃ kept : Rat, (kept+2/5=1) ∧
      ∃ water : Rat, water=15*kept := by
  pm_step kept : Rat where kept+2/5=1 using 3/5
  pm_finish water : Rat where water=15*kept using 15*kept

/- 第 124A 关 · 看出共同因数再巧算 · 参考解 -/
example :
      ∃ factor : Rat, (factor=5/8+3/8) ∧
      ∃ sum : Rat, (sum=(7/11)*factor ∧ sum=(7/11)*(5/8)+(7/11)*(3/8)) ∧
      ∃ mid : Rat, (mid=(4/9)*(9/4)) ∧
      ∃ product : Rat, product=mid*(7/8) ∧ product=(4/9)*(7/8)*(9/4) := by
  pm_step factor : Rat where factor=5/8+3/8 using 1
  pm_step sum : Rat where sum=(7/11)*factor ∧ sum=(7/11)*(5/8)+(7/11)*(3/8) using 7/11
  pm_step mid : Rat where mid=(4/9)*(9/4) using 1
  pm_finish product : Rat where product=mid*(7/8) ∧ product=(4/9)*(7/8)*(9/4) using 7/8

/- 第 124B 关 · 矩形转向与三因数分组 · 参考解 -/
example (x y z : Rat) :
      x*y=y*x ∧ (x*y)*z=x*(y*z) := by
  obtain ⟨q,a,b,c,_hq,rfl,rfl,rfl⟩ := PMath.threeOnOneGrid x y z
  constructor
  simp only [Rat.mkRat_mul_mkRat]
  rw [Int.mul_comm a b]
  simp only [Rat.mkRat_mul_mkRat]
  rw [Int.mul_assoc, Nat.mul_assoc]

/- 第 124C 关 · 切开矩形为什么得到分配律 · 参考解 -/
example (x y z : Rat) :
      x*(y+z)=x*y+x*z := by
  obtain ⟨q,a,b,c,hq,rfl,rfl,rfl⟩ := PMath.threeOnOneGrid x y z
  rw [PMath.joinTicks b c hq]; simp only [Rat.mkRat_mul_mkRat]
  rw [PMath.joinTicks _ _ (Nat.mul_pos hq hq)]
  rw [Int.mul_add]

/- 第 125 关 · 比原数多出多少 · 参考解 -/
example :
      ∃ extra : Rat, (1+extra=4/3) ∧
      ∃ gain : Rat, gain=extra*(3/5) ∧ gain+3/5=(3/5)*(4/3) := by
  pm_step extra : Rat where 1+extra=4/3 using 1/3
  pm_finish gain : Rat where gain=extra*(3/5) ∧ gain+3/5=(3/5)*(4/3) using 1/5

/- 第 125A 关 · 乘积变大还是变小 · 参考解 -/
example (x k : Rat) (positive : 0<x) :
      (x*k<x ↔ k<1) ∧ (x<x*k ↔ 1<k) ∧ x*1=x := by
  constructor
  simpa only [Rat.mul_one] using (Rat.mul_lt_mul_left (a:=k) (b:=1) positive)
  constructor
  simpa only [Rat.mul_one] using (Rat.mul_lt_mul_left (a:=1) (b:=k) positive)
  exact Rat.mul_one x

/- 第 125B 关 · 为什么乘零得零、乘一保持原数 · 参考解 -/
example (x : Rat) :
      x*0=0 ∧ x*1=x := by
  have same : x*0+x*0=x*0 := by rw [← Rat.mul_add, Rat.zero_add]
  have zero : x*0=0 := Rat.add_left_cancel (x*0) (same.trans (Rat.add_zero _).symm)
  refine ⟨zero, ?_⟩
  rw [← Rat.mkRat_self x, show (1:Rat)=mkRat 1 1 by decide +kernel]
  rw [Rat.mkRat_mul_mkRat, Int.mul_one, Nat.mul_one]

/- 第 125C 关 · 乘一个正数总会放大吗 · 参考解 -/
example :
      ∃ up : Rat, (up=(6/7)*(7/6) ∧ up>6/7) ∧
      ∃ down : Rat, down=(6/7)*(6/7) ∧ down<6/7 := by
  pm_step up : Rat where up=(6/7)*(7/6) ∧ up>6/7 using 1
  pm_finish down : Rat where down=(6/7)*(6/7) ∧ down<6/7 using 36/49

/- 第 126 关 · 绳中装得下多少小段 · 参考解 -/
example :
      ∃ eighths : Nat, ((eighths:Rat)/8=3/4) ∧
      ∃ pieces : Nat, pieces=eighths ∧ (pieces:Rat)*(1/8)=3/4 := by
  pm_step eighths : Nat where (eighths:Rat)/8=3/4 using 6
  pm_finish pieces : Nat where pieces=eighths ∧ (pieces:Rat)*(1/8)=3/4 using 6

/- 第 126A 关 · 商是哪个缺少的因数 · 参考解 -/
example (x y : Rat) (nonzero : y≠0) :
      ∃ q : Rat, q*y=x ∧ ∀ t, t*y=x → t=q := by
  refine ⟨x/y, ?_⟩
  refine ⟨Rat.div_mul_cancel nonzero, ?_⟩
  intro t same
  have divided := congrArg (fun z : Rat => z/y) same
  simpa only [Rat.mul_div_cancel nonzero] using divided

/- 第 126B 关 · 同一商的两种问题 · 参考解 -/
example :
      ∃ bottles : Nat, ((bottles:Rat)*(1/4)=3/2) ∧
      ∃ each : Rat, bottles*each=3/2 := by
  pm_step bottles : Nat where (bottles:Rat)*(1/4)=3/2 using 6
  pm_finish each : Rat where bottles*each=3/2 using 1/4

/- 第 127 关 · 乘什么能撤销除数 · 参考解 -/
example :
      ∃ undo : Rat, ((4/5)*undo=1) ∧
      ∃ value : Nat × Nat, (PMath.lowest value ((2/3)*undo)) ∧
      (∀ a b x : Rat, b≠0 → x*b=a → x=a*b⁻¹) := by
  pm_step undo : Rat where (4/5)*undo=1 using 5/4
  pm_step value : Nat × Nat where PMath.lowest value ((2/3)*undo) using (5,6)
  intro a b x nonzero product
  rw [← product]
  rw [Rat.mul_assoc]
  rw [Rat.mul_inv_cancel b nonzero, Rat.mul_one]

/- 第 127A 关 · 为什么只翻转除数 · 参考解 -/
example {a b c d : Nat} {x y : Rat} (hx : PMath.Mark a b x) (hy : PMath.Mark c d y) (numerator : 0<c) :
      x/y = ((a*d : Nat) : Rat) / ((b*c : Nat) : Rat) := by
  have nz : y≠0 := fun h => PMath.nonzeroScale numerator (by rw [← hy.2, h, Rat.zero_mul])
  apply PMath.readMark; refine ⟨Nat.mul_pos hx.1 numerator, ?_⟩
  simp only [Rat.natCast_mul]; rw [← hy.2]
  have regroup : (x/y)*((b:Rat)*(y*d))=((x/y)*y*b)*d := by rw [← Rat.mul_assoc, PMath.groupRectangle, ← Rat.mul_assoc (x/y*y) b d]
  rw [regroup, Rat.div_mul_cancel nz, hx.2]

/- 第 128 关 · 换单位后倒果汁 · 参考解 -/
example :
      ∃ volume : Nat, ((volume:Rat)/100=0.9) ∧
      ∃ cup : Nat, ((cup:Rat)/100=0.15) ∧
      ∃ number : Nat, cup*number=volume := by
  pm_step volume : Nat where (volume:Rat)/100=0.9 using 90
  pm_step cup : Nat where (cup:Rat)/100=0.15 using 15
  pm_finish number : Nat where cup*number=volume using volume/cup

/- 第 128A 关 · 零量、单位除数和自除 · 参考解 -/
example :
      ∃ empty : Rat, (empty*(3/5)=0) ∧
      ∃ byOne : Rat, (byOne*1=3/5) ∧
      ∃ self : Rat, self*(3/5)=3/5 := by
  pm_step empty : Rat where empty*(3/5)=0 using 0
  pm_step byOne : Rat where byOne*1=3/5 using 3/5
  pm_finish self : Rat where self*(3/5)=3/5 using 1

/- 第 128B 关 · 零被分与非零数自除的一般规律 · 参考解 -/
example (x : Rat) (nonzero : x≠0) :
      0/x=0 ∧ x/x=1 ∧ x/1=x := by
  constructor
  rw [Rat.div_def, Rat.zero_mul]
  constructor
  rw [Rat.div_def, Rat.mul_inv_cancel x nonzero]
  rw [Rat.div_def, show (1:Rat)⁻¹=1 by decide +kernel, Rat.mul_one]

/- 第 128C 关 · 零为什么不能作除数 · 参考解 -/
example (a : Rat) (nonzero : a≠0) :
      (¬∃ z : Rat, z*0=a) ∧ (∃ r s : Rat, r≠s ∧ r*0=0 ∧ s*0=0) := by
  constructor
  rintro ⟨z,h⟩
  rw [Rat.mul_zero] at h
  exact nonzero h.symm
  exact ⟨0,1,by decide +kernel⟩

/- 第 128D 关 · 量杯没有装到整杯 · 参考解 -/
example :
      ∃ amount : Rat, (amount*0.2=0.7) ∧
      ∃ full : Nat, (full:Rat)≤amount ∧ amount<full+1 := by
  pm_step amount : Rat where amount*0.2=0.7 using 3.5
  pm_finish full : Nat where (full:Rat)≤amount ∧ amount<full+1 using 3

/- 第 129 关 · 除完也可以变大 · 参考解 -/
example :
      ∃ perWhole : Nat, ((perWhole:Rat)*(1/4)=1) ∧
      ∃ portions : Nat, portions=2*perWhole ∧ (portions:Rat)*(1/4)=2 := by
  pm_step perWhole : Nat where (perWhole:Rat)*(1/4)=1 using 4
  pm_finish portions : Nat where portions=2*perWhole ∧ (portions:Rat)*(1/4)=2 using 8

/- 第 129A 关 · 比一大、比一小与除号的顺序 · 参考解 -/
example :
      ∃ bigger : Rat, (bigger*(1/2)=3/4 ∧ 3/4<bigger) ∧
      ∃ smaller : Rat, (smaller*(3/2)=3/4 ∧ smaller<3/4) ∧
      ∃ swapped : Rat, (swapped*(3/4)=1/2 ∧ swapped≠bigger) ∧
      ∃ left : Rat, (left=(1/(1/2))/(1/4)) ∧
      ∃ right : Rat, right=1/((1/2)/(1/4)) ∧ right≠left := by
  pm_step bigger : Rat where bigger*(1/2)=3/4 ∧ 3/4<bigger using 3/2
  pm_step smaller : Rat where smaller*(3/2)=3/4 ∧ smaller<3/4 using 1/2
  pm_step swapped : Rat where swapped*(3/4)=1/2 ∧ swapped≠bigger using 2/3
  pm_step left : Rat where left=(1/(1/2))/(1/4) using 8
  pm_finish right : Rat where right=1/((1/2)/(1/4)) ∧ right≠left using 1/2

/- 第 129B 关 · 正除数越大，商为何越小 · 参考解 -/
example (x a b : Rat) (juice : 0<x) (cup : 0<a) (order : a<b) :
      x/b<x/a := by
  have big : 0<b := by grind
  have portions : 0<x/a := by rw [Rat.div_def]; exact Rat.mul_pos juice (Rat.inv_pos.mpr cup)
  apply (Rat.div_lt_iff big).mpr
  have compare := Rat.mul_lt_mul_of_pos_left order portions
  have nonzero : a≠0 := by intro eq; rw [eq] at cup; exact Rat.lt_irrefl cup
  simpa only [Rat.div_mul_cancel nonzero] using compare

/- 第 130 关 · 每人分得的是已知量 · 参考解 -/
example :
      ∃ oneThirds : Nat, (oneThirds=2*3) ∧
      ∃ people : Nat, people*2=oneThirds ∧ (people:Rat)*(2/3)=2 := by
  pm_step oneThirds : Nat where oneThirds=2*3 using 6
  pm_finish people : Nat where people*2=oneThirds ∧ (people:Rat)*(2/3)=2 using 3

/- 第 130A 关 · 相同比例放大两量，商还相等 · 参考解 -/
example (x d k : Rat) (hd : d≠0) (hk : k≠0) :
      (x*k)/(d*k)=x/d := by
  have test : (x/d)*(d*k)=x*k := by rw [← Rat.mul_assoc, Rat.div_mul_cancel hd]
  have eq := congrArg (fun v : Rat => v/(d*k)) test
  simpa only [Rat.mul_div_cancel (fun h => (Rat.mul_eq_zero.mp h).elim hd hk : d*k≠0)] using eq.symm

/- 第 131 关 · 修复取整误差 · 参考解 -/
example :
      ∃ wrong : Rat, (wrong=((3/2:Nat):Rat)/((4/3:Nat):Rat) ∧ wrong*(2/3)≠3/4) ∧
      ∃ right : Nat × Nat, PMath.lowest right ((3/4)/(2/3)) := by
  pm_step wrong : Rat where wrong=((3/2:Nat):Rat)/((4/3:Nat):Rat) ∧ wrong*(2/3)≠3/4 using 1
  pm_finish right : Nat × Nat where PMath.lowest right ((3/4)/(2/3)) using (9,8)

/- 第 131A 关 · 除法在哪一边可以分开算 · 参考解 -/
example (x y d : Rat) (nonzero : d≠0) :
      (x+y)/d=x/d+y/d ∧ (x-y)/d=x/d-y/d ∧ (1/2:Rat)/(1/4+1/4)≠(1/2)/(1/4)+(1/2)/(1/4) := by
  have cancel : ∀ u v : Rat, u*d=v*d → u=v := by intro u v h; simpa only [Rat.mul_div_cancel nonzero] using congrArg (fun z : Rat => z/d) h
  constructor
  apply cancel; rw [Rat.div_mul_cancel nonzero, Rat.add_mul, Rat.div_mul_cancel nonzero, Rat.div_mul_cancel nonzero]
  constructor
  apply cancel; rw [Rat.div_mul_cancel nonzero, PMath.differenceTimes, Rat.div_mul_cancel nonzero, Rat.div_mul_cancel nonzero]
  decide +kernel

/- 第 132 关 · 主分数线上下同乘 · 参考解 -/
example :
      ∃ scale : Nat, (scale=Nat.lcm 2 4) ∧
      ∃ top : Nat, (((top:Rat))=scale*(1/2)) ∧
      ∃ bottom : Nat, ((bottom:Rat)=scale*(3/4)) ∧
      ∃ answer : Rat, (answer=(top:Rat)/bottom ∧ answer=(1/2)/(3/4)) ∧
      (∀ n d k : Int, d≠0 → k≠0 → Rat.divInt (n*k) (d*k)=Rat.divInt n d) := by
  pm_step scale : Nat where scale=Nat.lcm 2 4 using 4
  pm_step top : Nat where ((top:Rat))=scale*(1/2) using 2
  pm_step bottom : Nat where (bottom:Rat)=scale*(3/4) using 3
  pm_step answer : Rat where answer=(top:Rat)/bottom ∧ answer=(1/2)/(3/4) using (top:Rat)/bottom
  intro n d k _den scaleNonzero
  exact Rat.divInt_mul_right scaleNonzero

/- 第 132A 关 · 添括号找到主分数线 · 参考解 -/
example :
      ∃ a : Rat, (a*2=3/4) ∧
      ∃ b : Rat, b*(4/2)=3 ∧ b≠a := by
  pm_step a : Rat where a*2=3/4 using 3/8
  pm_finish b : Rat where b*(4/2)=3 ∧ b≠a using 3/2

/- 第 133 关 · 上下同时清除内层分母 · 参考解 -/
example :
      ∃ bottom : Nat, ((bottom:Rat)=6*(5/6)) ∧
      ∃ top : Nat, ((top:Rat)=6*(1/3+1/2)) ∧
      ∃ answer : Rat, answer=(top:Rat)/bottom := by
  pm_step bottom : Nat where (bottom:Rat)=6*(5/6) using 5
  pm_step top : Nat where (top:Rat)=6*(1/3+1/2) using 5
  pm_finish answer : Rat where answer=(top:Rat)/bottom using 1

/- 第 133A 关 · 消分母要照顾每一项 · 参考解 -/
example :
      ∃ top : Nat, ((top:Rat)=12*(1/2+1/3)) ∧
      ∃ bottom : Nat, (bottom:Rat)=12*(1/4) := by
  pm_step top : Nat where (top:Rat)=12*(1/2+1/3) using 10
  pm_finish bottom : Nat where (bottom:Rat)=12*(1/4) using 3

/- 第 134 关 · 用一千克作基数 · 参考解 -/
example :
      ∃ cents : Nat, ((cents:Rat)/100=0.6) ∧
      ∃ unitPrice : Rat, unitPrice*0.8=(cents:Rat)/100 := by
  pm_step cents : Nat where (cents:Rat)/100=0.6 using 60
  pm_finish unitPrice : Rat where unitPrice*0.8=(cents:Rat)/100 using 0.75

/- 第 134A 关 · 食谱中的单位价格 · 参考解 -/
example :
      ∃ small : Rat, (small*3=4.5) ∧
      ∃ unit : Rat, unit*1.5=4.5 ∧ unit=2*small := by
  pm_step small : Rat where small*3=4.5 using 1.5
  pm_finish unit : Rat where unit*1.5=4.5 ∧ unit=2*small using 3

/- 第 134B 关 · 两层分数线怎样读 · 参考解 -/
example (a b c : Rat) (hb : b≠0) (hc : c≠0) :
      ((a/b)/c*c)*b=a := by
  rw [Rat.div_mul_cancel hc]
  exact Rat.div_mul_cancel hb

/- 第 135 关 · 把二十五人换成一百人 · 参考解 -/
example :
      ∃ scale : Nat, (25*scale=100) ∧
      ∃ percent : Nat, percent=5*scale ∧ 25*percent=5*100 := by
  pm_step scale : Nat where 25*scale=100 using 4
  pm_finish percent : Nat where percent=5*scale ∧ 25*percent=5*100 using 5*scale

/- 第 135A 关 · 百分数也可能大于一百 · 参考解 -/
example :
      ∃ multiple : Nat, (12*multiple=15*100) ∧
      ∃ growth : Nat, 100+growth=multiple := by
  pm_step multiple : Nat where 12*multiple=15*100 using 125
  pm_finish growth : Nat where 100+growth=multiple using 25

/- 第 136 关 · 涨价用原价作基数 · 参考解 -/
example :
      ∃ increase : Rat, (increase=80*(25/100)) ∧
      ∃ newPrice : Rat, newPrice=80+increase := by
  pm_step increase : Rat where increase=80*(25/100) using 20
  pm_finish newPrice : Rat where newPrice=80+increase using 80+increase

/- 第 136A 关 · 反求打折前的原价 · 参考解 -/
example :
      ∃ one : Rat, (8*one=36) ∧
      ∃ price : Rat, price=10*one ∧ price*0.8=36 := by
  pm_step one : Rat where 8*one=36 using 4.5
  pm_finish price : Rat where price=10*one ∧ price*0.8=36 using 45

/- 第 137 关 · 相对误差该除以谁 · 参考解 -/
example :
      ∃ error : Nat, (80+error=84) ∧
      ∃ percent : Nat, 80*percent=error*100 := by
  pm_step error : Nat where 80+error=84 using 4
  pm_finish percent : Nat where 80*percent=error*100 using 5

/- 第 137A 关 · 百分点和百分比 · 参考解 -/
example :
      ∃ points : Nat, (40+points=50) ∧
      ∃ percent : Nat, 40*percent=points*100 := by
  pm_step points : Nat where 40+points=50 using 10
  pm_finish percent : Nat where 40*percent=points*100 using 25

/- 第 138 关 · 第二次的基数变了 · 参考解 -/
example :
      ∃ afterUp : Rat, (afterUp=100*(1+20/100)) ∧
      ∃ discount : Rat, (discount=afterUp*(20/100)) ∧
      ∃ finalPrice : Rat, finalPrice=afterUp-discount := by
  pm_step afterUp : Rat where afterUp=100*(1+20/100) using 120
  pm_step discount : Rat where discount=afterUp*(20/100) using afterUp*(20/100)
  pm_finish finalPrice : Rat where finalPrice=afterUp-discount using 96

/- 第 138A 关 · 加价再打折的基数 · 参考解 -/
example (x r : Rat) :
      x-(x*(1+r)*(1-r))=x*r^2 := by
  have scale : (1+r)*(1-r)=1-r^2 := by grind
  rw [Rat.mul_assoc, scale]; grind

/- 第 139 关 · 对任意长的线段合并三份 · 参考解 -/
example (X : Type) (join : X → X → X) (one two three : X) (pair : join one one=two) (next : join two one=three) :
      join (join one one) one=three := by
  rw [pair]
  exact next

/- 第 139A 关 · 量不准也能做代数运算 · 参考解 -/
example :
      ∃ count : Nat, (count=2*3) ∧
      ∃ approx : Rat, approx=count*1.4 := by
  pm_step count : Nat where count=2*3 using 6
  pm_finish approx : Rat where approx=count*1.4 using 8.4

/- 第 140 关 · 为什么三条对角线加两条就是五条 · 参考解 -/
example (X : Type) (join : X → X → X) (copies : Nat → X) (merge : ∀ a b, join (copies a) (copies b)=copies (a+b)) :
      join (copies 3) (copies 2)=copies 5 := by
  exact merge 3 2

/- 第 140A 关 · 替换等长的未知量 · 参考解 -/
example (X : Type) (join : X → X → X) (a b c : X) (same : a=b) :
      join a c=join b c ∧ join c a=join c b := by
  constructor
  exact congrArg (fun z => join z c) same
  exact congrArg (join c) same

/- 第 141 关 · 红蓝同时放大 · 参考解 -/
example :
      ∃ scale : Nat, (2*scale=8) ∧
      ∃ blue : Nat, blue=3*scale ∧ 2*blue=8*3 := by
  pm_step scale : Nat where 2*scale=8 using 4
  pm_finish blue : Nat where blue=3*scale ∧ 2*blue=8*3 using 3*scale

/- 第 141A 关 · 从配方找不变量 · 参考解 -/
example :
      ∃ part : Nat, (part*(3+5)=24) ∧
      ∃ juice : Nat, juice=3*part := by
  pm_step part : Nat where part*(3+5)=24 using 3
  pm_finish juice : Nat where juice=3*part using 9

/- 第 142 关 · 先求一小时的路程 · 参考解 -/
example :
      ∃ speed : Rat, (3*speed=36) ∧
      ∃ twoHours : Rat, twoHours=2*speed := by
  pm_step speed : Rat where 3*speed=36 using 12
  pm_finish twoHours : Rat where twoHours=2*speed using 24

/- 第 142A 关 · 不同单位的速度能比较吗 · 参考解 -/
example :
      ∃ rate : Nat, (rate=3*60) ∧
      ∃ lead : Nat, 150+lead=rate := by
  pm_step rate : Nat where rate=3*60 using 180
  pm_finish lead : Nat where 150+lead=rate using 30

/- 第 143 关 · 合作时相加的是什么 · 参考解 -/
example :
      ∃ a : Rat, (6*a=1) ∧
      ∃ b : Rat, (3*b=1) ∧
      ∃ rate : Rat, rate=a+b := by
  pm_step a : Rat where 6*a=1 using 1/6
  pm_step b : Rat where 3*b=1 using 1/3
  pm_finish rate : Rat where rate=a+b using a+b

/- 第 143A 关 · 一人中途加入 · 参考解 -/
example :
      ∃ left : Rat, (left+1/4=1) ∧
      ∃ time : Rat, time*(1/4+1/6)=left := by
  pm_step left : Rat where left+1/4=1 using 3/4
  pm_finish time : Rat where time*(1/4+1/6)=left using 9/5

/- 第 144 关 · 固定运费不会翻倍 · 参考解 -/
example :
      ∃ books : Nat, (books=4*4) ∧
      ∃ bill : Nat, bill=books+3 ∧ bill≠2*11 := by
  pm_step books : Nat where books=4*4 using 16
  pm_finish bill : Nat where bill=books+3 ∧ bill≠2*11 using 19

/- 第 144A 关 · 合作的进度随时间相加 · 参考解 -/
example (a b t : Rat) :
      a*t+b*t=(a+b)*t := by
  rw [Rat.add_mul]

/- 第 145 关 · 固定速度才有固定比例 · 参考解 -/
example (v s t : Nat) :
      v*s+v*t=v*(s+t) := by
  exact (Nat.mul_add v s t).symm

/- 第 146 关 · 往返速度怎样平均 · 参考解 -/
example :
      ∃ outTime : Rat, (4*outTime=12) ∧
      ∃ backTime : Rat, (6*backTime=12) ∧
      ∃ avg : Rat, avg*(outTime+backTime)=24 := by
  pm_step outTime : Rat where 4*outTime=12 using 3
  pm_step backTime : Rat where 6*backTime=12 using 2
  pm_finish avg : Rat where avg*(outTime+backTime)=24 using 24/(outTime+backTime)

/- 第 146A 关 · 何时可以直接平均速度 · 参考解 -/
example :
      ∃ dist : Nat, (dist=2*3+2*9) ∧
      ∃ avg : Rat, avg*4=dist ∧ avg=(3+9)/2 := by
  pm_step dist : Nat where dist=2*3+2*9 using 24
  pm_finish avg : Rat where avg*4=dist ∧ avg=(3+9)/2 using 6

/- 第 146B 关 · 一只盒子用哪个字母表示 · 参考解 -/
example :
      ∃ form : Nat × Nat, (form.2=2 ∧ form.1+form.2=1+1+1+2) ∧
      ∃ pens : Nat, form.1*pens+form.2=17 ∧ pens+pens+pens+2=17 := by
  pm_step form : Nat × Nat where form.2=2 ∧ form.1+form.2=1+1+1+2 using (3,2)
  pm_finish pens : Nat where form.1*pens+form.2=17 ∧ pens+pens+pens+2=17 using 5

/- 第 146C 关 · 先平分，再打开每份 · 参考解 -/
example :
      ∃ bundle : Nat, (2*bundle=18) ∧
      ∃ book : Nat, book+3=bundle ∧ 2*(book+3)=18 := by
  pm_step bundle : Nat where 2*bundle=18 using 9
  pm_finish book : Nat where book+3=bundle ∧ 2*(book+3)=18 using 6

/- 第 146D 关 · 天平两边都有盒子 · 参考解 -/
example (x : Nat) :
      3*x+2=x+12 ↔ x=5 := by
  constructor
  intro balance
  have fewer : 2*x+2=12 := by omega
  have two : 2*x=10 := by omega
  omega
  rintro rfl; decide

/- 第 146E 关 · 一次方程里的“一次” · 参考解 -/
example :
      ∃ a : Nat, (2^2+a=3^2) ∧
      ∃ b : Nat, (3^2+b=4^2 ∧ b≠a) ∧
      ∀ x : Nat, 3*(x+1)+2=(3*x+2)+3 := by
  pm_step a : Nat where 2^2+a=3^2 using 5
  pm_step b : Nat where 3^2+b=4^2 ∧ b≠a using 7
  intro x
  rw [Nat.mul_add, Nat.mul_one]

/- 第 147 关 · 建立全鸡的起点 · 参考解 -/
example :
      ∃ heads : Nat, (heads=8+0) ∧
      ∃ legs : Nat, legs=2*heads := by
  pm_step heads : Nat where heads=8+0 using 8
  pm_finish legs : Nat where legs=2*heads using 16

/- 第 147A 关 · 十二颗糖有几种装法 · 参考解 -/
example :
      ∃ first : Nat × Nat, (2*first.1+3*first.2=12) ∧
      ∃ other : Nat × Nat, 2*other.1+3*other.2=12 ∧ other≠first := by
  pm_step first : Nat × Nat where 2*first.1+3*first.2=12 using (6,0)
  pm_finish other : Nat × Nat where 2*other.1+3*other.2=12 ∧ other≠first using (3,2)

/- 第 147A 关 · 十二颗糖有几种装法 · 备选解 -/
example :
      ∃ first : Nat × Nat, (2*first.1+3*first.2=12) ∧
      ∃ other : Nat × Nat, 2*other.1+3*other.2=12 ∧ other≠first := by
  pm_step first : Nat × Nat where 2*first.1+3*first.2=12 using (0,4)
  pm_finish other : Nat × Nat where 2*other.1+3*other.2=12 ∧ other≠first using (6,0)

/- 第 147B 关 · 保持糖数不变的换袋法 · 参考解 -/
example (s b : Nat) :
      2*(s+3)+3*b=2*s+3*(b+2) := by
  rw [Nat.mul_add 2 s 3]
  rw [Nat.mul_add 3 b 2]
  omega

/- 第 147C 关 · 怎样知道十二颗糖的装法找全了 · 参考解 -/
example (s b : Nat) :
      2*s+3*b=12 ↔ ((s=6 ∧ b=0) ∨ (s=3 ∧ b=2) ∨ (s=0 ∧ b=4)) := by
  constructor
  intro packed
  have bound : b≤4 := by omega
  have even : b%2=0 := by omega
  have rows : b=0 ∨ b=2 ∨ b=4 := by omega
  rcases rows with h | h | h <;> omega
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

namespace PracticeEnv2

theorem PMath.twelveBagWays (s b : Nat) :
      2*s+3*b=12 ↔ ((s=6 ∧ b=0) ∨ (s=3 ∧ b=2) ∨ (s=0 ∧ b=4)) := by
  constructor
  intro packed
  have bound : b≤4 := by omega
  have even : b%2=0 := by omega
  have rows : b=0 ∨ b=2 ∨ b=4 := by omega
  rcases rows with h | h | h <;> omega
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

/- 第 147D 关 · 每种袋子至少用一只 · 参考解 -/
example (s b : Nat) (packed : 2*s+3*b=12) (smallUsed : 0<s) (bigUsed : 0<b) :
      s=3 ∧ b=2 := by
  have rows := (PMath.twelveBagWays s b).mp packed
  rcases rows with first | middle | last
  omega
  exact middle
  omega

end PracticeEnv2

/- 第 148 关 · 换一只兔改变什么 · 参考解 -/
example :
      ∃ newHeads : Nat, (newHeads=7+1 ∧ newHeads=8) ∧
      ∃ extra : Nat, 2*8+extra=2*7+4*1 := by
  pm_step newHeads : Nat where newHeads=7+1 ∧ newHeads=8 using 8
  pm_finish extra : Nat where 2*8+extra=2*7+4*1 using 2

/- 第 148A 关 · 头数和腿数只核一项够吗 · 参考解 -/
example :
      ∃ legs : Nat, (legs=6*2+2*4) ∧
      ∃ rabbits : Nat, rabbits≤8 ∧ 2*(8-rabbits)+4*rabbits=22 := by
  pm_step legs : Nat where legs=6*2+2*4 using 20
  pm_finish rabbits : Nat where rabbits≤8 ∧ 2*(8-rabbits)+4*rabbits=22 using 3

/- 第 148B 关 · 同时知道颗数和袋数 · 参考解 -/
example :
      ∃ base : Nat, (base=7*2) ∧
      ∃ big : Nat, (base+big*(3-2)=18) ∧
      ∃ small : Nat, small+big=7 ∧ 2*small+3*big=18 := by
  pm_step base : Nat where base=7*2 using 14
  pm_step big : Nat where base+big*(3-2)=18 using 4
  pm_finish small : Nat where small+big=7 ∧ 2*small+3*big=18 using 3

/- 第 148C 关 · 头数和腿数怎样写在同一组里 · 参考解 -/
example :
      ∃ head : Nat × Nat, (head.1=1 ∧ head.2=1) ∧
      ∃ leg : Nat × Nat, (leg.1=2 ∧ leg.2=4) ∧
      ∃ pair : Nat × Nat, head.1*pair.1+head.2*pair.2=12 ∧ leg.1*pair.1+leg.2*pair.2=34 := by
  pm_step head : Nat × Nat where head.1=1 ∧ head.2=1 using (1,1)
  pm_step leg : Nat × Nat where leg.1=2 ∧ leg.2=4 using (2,4)
  pm_finish pair : Nat × Nat where head.1*pair.1+head.2*pair.2=12 ∧ leg.1*pair.1+leg.2*pair.2=34 using (7,5)

/- 第 149 关 · 从额外的腿数反求兔 · 参考解 -/
example :
      ∃ extra : Nat, (2*8+extra=22) ∧
      ∃ rabbits : Nat, (2*rabbits=extra) ∧
      ∃ chickens : Nat, chickens+rabbits=8 ∧ 2*chickens+4*rabbits=22 := by
  pm_step extra : Nat where 2*8+extra=22 using 6
  pm_step rabbits : Nat where 2*rabbits=extra using extra/2
  pm_finish chickens : Nat where chickens+rabbits=8 ∧ 2*chickens+4*rabbits=22 using 5

/- 第 149A 关 · 鸡兔同笼，同一题三种走法 · 全当鸡 -/
example (c r : Nat) (heads : c+r=12) (legs : 2*c+4*r=34) :
      c=7 ∧ r=5 := by
  have base : 2*c+2*r=24 := by omega
  have extra : 2*r=10 := by omega
  have rabbits : r=5 := by omega
  exact ⟨by omega,rabbits⟩

/- 第 149A 关 · 鸡兔同笼，同一题三种走法 · 全当兔 -/
example (c r : Nat) (heads : c+r=12) (legs : 2*c+4*r=34) :
      c=7 ∧ r=5 := by
  have allRabbit : 4*c+4*r=48 := by omega
  have fewer : 2*c=14 := by omega
  have chicken : c=7 := by omega
  exact ⟨chicken,by omega⟩

/- 第 149A 关 · 鸡兔同笼，同一题三种走法 · 代入 -/
example (c r : Nat) (heads : c+r=12) (legs : 2*c+4*r=34) :
      c=7 ∧ r=5 := by
  have replace : c=12-r := by omega
  have single := legs; rw [replace] at single
  have bounded : r≤12 := by omega
  have rabbit : r=5 := by clear heads legs replace; omega
  exact ⟨by rw [replace,rabbit],rabbit⟩

/- 第 150 关 · 判断哪些腿数不可能 · 参考解 -/
example :
      ∃ bad : Nat, ((bad=21 ∨ bad=24) ∧ bad%2=1) ∧
      ∃ remaining : Nat, 2*8+remaining=bad ∧ remaining%2≠0 ∧
        ∀ rabbits : Fin 9, 2*(8-rabbits.val)+4*rabbits.val≠bad := by
  pm_step bad : Nat where (bad=21 ∨ bad=24) ∧ bad%2=1 using 21
  pm_finish remaining : Nat where 2*8+remaining=bad ∧ remaining%2≠0 ∧ ∀ rabbits : Fin 9, 2*(8-rabbits.val)+4*rabbits.val≠bad using 5

/- 第 150A 关 · 腿数的上界与下界 · 参考解 -/
example :
      ∃ low : Nat, (low=5*2) ∧
      ∃ high : Nat, high=5*4 ∧ high<22 := by
  pm_step low : Nat where low=5*2 using 10
  pm_finish high : Nat where high=5*4 ∧ high<22 using 20

/- 第 150B 关 · 为什么换多少次也凑不出十五 · 参考解 -/
example :
      ¬∃ x y : Nat, 4*x+6*y=15 := by
  rintro ⟨x,y,made⟩
  have pairs : 2*(2*x+3*y)=15 := by omega
  omega

/- 第 151 关 · 找到桌子题中不变的量 · 参考解 -/
example :
      ∃ start : Nat, (start=7*4) ∧
      ∃ six : Nat, (start+(6-4)*six=36 ∧ six≤7) ∧
      ∃ four : Nat, four+six=7 ∧ 4*four+6*six=36 := by
  pm_step start : Nat where start=7*4 using 28
  pm_step six : Nat where start+(6-4)*six=36 ∧ six≤7 using (36-start)/(6-4)
  pm_finish four : Nat where four+six=7 ∧ 4*four+6*six=36 using 3

/- 第 151A 关 · 任意头数下的额外两条腿 · 参考解 -/
example (c r : Nat) :
      2*c+4*r=2*(c+r)+2*r := by
  rw [Nat.mul_add]
  omega

/- 第 151B 关 · 两张购物小票也能消元 · 倍乘消元 -/
example (x y : Nat) (first : 2*x+y=13) (second : x+2*y=14) :
      x=4 ∧ y=5 := by
  have doubled : 2*x+4*y=28 := by omega
  have blueTotal : 3*y=15 := by omega
  have blue : y=5 := by omega
  exact ⟨by omega,blue⟩

/- 第 151B 关 · 两张购物小票也能消元 · 比较价差 -/
example (x y : Nat) (first : 2*x+y=13) (second : x+2*y=14) :
      x=4 ∧ y=5 := by
  have gap : y=x+1 := by omega
  have oneKind := first; rw [gap] at oneKind
  have red : x=4 := by omega
  exact ⟨red,by rw [gap,red]⟩

/- 第 152 关 · 速度增加时用时怎样变 · 参考解 -/
example :
      ∃ speed : Rat, (speed=1+1/3) ∧
      ∃ time : Rat, speed*time=1 := by
  pm_step speed : Rat where speed=1+1/3 using 4/3
  pm_finish time : Rat where speed*time=1 using 1/speed

/- 第 152A 关 · 单价差替代腿数差 · 参考解 -/
example :
      ∃ baseline : Nat, (baseline=9*5) ∧
      ∃ costly : Nat, costly≤9 ∧ baseline+3*costly=60 := by
  pm_step baseline : Nat where baseline=9*5 using 45
  pm_finish costly : Nat where costly≤9 ∧ baseline+3*costly=60 using 5

/- 第 152B 关 · 用和与差找两个人的年龄 · 参考解 -/
example :
      ∃ twice : Nat, (twice+4=18) ∧
      ∃ younger : Nat, (2*younger=twice) ∧
      ∃ older : Nat, older=younger+4 ∧ older+younger=18 := by
  pm_step twice : Nat where twice+4=18 using 14
  pm_step younger : Nat where 2*younger=twice using 7
  pm_finish older : Nat where older=younger+4 ∧ older+younger=18 using 11

/- 第 152C 关 · 第二行带来了新消息吗 · 参考解 -/
example :
      ∃ pickA : Nat × Nat, (pickA.1+pickA.2=6 ∧ 2*pickA.1+2*pickA.2=12) ∧
      ∃ pickB : Nat × Nat, (pickB≠pickA ∧ pickB.1+pickB.2=6 ∧ 2*pickB.1+2*pickB.2=12) ∧
      ¬∃ x y : Nat, x+y=6 ∧ 2*x+2*y=13 := by
  pm_step pickA : Nat × Nat where pickA.1+pickA.2=6 ∧ 2*pickA.1+2*pickA.2=12 using (1,5)
  pm_step pickB : Nat × Nat where pickB≠pickA ∧ pickB.1+pickB.2=6 ∧ 2*pickB.1+2*pickB.2=12 using (2,4)
  rintro ⟨x,y,total,other⟩
  have twice : 2*x+2*y=12 := by omega
  omega

/- 第 153 关 · 晒水果时谁没有减少 · 参考解 -/
example :
      ∃ dry : Rat, (dry=100*(1-90/100)) ∧
      ∃ mass : Rat, mass*(1-80/100)=dry := by
  pm_step dry : Rat where dry=100*(1-90/100) using 10
  pm_finish mass : Rat where mass*(1-80/100)=dry using dry/(1-80/100)

/- 第 154 关 · 搅匀的一勺是什么成分 · 参考解 -/
example :
      ∃ returned : Rat, (11*returned=1) ∧
      ∃ stillThere : Rat, stillThere+returned=1 := by
  pm_step returned : Rat where 11*returned=1 using 1/11
  pm_finish stillThere : Rat where stillThere+returned=1 using 10/11

/- 第 155 关 · 从全兔的另一端开算 · 参考解 -/
example :
      ∃ excess : Nat, (22+excess=4*8) ∧
      ∃ swaps : Nat, swaps*(4-2)=excess ∧ 2*swaps+4*(8-swaps)=22 := by
  pm_step excess : Nat where 22+excess=4*8 using 10
  pm_finish swaps : Nat where swaps*(4-2)=excess ∧ 2*swaps+4*(8-swaps)=22 using 5

/- 第 156 关 · 为什么兔数是唯一的 · 分别求兔数 -/
example (c r d s : Nat) (h : c+r=8) (p : 2*c+4*r=22) (k : d+s=8) (q : 2*d+4*s=22) :
      r=s := by
  have hr : 2*r=6 := by omega
  have hs : 2*s=6 := by omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (hr.trans hs.symm)

/- 第 156 关 · 为什么兔数是唯一的 · 只比较两种安排 -/
example (c r d s : Nat) (h : c+r=8) (p : 2*c+4*r=22) (k : d+s=8) (q : 2*d+4*s=22) :
      r=s := by
  have equalHeads := h.trans k.symm
  have equalLegs := p.trans q.symm
  apply Classical.byContradiction; intro different
  have mustChange : 2*c+4*r≠2*d+4*s := by clear h p k q equalLegs; omega
  exact mustChange equalLegs

/- 第 156A 关 · 给定头数腿数，怎样判断可解 · 参考解 -/
example (h l : Nat) :
      (∃ c r : Nat, c+r=h ∧ 2*c+4*r=l) ↔ (2*h≤l ∧ l≤4*h ∧ l%2=0) := by
  constructor
  rintro ⟨c,r,heads,legs⟩
  omega
  rintro ⟨lower,upper,even⟩
  refine ⟨h-(l-2*h)/2,(l-2*h)/2,?_,?_⟩
  omega
  omega

/- 第 157 关 · 什么条件才可以叫作一半 · 参考解 -/
example (a b : Nat) :
      (2*a=a+b ∧ 2*b=a+b) ↔ a=b := by
  constructor
  intro halves
  omega
  intro equal
  subst b; omega

/- 第 157A 关 · 判断哪幅图能说明同一整体 · 参考解 -/
example :
      ∃ a : Nat, (2*a=8) ∧
      ∃ b : Nat, 2*b=12 ∧ a≠b := by
  pm_step a : Nat where 2*a=8 using 4
  pm_finish b : Nat where 2*b=12 ∧ a≠b using 6

/- 第 158 关 · 帮同伴找出错误单位 · 参考解 -/
example :
      ∃ a : Nat, (a*2=6) ∧
      ∃ b : Nat, (b*3=6) ∧
      ∃ shaded : Nat, shaded=a+b ∧ (shaded:Rat)/6≠2/5 := by
  pm_step a : Nat where a*2=6 using 3
  pm_step b : Nat where b*3=6 using 2
  pm_finish shaded : Nat where shaded=a+b ∧ (shaded:Rat)/6≠2/5 using 5

/- 第 158A 关 · 用一个等式找出错误教法 · 参考解 -/
example :
      ¬∀ a b c d : Rat, b≠0 → d≠0 → a/b+c/d=(a+c)/(b+d) := by
  intro rule
  have test := rule 1 2 1 2 (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬((1/2+1/2:Rat)=(1+1)/(2+2))) test

/- 第 159 关 · 走到零的左边 · 参考解 -/
example :
      ∃ distance : Nat, (distance=3) ∧
      ∃ point : Int, point+(distance:Int)=0 := by
  pm_step distance : Nat where distance=3 using 3
  pm_finish point : Int where point+(distance:Int)=0 using -3

/- 第 159A 关 · 把温度和温差分开 · 参考解 -/
example :
      ∃ rise : Int, (-4+rise=3) ∧
      ∃ back : Int, back=3-rise := by
  pm_step rise : Int where -4+rise=3 using 7
  pm_finish back : Int where back=3-rise using -4

/- 第 160 关 · 折到零的另一边 · 参考解 -/
example :
      ∃ opposite : Rat, (3/4+opposite=0) ∧
      ∃ length : Rat, (length=0-opposite ∧ length=3/4) ∧
      (∀ a : Rat, -(-a)=a) := by
  pm_step opposite : Rat where 3/4+opposite=0 using -3/4
  pm_step length : Rat where length=0-opposite ∧ length=3/4 using 3/4
  intro a
  exact Rat.neg_neg a

/- 第 160A 关 · 相反数与倒数 · 参考解 -/
example :
      ∃ opposite : Rat, ((-2/3)+opposite=0) ∧
      ∃ inverse : Rat, (-2/3)*inverse=1 := by
  pm_step opposite : Rat where (-2/3)+opposite=0 using 2/3
  pm_finish inverse : Rat where (-2/3)*inverse=1 using -3/2

/- 第 160B 关 · 有理数的证据是分数 · 参考解 -/
example :
      ∃ num : Int, ((num:Rat)/1000= -0.125) ∧
      ∃ den : Nat, den>0 ∧ (-1:Rat)/den=(num:Rat)/1000 := by
  pm_step num : Int where (num:Rat)/1000= -0.125 using -125
  pm_finish den : Nat where den>0 ∧ (-1:Rat)/den=(num:Rat)/1000 using 8

/- 第 160C 关 · 相反数的唯一性 · 参考解 -/
example (a b c : Rat) (hb : a+b=0) (hc : a+c=0) :
      b=c := by
  have same := hb.trans hc.symm
  exact Rat.add_left_cancel a same

/- 第 161 关 · 缺少的因数可以是分数 · 参考解 -/
example :
      ∃ perUnit : Rat, (4*perUnit=1) ∧
      ∃ factor : Rat, factor=3*perUnit ∧ 4*factor=3 := by
  pm_step perUnit : Rat where 4*perUnit=1 using 1/4
  pm_finish factor : Rat where factor=3*perUnit ∧ 4*factor=3 using 3*perUnit

/- 第 161A 关 · 一架天平的未知砝码 · 参考解 -/
example :
      ∃ mass : Rat, (3*mass=2) ∧
      ∃ difference : Rat, difference=mass-1 := by
  pm_step mass : Rat where 3*mass=2 using 2/3
  pm_finish difference : Rat where difference=mass-1 using -1/3

/- 第 161B 关 · 半米可以剪，半支笔能算一支吗 · 参考解 -/
example :
      ∃ len : Rat, (2*len=7) ∧
      ¬∃ pens : Int, 2*pens=7 := by
  pm_step len : Rat where 2*len=7 using 7/2
  rintro ⟨pens,same⟩
  omega

/- 第 162 关 · 缺少的加数在零左边 · 参考解 -/
example :
      ∃ back : Nat, (2+back=7) ∧
      ∃ missing : Int, missing= -(back:Int) ∧ missing+7=2 := by
  pm_step back : Nat where 2+back=7 using 5
  pm_finish missing : Int where missing= -(back:Int) ∧ missing+7=2 using -5

/- 第 162A 关 · 自然数减法能覆盖所有缺项吗 · 参考解 -/
example :
      ∃ left : Int, (left+9=3) ∧
      ∃ right : Nat, right+3=9 ∧ (right:Int)= -left := by
  pm_step left : Int where left+9=3 using -6
  pm_finish right : Nat where right+3=9 ∧ (right:Int)= -left using 6

/- 第 162B 关 · 加上固定整数的机器可以倒放 · 参考解 -/
example (x y k : Int) (same : x+k=y+k) :
      x=y ∧ x+k-k=x := by
  constructor
  omega
  omega

/- 第 162C 关 · 一张可以一直延长的和数表 · 参考解 -/
example :
      ∃ first : Int, (first>5) ∧
      ∃ other : Int, (first+other=5 ∧ other<0) ∧
      ∀ a : Int, a+(5-a)=5 ∧ ∀ b : Int, a+b=5 → b=5-a := by
  pm_step first : Int where first>5 using 7
  pm_step other : Int where first+other=5 ∧ other<0 using 5-first
  intro a
  constructor
  omega
  intro b together; omega

/- 第 162C 关 · 一张可以一直延长的和数表 · 备选解 -/
example :
      ∃ first : Int, (first>5) ∧
      ∃ other : Int, (first+other=5 ∧ other<0) ∧
      ∀ a : Int, a+(5-a)=5 ∧ ∀ b : Int, a+b=5 → b=5-a := by
  pm_step first : Int where first>5 using 8
  pm_step other : Int where first+other=5 ∧ other<0 using 5-first
  intro a
  constructor
  omega
  intro b together; omega

/- 第 162D 关 · 借还账本与实际盒数 · 参考解 -/
example :
      ∃ small : Int, (4*small+6*1=2) ∧
      ¬∃ x y : Nat, 4*x+6*y=2 := by
  pm_step small : Int where 4*small+6*1=2 using -1
  rintro ⟨x,y,total⟩
  have noBig : y=0 := by omega
  omega

/- 第 163 关 · 平移箭头后方向不变 · 参考解 -/
example :
      ∃ size : Nat, (1+size=4) ∧
      ∃ step : Int, 4+step=1 ∧ step= -(size:Int) := by
  pm_step size : Nat where 1+size=4 using 3
  pm_finish step : Int where 4+step=1 ∧ step= -(size:Int) using -3

/- 第 163A 关 · 把箭头的起点换房间 · 参考解 -/
example :
      ∃ step : Int, (-3+step=2) ∧
      ∃ target : Int, 7+step=target := by
  pm_step step : Int where -3+step=2 using 5
  pm_finish target : Int where 7+step=target using 12

/- 第 164 关 · 首尾相接的两支箭 · 参考解 -/
example :
      ∃ middle : Int, (middle= -4+6) ∧
      ∃ last : Int, last=middle-3 := by
  pm_step middle : Int where middle= -4+6 using 2
  pm_finish last : Int where last=middle-3 using -1

/- 第 164A 关 · 箭头首尾相接只看两端 · 参考解 -/
example (a b c : Int) :
      (b-a)+(c-b)=c-a := by
  simp only [Int.sub_eq_add_neg]
  omega

/- 第 165 关 · 减去一个向左的位移 · 参考解 -/
example :
      ∃ undo : Int, ((-5)+undo=0) ∧
      ∃ point : Int, (point= -2+undo ∧ point= -2-(-5)) ∧
      (∀ a b : Int, a-(-b)=a+b) := by
  pm_step undo : Int where (-5)+undo=0 using 5
  pm_step point : Int where point= -2+undo ∧ point= -2-(-5) using -2+undo
  intro a b
  rw [Int.sub_eq_add_neg]
  rw [Int.neg_neg]

/- 第 165A 关 · 负的分数位移 · 参考解 -/
example :
      ∃ deep : Rat, (deep= -1/2-3/4) ∧
      ∃ last : Rat, last=deep+1/4 := by
  pm_step deep : Rat where deep= -1/2-3/4 using -5/4
  pm_finish last : Rat where last=deep+1/4 using -1

/- 第 166 关 · 怎样抵消向左七步 · 参考解 -/
example :
      ∃ opposite : Int, ((-7)+opposite=0) ∧
      ∃ origin : Int, origin=(4-7)+opposite ∧ origin=4 := by
  pm_step opposite : Int where (-7)+opposite=0 using 7
  pm_finish origin : Int where origin=(4-7)+opposite ∧ origin=4 using 4

/- 第 166A 关 · 从一串位移里配对 · 参考解 -/
example :
      ∃ mate : Rat, ((-2.5)+mate=0) ∧
      ∃ net : Rat, net= -2.5+1.25+mate-0.25 := by
  pm_step mate : Rat where (-2.5)+mate=0 using 2.5
  pm_finish net : Rat where net= -2.5+1.25+mate-0.25 using 1

/- 第 167 关 · 挑出可以先消掉的一对 · 参考解 -/
example :
      ∃ pair : Int, ((pair=8 ∨ pair=13 ∨ pair= -5) ∧ -13+pair=0) ∧
      ∃ total : Int, total=(-13+pair)+(8-5) ∧ total= -13+8+13-5 := by
  pm_step pair : Int where (pair=8 ∨ pair=13 ∨ pair= -5) ∧ -13+pair=0 using 13
  pm_finish total : Int where total=(-13+pair)+(8-5) ∧ total= -13+8+13-5 using 3

/- 第 168 关 · 在等式两边同时消掉九 · 参考解 -/
example (x : Int) (h : x+9=4) :
      x= -5 := by
  have shifted := congrArg (fun n : Int => n+(-9)) h
  rw [Int.add_assoc] at shifted
  simpa using shifted

/- 第 168A 关 · 等式能减，两边次序也要保留 · 参考解 -/
example (t x y : Int) :
      t-x=t-y ↔ x=y := by
  constructor
  intro h; omega
  intro h; rw [h]

/- 第 169 关 · 用同一把尺移走同一段 · 参考解 -/
example (a b k : Int) (h : a=b) :
      a+k=b+k := by
  rw [h]

/- 第 170 关 · 分配律遇到相反数 · 参考解 -/
example :
      ∃ sum : Int, (sum=2+(-2)) ∧
      ∃ opposite : Int, 3*2+opposite=3*sum := by
  pm_step sum : Int where sum=2+(-2) using 0
  pm_finish opposite : Int where 3*2+opposite=3*sum using -6

/- 第 170A 关 · 向负方向复制三次 · 参考解 -/
example :
      ∃ retreat : Int, (retreat=3*(-5)) ∧
      ∃ undo : Int, retreat+undo=0 := by
  pm_step retreat : Int where retreat=3*(-5) using -15
  pm_finish undo : Int where retreat+undo=0 using 15

/- 第 171 关 · 负负为什么得正 · 参考解 -/
example (a b : Int) :
      (-a)*(-b)=a*b := by
  have zero : (-a)*b+(-a)*(-b)=0 := by rw [← Int.mul_add, Int.add_right_neg, Int.mul_zero]
  rw [Int.neg_mul a b] at zero
  omega

/- 第 172 关 · 负分数相乘先判方向 · 参考解 -/
example :
      ∃ magnitude : Rat, (magnitude=(2/3)*(9/4)) ∧
      ∃ product : Rat, product=(-2/3)*(-9/4) ∧ product=magnitude := by
  pm_step magnitude : Rat where magnitude=(2/3)*(9/4) using 3/2
  pm_finish product : Rat where product=(-2/3)*(-9/4) ∧ product=magnitude using magnitude

/- 第 172A 关 · 有几个负号才决定符号 · 参考解 -/
example :
      ∃ even : Int, (even=(-1)*(-2)*3) ∧
      ∃ odd : Int, odd=(-1)*(-2)*(-3) ∧ odd= -even := by
  pm_step even : Int where even=(-1)*(-2)*3 using 6
  pm_finish odd : Int where odd=(-1)*(-2)*(-3) ∧ odd= -even using -6

/- 第 173 关 · 让乘法表多长一行 · 参考解 -/
example :
      ∃ atZero : Int, (atZero=0*(-3)) ∧
      ∃ gain : Int, atZero+gain=(-1)*(-3) ∧ gain=0-(-3) := by
  pm_step atZero : Int where atZero=0*(-3) using 0
  pm_finish gain : Int where atZero+gain=(-1)*(-3) ∧ gain=0-(-3) using 3

/- 第 173A 关 · 两个负号怎样在乘法中抵消 · 参考解 -/
example (a b : Rat) :
      (-a)*(-b)=a*b := by
  rw [Rat.neg_mul]
  rw [Rat.mul_neg,Rat.neg_neg]

/- 第 174 关 · 用乘法反查负数的商 · 参考解 -/
example :
      ∃ size : Nat, (6*size=24) ∧
      ∃ quot : Int, 6*quot= -24 ∧ quot= -(size:Int) := by
  pm_step size : Nat where 6*size=24 using 4
  pm_finish quot : Int where 6*quot= -24 ∧ quot= -(size:Int) using -4

/- 第 174A 关 · 零能放在哪一侧 · 参考解 -/
example :
      ∃ q : Int, (q*(-4)=0) ∧
      ∃ other : Int, other≠q ∧ other*0=q*0 := by
  pm_step q : Int where q*(-4)=0 using 0
  pm_finish other : Int where other≠q ∧ other*0=q*0 using 1

/- 第 175 关 · 带符号的倒数 · 参考解 -/
example :
      ∃ undo : Rat, ((-9/10)*undo=1) ∧
      ∃ quot : Rat, quot=(-3/5)*undo ∧ (-9/10)*quot= -3/5 := by
  pm_step undo : Rat where (-9/10)*undo=1 using -10/9
  pm_finish quot : Rat where quot=(-3/5)*undo ∧ (-9/10)*quot= -3/5 using 2/3

/- 第 175A 关 · 有向单价的等式 · 参考解 -/
example :
      ∃ each : Rat, (4*each= -6) ∧
      ∃ restore : Rat, restore+2*each=0 := by
  pm_step each : Rat where 4*each= -6 using -3/2
  pm_finish restore : Rat where restore+2*each=0 using 3

/- 第 176 关 · 把负号移出分数线 · 参考解 -/
example :
      ∃ top : Int, ((top:Rat)/2=5/(-2)) ∧
      ∃ newTop : Int, (newTop=top+1) ∧
      ∃ value : Rat, value=(newTop:Rat)/2 := by
  pm_step top : Int where (top:Rat)/2=5/(-2) using -5
  pm_step newTop : Int where newTop=top+1 using -4
  pm_finish value : Rat where value=(newTop:Rat)/2 using -2

/- 第 176A 关 · 相同非零因数的商只能有一个 · 参考解 -/
example (a b d : Rat) (nz : d≠0) (eq : a*d=b*d) :
      a=b := by
  have unscaled := congrArg (fun z : Rat => z/d) eq
  simpa only [Rat.mul_div_cancel nz] using unscaled

/- 第 177 关 · 在负半轴上比较 · 参考解 -/
example :
      ∃ distance : Int, ((-7)+distance= -2 ∧ distance>0) ∧
      ∃ larger : Int, larger=max (-7) (-2) ∧ larger= -7+distance := by
  pm_step distance : Int where (-7)+distance= -2 ∧ distance>0 using 5
  pm_finish larger : Int where larger=max (-7) (-2) ∧ larger= -7+distance using -2

/- 第 177A 关 · 绝对值相等的位置 · 参考解 -/
example :
      ∃ a : Int, (a<0 ∧ a.natAbs=6) ∧
      ∃ b : Int, a<b ∧ b.natAbs=6 ∧ b≠a := by
  pm_step a : Int where a<0 ∧ a.natAbs=6 using -6
  pm_finish b : Int where a<b ∧ b.natAbs=6 ∧ b≠a using 6

/- 第 178 关 · 乘负数时谁到右边 · 参考解 -/
example :
      ∃ a : Int, (a=2*(-3)) ∧
      ∃ b : Int, (b=5*(-3)) ∧
      ∃ larger : Int, (larger=max a b) ∧
      (∀ a b k : Int, a<b → k<0 → b*k<a*k) := by
  pm_step a : Int where a=2*(-3) using -6
  pm_step b : Int where b=5*(-3) using -15
  pm_step larger : Int where larger=max a b using -6
  intro a b k order negative
  exact Int.mul_lt_mul_of_neg_right order negative

/- 第 178A 关 · 底数、指数与幂值 · 参考解 -/
example :
      ∃ copies : Nat, (copies=[3,3,3,3].length) ∧
      ∃ value : Nat, value=3^copies ∧ value=3*3*3*3 := by
  pm_step copies : Nat where copies=[3,3,3,3].length using 4
  pm_finish value : Nat where value=3^copies ∧ value=3*3*3*3 using 81

/- 第 178B 关 · 平方括号到底圈住谁 · 参考解 -/
example :
      ∃ inside : Int, (inside=(-4)^2) ∧
      ∃ outside : Int, outside= -(4^2) ∧ outside≠inside := by
  pm_step inside : Int where inside=(-4)^2 using 16
  pm_finish outside : Int where outside= -(4^2) ∧ outside≠inside using -16

/- 第 178C 关 · 零轮和一轮的起点 · 参考解 -/
example :
      ∃ first : Nat, (first*5=25) ∧
      ∃ start : Nat, start*5=first ∧ start=5^0 := by
  pm_step first : Nat where first*5=25 using 5
  pm_finish start : Nat where start*5=first ∧ start=5^0 using 1

/- 第 178D 关 · 增长率相同，起点不同 · 参考解 -/
example :
      ∃ a : Nat, (a=2*2^3) ∧
      ∃ b : Nat, b=5*2^3 ∧ b-a=3*2^3 := by
  pm_step a : Nat where a=2*2^3 using 16
  pm_finish b : Nat where b=5*2^3 ∧ b-a=3*2^3 using 40

/- 第 178E 关 · 同一个正底数何时变大 · 参考解 -/
example (b : Rat) (n : Nat) (large : 1<b) :
      b^n<b^(n+1) := by
  have pos : 0<b^n := Rat.pow_pos (by grind)
  have next := Rat.mul_lt_mul_of_pos_left large pos
  simpa only [Rat.mul_one, Rat.pow_succ] using next

/- 第 179 关 · 三个负因数的积 · 参考解 -/
example :
      ∃ pair : Int, (pair=(-2)*(-2)) ∧
      ∃ cube : Int, (cube=pair*(-2) ∧ cube=(-2)^3) ∧
      ∃ joined : Nat, (2^joined = 2^2 * 2^3) ∧
      ∃ repeated : Nat, (2^repeated = (2^2)^3) ∧
      ∀ (b : Rat) (m n : Nat), b^(m+n) = b^m * b^n ∧ b^(m*n) = (b^m)^n := by
  pm_step pair : Int where pair=(-2)*(-2) using 4
  pm_step cube : Int where cube=pair*(-2) ∧ cube=(-2)^3 using -8
  pm_step joined : Nat where 2^joined = 2^2 * 2^3 using 2+3
  pm_step repeated : Nat where 2^repeated = (2^2)^3 using 2*3
  intro b m n
  constructor
  induction n
  simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  rename_i n shorter
  rw [Nat.add_succ, Rat.pow_succ, shorter, Rat.pow_succ b n, Rat.mul_assoc]
  exact PMath.repeatBlock b m n

/- 第 179A 关 · 同底数相除撤销几轮 · 参考解 -/
example :
      ∃ remaining : Nat, (remaining+2=5) ∧
      ∃ groups : Nat, groups=3^remaining ∧ groups*3^2=3^5 := by
  pm_step remaining : Nat where remaining+2=5 using 3
  pm_finish groups : Nat where groups=3^remaining ∧ groups*3^2=3^5 using 27

/- 第 179B 关 · 底数不同可以直接加指数吗 · 参考解 -/
example :
      ∃ value : Nat, (value=2^3*3^2) ∧
      ∃ gap : Nat, value+gap=6^5 := by
  pm_step value : Nat where value=2^3*3^2 using 72
  pm_finish gap : Nat where value+gap=6^5 using 7704

/- 第 179C 关 · 每轮三倍的棋盘 · 参考解 -/
example :
      ∃ rounds : Nat, (1+rounds=6) ∧
      ∃ tokens : Nat, tokens=3^rounds := by
  pm_step rounds : Nat where 1+rounds=6 using 5
  pm_finish tokens : Nat where tokens=3^rounds using 243

/- 第 179D 关 · 指数是一还是底数是一 · 参考解 -/
example :
      ∃ first : Nat, (first=7^1) ∧
      ∃ other : Nat, other=1^7 ∧ other≠first := by
  pm_step first : Nat where first=7^1 using 7
  pm_finish other : Nat where other=1^7 ∧ other≠first using 1

/- 第 179E 关 · 负指数的乘回检验 · 参考解 -/
example (b : Rat) (n : Int) (nz : b≠0) :
      b^n*b^(-n)=1 := by
  rw [← Rat.zpow_add nz]
  simp only [Int.add_right_neg,Rat.zpow_zero]

/- 第 179F 关 · 乘积的每个因数都要乘方 · 参考解 -/
example (a b : Rat) (n : Nat) :
      (a*b)^n=a^n*b^n := by
  induction n
  simp [Rat.pow_zero]
  rename_i k previous
  rw [Rat.pow_succ,previous,Rat.pow_succ a,Rat.pow_succ b]
  grind

/- 第 180 关 · 过零点量距离 · 参考解 -/
example :
      ∃ toZero : Nat, ((-5:Int)+toZero=0) ∧
      ∃ distance : Nat, distance=toZero+2 ∧ distance=Int.natAbs ((2:Int)-(-5)) := by
  pm_step toZero : Nat where (-5:Int)+toZero=0 using 5
  pm_finish distance : Nat where distance=toZero+2 ∧ distance=Int.natAbs ((2:Int)-(-5)) using 7

/- 第 180A 关 · 数轴上的中点 · 参考解 -/
example :
      ∃ length : Int, ((-8)+length=2) ∧
      ∃ middle : Int, 2*(middle+8)=length ∧ middle+8=2-middle := by
  pm_step length : Int where (-8)+length=2 using 10
  pm_finish middle : Int where 2*(middle+8)=length ∧ middle+8=2-middle using -3

/- 第 181 关 · 除去整组只留零头 · 参考解 -/
example :
      ∃ quot : Nat, (6*quot≤47 ∧ 47<6*(quot+1)) ∧
      ∃ rest : Nat, 47=6*quot+rest ∧ rest<6 := by
  pm_step quot : Nat where 6*quot≤47 ∧ 47<6*(quot+1) using 7
  pm_finish rest : Nat where 47=6*quot+rest ∧ rest<6 using 5

/- 第 181A 关 · 用见证说明整除 · 参考解 -/
example :
      ∃ witness : Nat, (7*witness=91) ∧
      ∃ r : Nat, 92=7*witness+r ∧ r<7 := by
  pm_step witness : Nat where 7*witness=91 using 13
  pm_finish r : Nat where 92=7*witness+r ∧ r<7 using 1

/- 第 182 关 · 两堆的公因数 · 参考解 -/
example :
      ∃ a : Nat, (6*a=12) ∧
      ∃ b : Nat, (6*b=18) ∧
      ∃ count : Nat, count=a+b ∧ 6*count=12+18 := by
  pm_step a : Nat where 6*a=12 using 2
  pm_step b : Nat where 6*b=18 using 3
  pm_finish count : Nat where count=a+b ∧ 6*count=12+18 using 5

/- 第 183 关 · 钟面上的完整一圈 · 参考解 -/
example :
      ∃ cycles : Nat, (12*cycles≤10+29 ∧ 10+29<12*(cycles+1)) ∧
      ∃ hour : Nat, 12*cycles+hour=10+29 ∧ hour<12 := by
  pm_step cycles : Nat where 12*cycles≤10+29 ∧ 10+29<12*(cycles+1) using 3
  pm_finish hour : Nat where 12*cycles+hour=10+29 ∧ hour<12 using 3

/- 第 183A 关 · 绕环向左走 · 参考解 -/
example :
      ∃ raw : Int, (raw=1-4) ∧
      ∃ slot : Int, slot=raw%8 ∧ 0≤slot ∧ slot<8 := by
  pm_step raw : Int where raw=1-4 using -3
  pm_finish slot : Int where slot=raw%8 ∧ 0≤slot ∧ slot<8 using 5

/- 第 183B 关 · 加整圈保留余数 · 参考解 -/
example (x k d : Nat) :
      (x+k*d)%d=x%d := by
  rw [Nat.add_comm x]
  exact Nat.mul_add_mod_self_right _ _ _

/- 第 184 关 · 余数也能相加 · 参考解 -/
example :
      ∃ small : Nat, (small=17%5+24%5) ∧
      ∃ rest : Nat, rest=small%5 ∧ rest=(17+24)%5 := by
  pm_step small : Nat where small=17%5+24%5 using 6
  pm_finish rest : Nat where rest=small%5 ∧ rest=(17+24)%5 using small%5

/- 第 185 关 · 余数也能相乘 · 参考解 -/
example :
      ∃ product : Nat, (product=(17%5)*(24%5)) ∧
      ∃ rest : Nat, rest=product%5 ∧ rest=(17*24)%5 := by
  pm_step product : Nat where product=(17%5)*(24%5) using 8
  pm_finish rest : Nat where rest=product%5 ∧ rest=(17*24)%5 using product%5

/- 第 185A 关 · 末两位如何校验大乘积 · 参考解 -/
example :
      ∃ small : Nat, (small=(203%100)*(407%100)) ∧
      ∃ tail : Nat, tail=small%100 ∧ tail=(203*407)%100 := by
  pm_step small : Nat where small=(203%100)*(407%100) using 21
  pm_finish tail : Nat where tail=small%100 ∧ tail=(203*407)%100 using 21

/- 第 186 关 · 为什么只看个位就能判偶数 · 参考解 -/
example (q r : Nat) :
      (10*q+r)%2=r%2 := by
  rw [show 10*q=2*(5*q) by omega]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 187 关 · 为什么末位为 0 或 5 · 参考解 -/
example (q r : Nat) :
      (10*q+r)%5=r%5 := by
  rw [show 10*q=5*(2*q) by omega]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 188 关 · 用整十去掉全部数量 · 参考解 -/
example :
      ∃ groups : Nat, (groups*10=3750) ∧
      ∃ remainder : Nat, 3750=10*groups+remainder ∧ remainder<10 := by
  pm_step groups : Nat where groups*10=3750 using 375
  pm_finish remainder : Nat where 3750=10*groups+remainder ∧ remainder<10 using 0

/- 第 189 关 · 同末位的反例 · 参考解 -/
example :
      ∃ good : Nat, (good%4=0 ∧ (good=14 ∨ good=24)) ∧
      ∃ bad : Nat, (bad=14 ∨ bad=24) ∧ bad%10=good%10 ∧ bad%4≠0 := by
  pm_step good : Nat where good%4=0 ∧ (good=14 ∨ good=24) using 24
  pm_finish bad : Nat where (bad=14 ∨ bad=24) ∧ bad%10=good%10 ∧ bad%4≠0 using 14

/- 第 190 关 · 被 4 整除看几位 · 参考解 -/
example (q r : Nat) :
      (100*q+r)%4=r%4 := by
  rw [show 100*q=4*(25*q) by omega]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 191 关 · 25 的四个尾数 · 参考解 -/
example (q r : Nat) :
      (100*q+r)%25=r%25 := by
  rw [show 100*q=25*(4*q) by omega]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 192 关 · 尾数 00、25、50、75 一个不漏吗 · 参考解 -/
example (r : Nat) (h : r<100) (good : r%25=0) :
      r=0 ∨ r=25 ∨ r=50 ∨ r=75 := by
  have groups : r/25=0 ∨ r/25=1 ∨ r/25=2 ∨ r/25=3 := by omega
  have restore : r=25*(r/25) := by have := Nat.mod_add_div r 25; omega
  rw [restore]; rcases groups with hq | hq | hq | hq <;> rw [hq] <;> decide

/- 第 192A 关 · 补一个未知的十位 · 参考解 -/
example :
      ∃ odd : Nat, (0<odd ∧ odd%2=1 ∧ (10*odd+6)%4=0 ∧ ∀ i : Fin odd, i.val%2≠1 ∨ (10*i.val+6)%4≠0) ∧
      ∃ digit : Nat, digit<10 ∧ (306+10*digit)%12=0 ∧ ∀ i : Fin digit, (306+10*i.val)%12≠0 := by
  pm_step odd : Nat where 0<odd ∧ odd%2=1 ∧ (10*odd+6)%4=0 ∧ ∀ i : Fin odd, i.val%2≠1 ∨ (10*i.val+6)%4≠0 using 1
  pm_finish digit : Nat where digit<10 ∧ (306+10*digit)%12=0 ∧ ∀ i : Fin digit, (306+10*i.val)%12≠0 using 3

/- 第 193 关 · 末两位都是零 · 参考解 -/
example :
      ∃ tail : Nat, (tail<100 ∧ tail%25=0 ∧ tail=PMath.readIn 10 [0,0]) ∧
      ∃ number : Nat, 100≤number ∧ number<200 ∧ number%100=tail ∧ number%25=0 := by
  pm_step tail : Nat where tail<100 ∧ tail%25=0 ∧ tail=PMath.readIn 10 [0,0] using 0
  pm_finish number : Nat where 100≤number ∧ number<200 ∧ number%100=tail ∧ number%25=0 using 100

/- 第 194 关 · 去掉九份，只留一份 · 参考解 -/
example (q r : Nat) :
      10*q+r=9*q+(q+r) := by
  pm_rewrite (10 : Nat) using (9+1)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/- 第 195 关 · 为什么各位和判 9 · 参考解 -/
example (h t u : Nat) :
      (100*h+10*t+u)%9=(h+t+u)%9 := by
  have H : 100*h+10*t+u=9*(11*h+t)+(h+t+u) := by omega
  rw [H]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 195A 关 · 十的任意次幂为何模九余一 · 参考解 -/
example (k : Nat) :
      10^k%9=1 := by
  induction k
  decide
  rename_i k prev
  rw [Nat.pow_succ,Nat.mul_mod,prev]

/- 第 196 关 · 为什么同一招也判 3 · 参考解 -/
example (q r : Nat) :
      (10*q+r)%3=(q+r)%3 := by
  have H : 10*q+r=9*q+(q+r) := by omega
  rw [H]
  rw [show 9*q=3*(3*q) by omega]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 197 关 · 填个位让九整除 · 参考解 -/
example :
      ∃ subTotal : Nat, (subTotal=5+2) ∧
      ∃ digit : Nat, digit<10 ∧ (subTotal+digit)%9=0 ∧ (520+digit)%9=0 := by
  pm_step subTotal : Nat where subTotal=5+2 using 7
  pm_finish digit : Nat where digit<10 ∧ (subTotal+digit)%9=0 ∧ (520+digit)%9=0 using 9-subTotal

/- 第 197A 关 · 两数模六同余，能否约二 · 参考解 -/
example :
      ∃ same : Nat, (same=(2*1)%6 ∧ same=(2*4)%6) ∧
      ∃ newMod : Nat, newMod>1 ∧ newMod∣6 ∧ 1%newMod=4%newMod := by
  pm_step same : Nat where same=(2*1)%6 ∧ same=(2*4)%6 using 2
  pm_finish newMod : Nat where newMod>1 ∧ newMod∣6 ∧ 1%newMod=4%newMod using 3

/- 第 198 关 · 重排后余数变不变 · 参考解 -/
example :
      ∃ sum : Nat, (sum=4+2+6 ∧ sum=6+4+2) ∧
      ∃ rem : Nat, rem=sum%9 ∧ rem=426%9 ∧ rem=642%9 := by
  pm_step sum : Nat where sum=4+2+6 ∧ sum=6+4+2 using 12
  pm_finish rem : Nat where rem=sum%9 ∧ rem=426%9 ∧ rem=642%9 using sum%9

/- 第 199 关 · 任意多位数也能判 9 · 参考解 -/
example (ds : List PMath.Digit) :
      PMath.value ds%9=PMath.digitSum ds%9 := by
  induction ds
  rfl
  rename_i u left shorter
  simp only [PMath.value, PMath.digitSum]
  simp only [Nat.add_mod _ _ 9, Nat.mul_mod _ _ 9, show 10%9=1 by decide, Nat.one_mul, Nat.mod_mod] at *
  rw [shorter]

/- 第 200 关 · 从判九迁移到判三 · 参考解 -/
example (ds : List PMath.Digit) :
      PMath.value ds%3=PMath.digitSum ds%3 := by
  apply PMath.digitTest
  decide

/- 第 201 关 · 判 6 的另一方向 · 参考解 -/
example (n : Nat) (h : n%6=0) :
      n%2=0 ∧ n%3=0 := by
  have six : 6∣n := Nat.dvd_of_mod_eq_zero h
  constructor
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2∣6) six)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 3∣6) six)

/- 第 201A 关 · 一周循环上的日期 · 参考解 -/
example :
      ∃ days : Nat, (days=100%7) ∧
      ∃ day : Nat, day=(3+days)%7 := by
  pm_step days : Nat where days=100%7 using 2
  pm_finish day : Nat where day=(3+days)%7 using 5

/- 第 202 关 · 判 6 为什么要同时过两关 · 参考解 -/
example (n : Nat) (h2 : n%2=0) (h3 : n%3=0) :
      n%6=0 := by
  have even : n%6=0 ∨ n%6=2 ∨ n%6=4 := by omega
  have notTwo : n%6≠2 := by omega
  have notFour : n%6≠4 := by omega
  exact even.resolve_right (fun h => h.elim notTwo notFour)

/- 第 203 关 · 既要整除六，又要个位最小 · 参考解 -/
example :
      ∃ sum : Nat, (sum=7+3) ∧
      ∃ digit : Nat, digit<10 ∧ digit%2=0 ∧ (sum+digit)%3=0 ∧ (730+digit)%6=0 ∧ ∀ i : Fin digit, (730+i.val)%6≠0 := by
  pm_step sum : Nat where sum=7+3 using 10
  pm_finish digit : Nat where digit<10 ∧ digit%2=0 ∧ (sum+digit)%3=0 ∧ (730+digit)%6=0 ∧ ∀ i : Fin digit, (730+i.val)%6≠0 using 2

/- 第 204 关 · 能把两个条件直接相乘吗 · 参考解 -/
example :
      ∃ shared : Nat, (shared=Nat.lcm 4 6) ∧
      ∃ rem : Nat, 12%4=0 ∧ 12%6=0 ∧ rem=shared%(4*6) ∧ rem≠0 := by
  pm_step shared : Nat where shared=Nat.lcm 4 6 using 12
  pm_finish rem : Nat where 12%4=0 ∧ 12%6=0 ∧ rem=shared%(4*6) ∧ rem≠0 using 12

/- 第 205 关 · 怎样自己发明判 8 的规则 · 参考解 -/
example (q r : Nat) :
      (1000*q+r)%8=r%8 := by
  rw [show 1000*q=8*(125*q) by omega]
  exact Nat.mul_add_mod_self_left _ _ _

/- 第 206 关 · 一个数同时过三道检查 · 参考解 -/
example :
      ∃ groups : Nat, (8*groups=328) ∧
      ∃ chosen : Nat, (chosen=324 ∨ chosen=325 ∨ chosen=328) ∧ chosen=8*groups ∧ chosen%4=0 ∧ chosen%2=0 := by
  pm_step groups : Nat where 8*groups=328 using 41
  pm_finish chosen : Nat where (chosen=324 ∨ chosen=325 ∨ chosen=328) ∧ chosen=8*groups ∧ chosen%4=0 ∧ chosen%2=0 using 328

/- 第 207 关 · 十一的交替和 · 参考解 -/
example :
      ∃ alternating : Int, (alternating=7-1+5) ∧
      ∃ remainder : Int, remainder=alternating%11 ∧ remainder=517%11 := by
  pm_step alternating : Int where alternating=7-1+5 using 11
  pm_finish remainder : Int where remainder=alternating%11 ∧ remainder=517%11 using 0

/- 第 208 关 · 为什么 11 要交替加减 · 参考解 -/
example (q u : Int) :
      (10*q+u)%11=(u-q)%11 := by
  have H : 10*q+u=11*q+(u-q) := by omega
  rw [H]
  exact Int.mul_add_emod_self_left _ _ _

/- 第 209 关 · 零也是十一的倍数 · 参考解 -/
example :
      ∃ first : Int, (first=1-2+1) ∧
      ∃ second : Int, (second=3-2+1) ∧
      ∃ number : Nat, (number=121 ∨ number=123) ∧ (if number=121 then first else second)=0 ∧ number%11=0 := by
  pm_step first : Int where first=1-2+1 using 0
  pm_step second : Int where second=3-2+1 using 2
  pm_finish number : Nat where (number=121 ∨ number=123) ∧ (if number=121 then first else second)=0 ∧ number%11=0 using 121

/- 第 210 关 · 同时判三与四 · 参考解 -/
example :
      ∃ tail : Nat, (tail=312%100 ∧ tail%4=0) ∧
      ∃ number : Nat, (number=312 ∨ number=318) ∧ number%100=tail ∧ number%3=0 ∧ number%12=0 ∧ 318%12≠0 := by
  pm_step tail : Nat where tail=312%100 ∧ tail%4=0 using 12
  pm_finish number : Nat where (number=312 ∨ number=318) ∧ number%100=tail ∧ number%3=0 ∧ number%12=0 ∧ 318%12≠0 using 312

/- 第 211 关 · 先分五再分三 · 参考解 -/
example :
      ∃ packs : Nat, (5*packs=735) ∧
      ∃ groups : Nat, 3*groups=packs ∧ 15*groups=735 := by
  pm_step packs : Nat where 5*packs=735 using 147
  pm_finish groups : Nat where 3*groups=packs ∧ 15*groups=735 using 49

/- 第 212 关 · 自己推出判一百二十五的规则 · 参考解 -/
example :
      ∃ groups : Nat, (125*groups=1000) ∧
      ∃ tail : Nat, tail=17125%1000 ∧ tail%125=17125%125 := by
  pm_step groups : Nat where 125*groups=1000 using 8
  pm_finish tail : Nat where tail=17125%1000 ∧ tail%125=17125%125 using 125

/- 第 213 关 · 给过强的判别找反例 · 参考解 -/
example :
      ∃ counterexample : Nat, (counterexample%27≠0 ∧ counterexample=PMath.readIn 10 [1,8]) ∧
      ∃ divisor : Nat, (divisor=9 ∨ divisor=27) ∧ 9%divisor=0 ∧ counterexample%divisor=0 := by
  pm_step counterexample : Nat where counterexample%27≠0 ∧ counterexample=PMath.readIn 10 [1,8] using 18
  pm_finish divisor : Nat where (divisor=9 ∨ divisor=27) ∧ 9%divisor=0 ∧ counterexample%divisor=0 using 9

/- 第 214 关 · 代币问题中的不可能金额 · 参考解 -/
example :
      ∃ start : Nat, (start=10*2) ∧
      ∃ jump : Nat, (2+jump=5) ∧
      ∃ impossible : Nat, (impossible=37 ∨ impossible=38) ∧ (impossible-start)%jump≠0 ∧ ∀ i : Fin 11, start+jump*i.val≠impossible := by
  pm_step start : Nat where start=10*2 using 20
  pm_step jump : Nat where 2+jump=5 using 3
  pm_finish impossible : Nat where (impossible=37 ∨ impossible=38) ∧ (impossible-start)%jump≠0 ∧ ∀ i : Fin 11, start+jump*i.val≠impossible using 37

/- 第 214A 关 · 鸡兔腿数的必要条件 · 参考解 -/
example (c r : Nat) :
      2∣2*c+4*r := by
  refine ⟨c+2*r,?_⟩
  omega

/- 第 215 关 · 素数从哪里开始 · 参考解 -/
example :
      ∃ factor : Nat, (1<factor ∧ factor<9 ∧ factor∣9) ∧
      ∃ chosen : Nat, (chosen=1 ∨ chosen=9 ∨ chosen=11) ∧ PMath.prime chosen := by
  pm_step factor : Nat where 1<factor ∧ factor<9 ∧ factor∣9 using 3
  pm_finish chosen : Nat where (chosen=1 ∨ chosen=9 ∨ chosen=11) ∧ PMath.prime chosen using 11

/- 第 215A 关 · 因子总是成对出现吗 · 参考解 -/
example :
      ∃ mate : Nat, (4*mate=36) ∧
      ∃ middle : Nat, middle*middle=36 := by
  pm_step mate : Nat where 4*mate=36 using 9
  pm_finish middle : Nat where middle*middle=36 using 6

/- 第 216 关 · 筛掉重复的倍数 · 参考解 -/
example :
      ∃ survivors : List Nat, (survivors=(List.range' 26 5).filter (fun n => n%2 != 0 && n%3 != 0 && n%5 != 0)) ∧
      ∃ answer : Nat, (answer∈survivors ∧ PMath.prime answer) ∧
      (∀ a b : Nat, 5<a → 5<b → 30<a*b) := by
  pm_step survivors : List Nat where survivors=(List.range' 26 5).filter (fun n => n%2 != 0 && n%3 != 0 && n%5 != 0) using [29]
  pm_step answer : Nat where answer∈survivors ∧ PMath.prime answer using 29
  intro a b largeA largeB
  have lower : 6*6≤a*b := Nat.mul_le_mul (by omega) (by omega)
  omega

/- 第 216A 关 · 筛表为何从平方开始划 · 参考解 -/
example :
      ∃ start : Nat, (start=5^2 ∧ start%2≠0 ∧ start%3≠0) ∧
      ∃ mate : Nat, 5*mate=35 := by
  pm_step start : Nat where start=5^2 ∧ start%2≠0 ∧ start%3≠0 using 25
  pm_finish mate : Nat where 5*mate=35 using 7

/- 第 216B 关 · 找到一个中间因子足以排除素数 · 参考解 -/
example (d n : Nat) (proper : 1<d) (smaller : d<n) (divides : d∣n) :
      ¬PMath.prime n := by
  intro prime
  have one : d=1 := prime.2 ⟨d,smaller⟩ divides
  omega

/- 第 217 关 · 验证一个猜想实例 · 参考解 -/
example :
      ∃ partner : Nat, (11+partner=28) ∧
      ∃ pair : List Nat, pair.Perm [11,partner] ∧ pair.sum=28 ∧ pair.all (fun p => decide (PMath.prime p)) := by
  pm_step partner : Nat where 11+partner=28 using 17
  pm_finish pair : List Nat where pair.Perm [11,partner] ∧ pair.sum=28 ∧ pair.all (fun p => decide (PMath.prime p)) using [11,17]

/- 第 217 关 · 验证一个猜想实例 · 备选解 -/
example :
      ∃ partner : Nat, (11+partner=28) ∧
      ∃ pair : List Nat, pair.Perm [11,partner] ∧ pair.sum=28 ∧ pair.all (fun p => decide (PMath.prime p)) := by
  pm_step partner : Nat where 11+partner=28 using 17
  pm_finish pair : List Nat where pair.Perm [11,partner] ∧ pair.sum=28 ∧ pair.all (fun p => decide (PMath.prime p)) using [17,11]

/- 第 217A 关 · 素数的平方还是素数吗 · 参考解 -/
example :
      ∃ p : Nat, (PMath.prime p ∧ p*p=49) ∧
      ∃ q : Nat, 1<q ∧ q<49 ∧ q∣49 := by
  pm_step p : Nat where PMath.prime p ∧ p*p=49 using 7
  pm_finish q : Nat where 1<q ∧ q<49 ∧ q∣49 using 7

/- 第 218 关 · 一棵分解树的叶子 · 参考解 -/
example :
      ∃ leaves : List Nat, (PMath.factors 60 leaves) ∧
      ∃ copies : Nat, copies=leaves.count 2 := by
  pm_step leaves : List Nat where PMath.factors 60 leaves using [2,3,2,5]
  pm_finish copies : Nat where copies=leaves.count 2 using leaves.count 2

/- 第 218 关 · 一棵分解树的叶子 · 备选解 -/
example :
      ∃ leaves : List Nat, (PMath.factors 60 leaves) ∧
      ∃ copies : Nat, copies=leaves.count 2 := by
  pm_step leaves : List Nat where PMath.factors 60 leaves using [2,2,3,5]
  pm_finish copies : Nat where copies=leaves.count 2 using leaves.count 2

/- 第 218A 关 · 为什么素因数清单不收一 · 参考解 -/
example :
      ∃ value : Nat, (value=([1,2,3]:List Nat).prod ∧ value=2*3) ∧
      ∃ list : List Nat, PMath.factors value list := by
  pm_step value : Nat where value=([1,2,3]:List Nat).prod ∧ value=2*3 using 6
  pm_finish list : List Nat where PMath.factors value list using [2,3]

/- 第 218A 关 · 为什么素因数清单不收一 · 备选解 -/
example :
      ∃ value : Nat, (value=([1,2,3]:List Nat).prod ∧ value=2*3) ∧
      ∃ list : List Nat, PMath.factors value list := by
  pm_step value : Nat where value=([1,2,3]:List Nat).prod ∧ value=2*3 using 6
  pm_finish list : List Nat where PMath.factors value list using [3,2]

/- 第 219 关 · 换一棵树也得到同一组叶子 · 参考解 -/
example :
      ∃ other : List Nat, (PMath.factors 60 other ∧ other.Perm [2,3,2,5]) ∧
      ∃ largest : Nat, largest∈other ∧ other.all (fun p => p≤largest) := by
  pm_step other : List Nat where PMath.factors 60 other ∧ other.Perm [2,3,2,5] using [2,2,3,5]
  pm_finish largest : Nat where largest∈other ∧ other.all (fun p => p≤largest) using 5

/- 第 219 关 · 换一棵树也得到同一组叶子 · 备选解 -/
example :
      ∃ other : List Nat, (PMath.factors 60 other ∧ other.Perm [2,3,2,5]) ∧
      ∃ largest : Nat, largest∈other ∧ other.all (fun p => p≤largest) := by
  pm_step other : List Nat where PMath.factors 60 other ∧ other.Perm [2,3,2,5] using [5,3,2,2]
  pm_finish largest : Nat where largest∈other ∧ other.all (fun p => p≤largest) using 5

/- 第 219A 关 · 从素因数重数数因子 · 参考解 -/
example :
      ∃ options : Nat, (options=3+1) ∧
      ∃ count : Nat, count=options*(2+1) ∧ count=((List.range' 1 72).filter (fun k => 72%k==0)).length := by
  pm_step options : Nat where options=3+1 using 4
  pm_finish count : Nat where count=options*(2+1) ∧ count=((List.range' 1 72).filter (fun k => 72%k==0)).length using 12

/- 第 219B 关 · 质因数分解的次数怎样检验整除 · 参考解 -/
example {n p : Nat} {xs : List Nat} (hp : PMath.prime p) (cards : PMath.factors n xs) (k : Nat) :
      p^k∣n ↔ k≤xs.count p := by
  obtain ⟨rest,split,noneLeft⟩ := PMath.splitPrimeCards hp xs cards.2
  rw [← cards.1, split]
  exact PMath.powerFits hp noneLeft _ _

/- 第 220 关 · 为什么分解一定找得到 · 参考解 -/
example (n : Nat) (hn : 1<n) :
      ∃ xs : List Nat, PMath.factors n xs := by
  induction n using Nat.strongRecOn
  rename_i n smaller
  by_cases prime : PMath.prime n
  exact ⟨[n], PMath.oneFactor prime⟩
  obtain ⟨a,b,ha,ltA,hb,ltB,mul⟩ := PMath.splitComposite n hn prime
  obtain ⟨xs, left⟩ := smaller a ltA ha
  obtain ⟨ys, right⟩ := smaller b ltB hb
  exact ⟨xs++ys, mul ▸ PMath.joinFactors left right⟩

/- 第 220A 关 · 两份素因数清单怎样拼 · 参考解 -/
example (a b : Nat) (xs ys : List Nat) (hx : PMath.factors a xs) (hy : PMath.factors b ys) :
      PMath.factors (a*b) (xs++ys) := by
  constructor
  rw [List.prod_append,hx.1,hy.1]
  simp [List.all_append,hx.2,hy.2]

/- 第 221 关 · 素数为什么必落在一个因数中 · 参考解 -/
example (p a b : Nat) (prime : PMath.prime p) (product : p∣a*b) (leftSide : ¬p∣a) :
      p∣b := by
  have options := PMath.primeDivisor prime (Nat.gcd_dvd_left p a)
  have cop : Nat.Coprime p a := options.resolve_right (fun e => leftSide (e ▸ Nat.gcd_dvd_right p a))
  exact cop.dvd_of_dvd_mul_left product

/- 第 222 关 · 匹配一片叶子再消去 · 参考解 -/
example :
      ∃ matched : Nat, (matched=7 ∧ matched∣84) ∧
      ∃ rest : Nat, matched*rest=84 ∧ PMath.factors rest [2,2,3] := by
  pm_step matched : Nat where matched=7 ∧ matched∣84 using 7
  pm_finish rest : Nat where matched*rest=84 ∧ PMath.factors rest [2,2,3] using 12

/- 第 222A 关 · 乘积相同，因子就逐个相同吗 · 参考解 -/
example :
      ∃ value : Nat, (value=2*18 ∧ value=3*12) ∧
      ∃ leaves : List Nat, PMath.factors value leaves := by
  pm_step value : Nat where value=2*18 ∧ value=3*12 using 36
  pm_finish leaves : List Nat where PMath.factors value leaves using [2,2,3,3]

/- 第 223 关 · 为什么两棵树只有顺序会不同 · 参考解 -/
example (xs ys : List Nat) (hx : PMath.primeList xs) (hy : PMath.primeList ys) (same : xs.prod=ys.prod) :
      xs.Perm ys := by
  induction xs generalizing ys
  have empty := PMath.emptyOfProductOne hy same.symm
  exact empty ▸ List.Perm.nil
  rename_i p ps shorter
  have parts := PMath.unconsPrimes hx
  have found := PMath.matchPrime parts.1 ys hy (PMath.dividesOtherProduct same)
  have restEq := PMath.cancelMatched parts.1 found same
  have rest := shorter (ys.erase p) parts.2 (PMath.allAfterErase hy) restEq
  exact (rest.cons p).trans (List.perm_cons_erase found).symm

/- 第 224 关 · 从两个倍数取出余数 · 参考解 -/
example :
      ∃ q : Nat, (18*q≤48 ∧ 48<18*(q+1)) ∧
      ∃ r : Nat, 18*q+r=48 ∧ r<18 ∧ Nat.gcd 48 18=Nat.gcd 18 r := by
  pm_step q : Nat where 18*q≤48 ∧ 48<18*(q+1) using 2
  pm_finish r : Nat where 18*q+r=48 ∧ r<18 ∧ Nat.gcd 48 18=Nat.gcd 18 r using 12

/- 第 224A 关 · 用同样大的方砖铺地 · 参考解 -/
example :
      ∃ edge : Nat, (edge=Nat.gcd 30 18) ∧
      ∃ tiles : Nat, tiles=(30/edge)*(18/edge) := by
  pm_step edge : Nat where edge=Nat.gcd 30 18 using 6
  pm_finish tiles : Nat where tiles=(30/edge)*(18/edge) using 15

/- 第 224B 关 · 怎样给最大公约数发证书 · 参考解 -/
example :
      ∃ g : Nat, (g=Nat.gcd 18 30 ∧ g∣18 ∧ g∣30) ∧
      ∃ cards : List Nat, cards=(List.range' 1 18).filter (fun n => 18%n==0 && 30%n==0) ∧ cards.all (fun n => g%n==0) := by
  pm_step g : Nat where g=Nat.gcd 18 30 ∧ g∣18 ∧ g∣30 using 6
  pm_finish cards : List Nat where cards=(List.range' 1 18).filter (fun n => 18%n==0 && 30%n==0) ∧ cards.all (fun n => g%n==0) using [1,2,3,6]

/- 第 225 关 · 辗转相除直到零 · 参考解 -/
example :
      ∃ a : Nat, (a=48%18) ∧
      ∃ b : Nat, (b=18%a) ∧
      ∃ g : Nat, a%b=0 ∧ g=b ∧ g=Nat.gcd 48 18 := by
  pm_step a : Nat where a=48%18 using 12
  pm_step b : Nat where b=18%a using 18%a
  pm_finish g : Nat where a%b=0 ∧ g=b ∧ g=Nat.gcd 48 18 using 6

/- 第 225A 关 · 交换辗转相除的起点 · 参考解 -/
example :
      ∃ first : Nat, (first=63%27 ∧ 27%first=0) ∧
      ∃ swapped : Nat, swapped=27%63 ∧ Nat.gcd 27 63=first := by
  pm_step first : Nat where first=63%27 ∧ 27%first=0 using 9
  pm_finish swapped : Nat where swapped=27%63 ∧ Nat.gcd 27 63=first using 27

/- 第 225B 关 · 余数接力赛 · 参考解 -/
example :
      ∃ r : Nat, (1071=2*462+r ∧ r<462) ∧
      ∃ s : Nat, (462=3*r+s ∧ s<r) ∧
      ∃ last : Nat, (r=7*s+last ∧ last<s) ∧
      ∃ answer : Nat, answer=s ∧ PMath.euclidRun 1071 462=(answer,[r,s,last]) := by
  pm_step r : Nat where 1071=2*462+r ∧ r<462 using 147
  pm_step s : Nat where 462=3*r+s ∧ s<r using 21
  pm_step last : Nat where r=7*s+last ∧ last<s using 0
  pm_finish answer : Nat where answer=s ∧ PMath.euclidRun 1071 462=(answer,[r,s,last]) using 21

/- 第 225C 关 · 第一轮就整除或右栏已经为零 · 参考解 -/
example :
      ∃ a : Nat, (PMath.euclidRun 45 15=(a,[0])) ∧
      ∃ b : Nat, PMath.euclidRun 35 0=(b,[]) ∧ Nat.gcd 35 0=b := by
  pm_step a : Nat where PMath.euclidRun 45 15=(a,[0]) using 15
  pm_finish b : Nat where PMath.euclidRun 35 0=(b,[]) ∧ Nat.gcd 35 0=b using 35

/- 第 226 关 · 反向读余数记录 · 参考解 -/
example :
      ∃ removed : Int, (48-removed*18=12) ∧
      ∃ coefficient : Int, 6=18-(48-removed*18) ∧ 6=coefficient*18-48 := by
  pm_step removed : Int where 48-removed*18=12 using 2
  pm_finish coefficient : Int where 6=18-(48-removed*18) ∧ 6=coefficient*18-48 using 3

/- 第 226A 关 · 用两个水壶量出一升 · 参考解 -/
example :
      ∃ three : Nat, (three=2*3) ∧
      ∃ large : Nat, 1+5*large=three := by
  pm_step three : Nat where three=2*3 using 6
  pm_finish large : Nat where 1+5*large=three using 1

/- 第 227 关 · 票价的公因数限制 · 参考解 -/
example :
      ∃ g : Nat, (g=Nat.gcd 8 12) ∧
      ∃ bad : Nat, (bad=14 ∨ bad=20) ∧ bad%g≠0 := by
  pm_step g : Nat where g=Nat.gcd 8 12 using 4
  pm_finish bad : Nat where (bad=14 ∨ bad=20) ∧ bad%g≠0 using 14

/- 第 227A 关 · 任何整数组合的公因数限制 · 参考解 -/
example (d a b u v : Int) (ha : d∣a) (hb : d∣b) :
      d∣u*a+v*b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨u*i+v*j,?_⟩
  rw [hi,hj]; grind

/- 第 228 关 · 辗转相除为什么不改变公因子 · 参考解 -/
example (b r q d : Nat) :
      (d∣b ∧ d∣b*q+r) ↔ (d∣b ∧ d∣r) := by
  constructor
  intro old
  exact ⟨old.1, (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd old.1 q)).mpr old.2⟩
  intro newPair
  exact ⟨newPair.1, Nat.dvd_add (Nat.dvd_mul_right_of_dvd newPair.1 q) newPair.2⟩

/- 第 228A 关 · 任意一步都保持最大公约数 · 参考解 -/
example (a b : Nat) :
      Nat.gcd a b=Nat.gcd b (a%b) := by
  obtain ⟨da,db⟩ := Nat.gcd_dvd a b
  obtain ⟨eb,er⟩ := Nat.gcd_dvd b (a%b)
  apply Nat.dvd_antisymm
  exact Nat.dvd_gcd db ((Nat.dvd_mod_iff db).mpr da)
  exact Nat.dvd_gcd ((Nat.dvd_mod_iff eb).mp er) eb

namespace PracticeEnv3

theorem PMath.schoolGcdStep (a b : Nat) :
      Nat.gcd a b=Nat.gcd b (a%b) := by
  obtain ⟨da,db⟩ := Nat.gcd_dvd a b
  obtain ⟨eb,er⟩ := Nat.gcd_dvd b (a%b)
  apply Nat.dvd_antisymm
  exact Nat.dvd_gcd db ((Nat.dvd_mod_iff db).mpr da)
  exact Nat.dvd_gcd ((Nat.dvd_mod_iff eb).mp er) eb

/- 第 228B 关 · 辗转相除对每个输入都正确 · 参考解 -/
example (a b : Nat) :
      (PMath.euclidRun a b).1=Nat.gcd a b := by
  induction b using Nat.strongRecOn generalizing a
  rename_i b smaller
  by_cases stop : b=0
  subst b; rw [PMath.euclidStop, Nat.gcd_zero_right]
  have pos := Nat.pos_of_ne_zero stop
  have next := smaller (a%b) (Nat.mod_lt a pos) b
  exact (PMath.euclidNext a b pos).trans (next.trans (PMath.schoolGcdStep a b).symm)

end PracticeEnv3

/- 第 229 关 · 为每个素数选够用的指数 · 参考解 -/
example :
      ∃ twos : Nat, (twos=max (([2,2,3]:List Nat).count 2) (([2,3,3]:List Nat).count 2)) ∧
      ∃ threes : Nat, (threes=max (([2,2,3]:List Nat).count 3) (([2,3,3]:List Nat).count 3)) ∧
      ∃ common : Nat, common=2^twos*3^threes ∧ common=Nat.lcm 12 18 := by
  pm_step twos : Nat where twos=max (([2,2,3]:List Nat).count 2) (([2,3,3]:List Nat).count 2) using 2
  pm_step threes : Nat where threes=max (([2,2,3]:List Nat).count 3) (([2,3,3]:List Nat).count 3) using 2
  pm_finish common : Nat where common=2^twos*3^threes ∧ common=Nat.lcm 12 18 using 36

/- 第 229A 关 · 两个灯何时再同亮 · 参考解 -/
example :
      ∃ period : Nat, (period=Nat.lcm 8 12) ∧
      ∃ hits : Nat, hits=60/period := by
  pm_step period : Nat where period=Nat.lcm 8 12 using 24
  pm_finish hits : Nat where hits=60/period using 2

/- 第 229B 关 · 平方数与摆方阵 · 参考解 -/
example :
      ∃ side : Nat, (side^2=16) ∧
      ∃ border : Nat, 16+border=(side+1)^2 := by
  pm_step side : Nat where side^2=16 using 4
  pm_finish border : Nat where 16+border=(side+1)^2 using 9

/- 第 229C 关 · 平方根和根号所选的值 · 参考解 -/
example :
      ∃ main : Int, (main≥0 ∧ main^2=25) ∧
      ∃ other : Int, other^2=25 ∧ other≠main := by
  pm_step main : Int where main≥0 ∧ main^2=25 using 5
  pm_finish other : Int where other^2=25 ∧ other≠main using -5

/- 第 229D 关 · 开平方与开立方在问同一件事吗 · 参考解 -/
example :
      ∃ square : Nat, (square^2=64) ∧
      ∃ cube : Nat, cube^3=64 ∧ cube≠square := by
  pm_step square : Nat where square^2=64 using 8
  pm_finish cube : Nat where cube^3=64 ∧ cube≠square using 4

/- 第 229E 关 · 非负平方根为什么取绝对大小 · 参考解 -/
example (x : Rat) (neg : x≤0) :
      0≤ -x ∧ (-x)^2=x^2 := by
  constructor
  grind
  grind

/- 第 229F 关 · 乘一个平方数不会破坏完全平方 · 参考解 -/
example (n m a b : Nat) (hn : a^2=n) (hm : b^2=m) :
      ∃ r : Nat, r^2=n*m := by
  refine ⟨a*b,?_⟩
  rw [← hn,← hm]
  grind

/- 第 229G 关 · 给 48 与 180 逐栏配质数卡 · 参考解 -/
example :
      ∃ left : List Nat, (PMath.factors 48 left) ∧
      ∃ right : List Nat, (PMath.factors 180 right) ∧
      ∃ g : Nat, (g=2^(min (left.count 2) (right.count 2))*3^(min (left.count 3) (right.count 3))*5^(min (left.count 5) (right.count 5)) ∧ g=Nat.gcd 48 180) ∧
      ∃ l : Nat, l=2^(max (left.count 2) (right.count 2))*3^(max (left.count 3) (right.count 3))*5^(max (left.count 5) (right.count 5)) ∧ l=Nat.lcm 48 180 := by
  pm_step left : List Nat where PMath.factors 48 left using [2,2,2,2,3]
  pm_step right : List Nat where PMath.factors 180 right using [2,2,3,3,5]
  pm_step g : Nat where g=2^(min (left.count 2) (right.count 2))*3^(min (left.count 3) (right.count 3))*5^(min (left.count 5) (right.count 5)) ∧ g=Nat.gcd 48 180 using 12
  pm_finish l : Nat where l=2^(max (left.count 2) (right.count 2))*3^(max (left.count 3) (right.count 3))*5^(max (left.count 5) (right.count 5)) ∧ l=Nat.lcm 48 180 using 720

namespace PracticeEnv4

theorem PMath.cardDivides {n p : Nat} {xs : List Nat} (hp : PMath.prime p) (cards : PMath.factors n xs) (k : Nat) :
      p^k∣n ↔ k≤xs.count p := by
  obtain ⟨rest,split,noneLeft⟩ := PMath.splitPrimeCards hp xs cards.2
  rw [← cards.1, split]
  exact PMath.powerFits hp noneLeft _ _

/- 第 229H 关 · 为什么最大公约数要取小 · 参考解 -/
example {a b p : Nat} {xs ys : List Nat} (prime : PMath.prime p) (left : PMath.factors a xs) (right : PMath.factors b ys) (k : Nat) :
      p^k∣Nat.gcd a b ↔ k≤min (xs.count p) (ys.count p) := by
  rw [Nat.dvd_gcd_iff]
  rw [PMath.cardDivides prime left k, PMath.cardDivides prime right k]
  omega

end PracticeEnv4

/- 第 229I 关 · 能被两数整除够不够称最小 · 参考解 -/
example :
      ∃ first : Nat, (0<first ∧ 6∣first ∧ 8∣first ∧ ∀ i : Fin first, 0<i.val → ¬(6∣i.val ∧ 8∣i.val)) ∧
      ∃ times : Nat, first*times=48 := by
  pm_step first : Nat where 0<first ∧ 6∣first ∧ 8∣first ∧ ∀ i : Fin first, 0<i.val → ¬(6∣i.val ∧ 8∣i.val) using 24
  pm_finish times : Nat where first*times=48 using 2

namespace PracticeEnv4

/- 第 229J 关 · 为什么最小公倍数要取大 · 参考解 -/
example {a b p : Nat} {xs ys : List Nat} (prime : PMath.prime p) (left : PMath.factors a xs) (right : PMath.factors b ys) (k : Nat) :
      p^k∣Nat.lcm a b ↔ k≤max (xs.count p) (ys.count p) := by
  obtain ⟨cap, fitA, fitB, limit⟩ := PMath.capForCommonMultiple prime left right
  constructor
  intro take; exact (limit k).mp (Nat.dvd_trans take (Nat.lcm_dvd fitA fitB))
  intro enough; by_cases fromA : k≤xs.count p
  exact Nat.dvd_trans ((PMath.cardDivides prime left k).mpr fromA) (Nat.dvd_lcm_left a b)
  have fromB : k≤ys.count p := by omega
  exact Nat.dvd_trans ((PMath.cardDivides prime right k).mpr fromB) (Nat.dvd_lcm_right a b)

end PracticeEnv4

/- 第 229K 关 · 同求 180 和 48 的最大公约数 · 余数接力 -/
example :
      Nat.gcd 180 48=12 := by
  have rowA := PMath.gcdRecord (show 180=48*3+36 by decide)
  have rowB := PMath.gcdRecord (show 48=36*1+12 by decide)
  have stop : Nat.gcd 36 12=12 := Nat.gcd_eq_right (by decide)
  exact rowA.trans (rowB.trans stop)

/- 第 229K 关 · 同求 180 和 48 的最大公约数 · 质因数分解 -/
example :
      Nat.gcd 180 48=12 := by
  have shared := Nat.gcd_mul_left (2^2*3) (3*5) (2^2)
  have clean : Nat.gcd (3*5) (2^2)=1 := by decide
  exact shared.trans (congrArg (fun n => (2^2*3)*n) clean)

/- 第 229L 关 · 两个答案的乘积为什么好验算 · 参考解 -/
example (i j a b : Nat) :
      min i j+max i j=i+j ∧ Nat.gcd a b*Nat.lcm a b=a*b := by
  constructor
  omega
  have divides := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a b) b
  rw [Nat.lcm_eq_mul_div]
  exact Nat.mul_div_cancel' divides

namespace PracticeEnv5

theorem PMath.gcdExample :
      Nat.gcd 180 48=12 := by
  have rowA := PMath.gcdRecord (show 180=48*3+36 by decide)
  have rowB := PMath.gcdRecord (show 48=36*1+12 by decide)
  have stop : Nat.gcd 36 12=12 := Nat.gcd_eq_right (by decide)
  exact rowA.trans (rowB.trans stop)

/- 第 229M 关 · 最小公倍数，两条路线求同一个答案 · 取足质因数 -/
example :
      Nat.lcm 180 48=720 := by
  have upper : Nat.lcm 180 48∣720 := Nat.lcm_dvd (by decide) (by decide)
  have twos : 16∣Nat.lcm 180 48 := Nat.dvd_trans (by decide : 16∣48) (Nat.dvd_lcm_right 180 48)
  have odds : 45∣Nat.lcm 180 48 := Nat.dvd_trans (by decide : 45∣180) (Nat.dvd_lcm_left 180 48)
  have lower := (show Nat.Coprime 16 45 by decide).mul_dvd_of_dvd_of_dvd twos odds
  exact Nat.dvd_antisymm upper lower

/- 第 229M 关 · 最小公倍数，两条路线求同一个答案 · 先求最大公约数 -/
example :
      Nat.lcm 180 48=720 := by
  have formula := Nat.lcm_eq_mul_div 180 48
  exact formula.trans (congrArg (fun g => 180*48/g) PMath.gcdExample)

end PracticeEnv5

/- 第 229N 关 · 互素时可以直接相乘 · 参考解 -/
example (a b : Nat) (separate : Nat.Coprime a b) :
      Nat.lcm a b=a*b ∧ Nat.lcm 6 8≠6*8 := by
  constructor
  rw [Nat.lcm_eq_mul_div, separate.gcd_eq_one, Nat.div_one]
  decide

/- 第 229O 关 · 一个数已经包含另一个数 · 参考解 -/
example (a b : Nat) (contained : a∣b) :
      Nat.gcd a b=a ∧ Nat.lcm a b=b := by
  constructor
  exact Nat.gcd_eq_left contained
  exact Nat.lcm_eq_right contained

namespace PracticeEnv6

theorem PMath.factorExists (n : Nat) (hn : 1<n) :
      ∃ xs : List Nat, PMath.factors n xs := by
  induction n using Nat.strongRecOn
  rename_i n smaller
  by_cases prime : PMath.prime n
  exact ⟨[n], PMath.oneFactor prime⟩
  obtain ⟨a,b,ha,ltA,hb,ltB,mul⟩ := PMath.splitComposite n hn prime
  obtain ⟨xs, left⟩ := smaller a ltA ha
  obtain ⟨ys, right⟩ := smaller b ltB hb
  exact ⟨xs++ys, mul ▸ PMath.joinFactors left right⟩

/- 第 229P 关 · 互素就是没有共同质因子 · 参考解 -/
example (a b : Nat) (positive : 0<a) :
      Nat.Coprime a b ↔ ∀ p, PMath.prime p → p∣a → ¬p∣b := by
  constructor
  intro cop p prime pa pb; exact Nat.not_coprime_of_dvd_of_dvd prime.1 pa pb cop
  intro disjoint; apply Classical.byContradiction; intro notOne
  have big : 1<Nat.gcd a b := by have pos := Nat.gcd_pos_of_pos_left b positive; change Nat.gcd a b≠1 at notOne; omega
  obtain ⟨xs,factors⟩ := PMath.factorExists (Nat.gcd a b) big
  obtain ⟨p,prime,divides⟩ := PMath.primeFromFactors big factors
  exact disjoint p prime (Nat.dvd_trans divides (Nat.gcd_dvd_left a b)) (Nat.dvd_trans divides (Nat.gcd_dvd_right a b))

end PracticeEnv6

/- 第 229Q 关 · 三根绳与三盏灯 · 参考解 -/
example :
      ∃ g : Nat, (g=Nat.gcd 24 36) ∧
      ∃ edge : Nat, (edge=Nat.gcd g 54 ∧ edge∣24 ∧ edge∣36 ∧ edge∣54) ∧
      ∃ l : Nat, (l=Nat.lcm 24 36) ∧
      ∃ period : Nat, period=Nat.lcm l 54 ∧ 24∣period ∧ 36∣period ∧ 54∣period := by
  pm_step g : Nat where g=Nat.gcd 24 36 using 12
  pm_step edge : Nat where edge=Nat.gcd g 54 ∧ edge∣24 ∧ edge∣36 ∧ edge∣54 using 6
  pm_step l : Nat where l=Nat.lcm 24 36 using 72
  pm_finish period : Nat where period=Nat.lcm l 54 ∧ 24∣period ∧ 36∣period ∧ 54∣period using 216

namespace PracticeEnv7

theorem PMath.schoolGcdStep (a b : Nat) :
      Nat.gcd a b=Nat.gcd b (a%b) := by
  obtain ⟨da,db⟩ := Nat.gcd_dvd a b
  obtain ⟨eb,er⟩ := Nat.gcd_dvd b (a%b)
  apply Nat.dvd_antisymm
  exact Nat.dvd_gcd db ((Nat.dvd_mod_iff db).mpr da)
  exact Nat.dvd_gcd ((Nat.dvd_mod_iff eb).mp er) eb

theorem PMath.schoolEuclidCorrect (a b : Nat) :
      (PMath.euclidRun a b).1=Nat.gcd a b := by
  induction b using Nat.strongRecOn generalizing a
  rename_i b smaller
  by_cases stop : b=0
  subst b; rw [PMath.euclidStop, Nat.gcd_zero_right]
  have pos := Nat.pos_of_ne_zero stop
  have next := smaller (a%b) (Nat.mod_lt a pos) b
  exact (PMath.euclidNext a b pos).trans (next.trans (PMath.schoolGcdStep a b).symm)

/- 第 229R 关 · 自选两数，让同一台机器求两种答案 · 参考解 -/
example :
      ∃ pair : Nat × Nat, (0<pair.1 ∧ 0<pair.2) ∧
      ∃ trail : List Nat, (trail=(PMath.euclidRun pair.1 pair.2).2) ∧
      ∃ g : Nat, (g=(PMath.euclidRun pair.1 pair.2).1) ∧
      ∃ l : Nat, (l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2) ∧
      ∀ a b : Nat, 0<a → 0<b → 0<(PMath.euclidRun a b).1 ∧
        PMath.GcdAnswer a b (PMath.euclidRun a b).1 ∧ 0<a*b/(PMath.euclidRun a b).1 ∧
        PMath.LcmAnswer a b (a*b/(PMath.euclidRun a b).1) := by
  pm_step pair : Nat × Nat where 0<pair.1 ∧ 0<pair.2 using (252,105)
  pm_step trail : List Nat where trail=(PMath.euclidRun pair.1 pair.2).2 using [42,21,0]
  pm_step g : Nat where g=(PMath.euclidRun pair.1 pair.2).1 using 21
  pm_step l : Nat where l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2 using pair.1*pair.2/g
  intro a b posA posB
  rw [PMath.schoolEuclidCorrect a b]
  refine ⟨Nat.gcd_pos_of_pos_left b posA, ?_⟩
  refine ⟨PMath.gcdCertificate a b, ?_⟩
  exact ⟨Nat.lcm_pos posA posB, PMath.lcmCertificate a b⟩

/- 第 229R 关 · 自选两数，让同一台机器求两种答案 · 备选解 -/
example :
      ∃ pair : Nat × Nat, (0<pair.1 ∧ 0<pair.2) ∧
      ∃ trail : List Nat, (trail=(PMath.euclidRun pair.1 pair.2).2) ∧
      ∃ g : Nat, (g=(PMath.euclidRun pair.1 pair.2).1) ∧
      ∃ l : Nat, (l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2) ∧
      ∀ a b : Nat, 0<a → 0<b → 0<(PMath.euclidRun a b).1 ∧
        PMath.GcdAnswer a b (PMath.euclidRun a b).1 ∧ 0<a*b/(PMath.euclidRun a b).1 ∧
        PMath.LcmAnswer a b (a*b/(PMath.euclidRun a b).1) := by
  pm_step pair : Nat × Nat where 0<pair.1 ∧ 0<pair.2 using (84,60)
  pm_step trail : List Nat where trail=(PMath.euclidRun pair.1 pair.2).2 using [24,12,0]
  pm_step g : Nat where g=(PMath.euclidRun pair.1 pair.2).1 using 12
  pm_step l : Nat where l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2 using pair.1*pair.2/g
  intro a b posA posB
  rw [PMath.schoolEuclidCorrect a b]
  refine ⟨Nat.gcd_pos_of_pos_left b posA, ?_⟩
  refine ⟨PMath.gcdCertificate a b, ?_⟩
  exact ⟨Nat.lcm_pos posA posB, PMath.lcmCertificate a b⟩

/- 第 229R 关 · 自选两数，让同一台机器求两种答案 · 备选解 -/
example :
      ∃ pair : Nat × Nat, (0<pair.1 ∧ 0<pair.2) ∧
      ∃ trail : List Nat, (trail=(PMath.euclidRun pair.1 pair.2).2) ∧
      ∃ g : Nat, (g=(PMath.euclidRun pair.1 pair.2).1) ∧
      ∃ l : Nat, (l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2) ∧
      ∀ a b : Nat, 0<a → 0<b → 0<(PMath.euclidRun a b).1 ∧
        PMath.GcdAnswer a b (PMath.euclidRun a b).1 ∧ 0<a*b/(PMath.euclidRun a b).1 ∧
        PMath.LcmAnswer a b (a*b/(PMath.euclidRun a b).1) := by
  pm_step pair : Nat × Nat where 0<pair.1 ∧ 0<pair.2 using (8,15)
  pm_step trail : List Nat where trail=(PMath.euclidRun pair.1 pair.2).2 using [8,7,1,0]
  pm_step g : Nat where g=(PMath.euclidRun pair.1 pair.2).1 using 1
  pm_step l : Nat where l=Nat.lcm pair.1 pair.2 ∧ g*l=pair.1*pair.2 using pair.1*pair.2/g
  intro a b posA posB
  rw [PMath.schoolEuclidCorrect a b]
  refine ⟨Nat.gcd_pos_of_pos_left b posA, ?_⟩
  refine ⟨PMath.gcdCertificate a b, ?_⟩
  exact ⟨Nat.lcm_pos posA posB, PMath.lcmCertificate a b⟩

end PracticeEnv7

/- 第 230 关 · 分母能否补成十的幂 · 参考解 -/
example :
      ∃ places : Nat, (0<places ∧ 10^places%40=0 ∧ ∀ i : Fin places, 10^i.val%40≠0) ∧
      ∃ top : Nat, 40*top=10^places ∧ (top:Rat)/10^places=1/40 := by
  pm_step places : Nat where 0<places ∧ 10^places%40=0 ∧ ∀ i : Fin places, 10^i.val%40≠0 using 3
  pm_finish top : Nat where 40*top=10^places ∧ (top:Rat)/10^places=1/40 using 10^places/40

/- 第 230A 关 · 从正方形面积倒找边长 · 参考解 -/
example :
      ∃ side : Rat, (0 ≤ side ∧ side^2 = 36) ∧
      ∃ another : Rat, (another ≠ side ∧ another^2 = 36) ∧
      ∃ tick : Nat, (tick^2 < 200 ∧ 200 < (tick+1)^2) ∧
      (∀ a x : Rat, a < 0 → x^2 ≠ a) ∧
      (∀ r x : Rat, 0 ≤ r → x^2 = r^2 → (x=r ∨ x= -r) ∧ (0≤x → x=r)) := by
  pm_step side : Rat where 0 ≤ side ∧ side^2 = 36 using 6
  pm_step another : Rat where another ≠ side ∧ another^2 = 36 using -6
  pm_step tick : Nat where tick^2 < 200 ∧ 200 < (tick+1)^2 using 14
  constructor
  intro a x negative equal; have nonneg := PMath.squareNonneg x; rw [equal] at nonneg; grind
  intro r x principal equal
  have product : (x-r)*(x+r)=0 := by grind
  have options : x=r ∨ x= -r := by rcases Rat.mul_eq_zero.mp product with h | h <;> grind
  refine ⟨options, ?_⟩
  intro sign; rcases options with h | h <;> grind

/- 第 230B 关 · 从分数面积恢复边长 · 参考解 -/
example :
      ∃ side : Rat, (0≤side ∧ side^2=9/16) ∧
      ∃ around : Rat, around=4*side := by
  pm_step side : Rat where 0≤side ∧ side^2=9/16 using 3/4
  pm_finish around : Rat where around=4*side using 3

/- 第 230C 关 · 根号可以跨过加号吗 · 参考解 -/
example :
      ∃ joined : Nat, (joined^2=9+16) ∧
      ∃ oldSum : Nat, oldSum=3+4 ∧ oldSum≠joined := by
  pm_step joined : Nat where joined^2=9+16 using 5
  pm_finish oldSum : Nat where oldSum=3+4 ∧ oldSum≠joined using 7

/- 第 230D 关 · 把根的估计再收紧一位 · 参考解 -/
example :
      ∃ low : Nat, (low^2<20000 ∧ 20000<(low+1)^2) ∧
      ∃ hi : Rat, hi=(low+1:Nat)/(100:Rat) := by
  pm_step low : Nat where low^2<20000 ∧ 20000<(low+1)^2 using 141
  pm_finish hi : Rat where hi=(low+1:Nat)/(100:Rat) using 1.42

/- 第 230E 关 · 三次方为什么保留负号 · 参考解 -/
example :
      ∃ root : Int, (PMath.CubeRootOf (-27) (root:Int)) ∧
      ∃ zero : Int, PMath.CubeRootOf 0 (zero:Int) ∧ root^2=9 := by
  pm_step root : Int where PMath.CubeRootOf (-27) (root:Int) using -3
  pm_finish zero : Int where PMath.CubeRootOf 0 (zero:Int) ∧ root^2=9 using 0

/- 第 230F 关 · 两个非负根相乘 · 参考解 -/
example :
      ∃ r : Rat, (r≥0 ∧ r^2=4/9) ∧
      ∃ s : Rat, (s≥0 ∧ s^2=9/25) ∧
      ∃ product : Rat, product=r*s ∧ product^2=(4/9)*(9/25) := by
  pm_step r : Rat where r≥0 ∧ r^2=4/9 using 2/3
  pm_step s : Rat where s≥0 ∧ s^2=9/25 using 3/5
  pm_finish product : Rat where product=r*s ∧ product^2=(4/9)*(9/25) using 2/5

/- 第 230G 关 · 用近似根检查面积误差 · 参考解 -/
example :
      ∃ area : Rat, (area=(1.4:Rat)^2) ∧
      ∃ error : Rat, area+error=2 := by
  pm_step area : Rat where area=(1.4:Rat)^2 using 1.96
  pm_finish error : Rat where area+error=2 using 0.04

/- 第 230H 关 · 零多项式为什么要排除 · 参考解 -/
example :
      ∃ result : Rat, (result=PMath.evalIntegerPoly [0,0] (7/5:Rat) ∧ ¬PMath.RootEvidence [0,0] (7/5:Rat)) ∧
      ∃ cs : List Int, PMath.RootEvidence cs (7/5:Rat) := by
  pm_step result : Rat where result=PMath.evalIntegerPoly [0,0] (7/5:Rat) ∧ ¬PMath.RootEvidence [0,0] (7/5:Rat) using 0
  pm_finish cs : List Int where PMath.RootEvidence cs (7/5:Rat) using [-7,5]

/- 第 230I 关 · 用整系数方程辨认有理数的和 · 参考解 -/
example :
      ∃ sum : Rat, (sum=0.75-1/6) ∧
      ∃ poly : List Int, PMath.RootEvidence poly sum := by
  pm_step sum : Rat where sum=0.75-1/6 using 7/12
  pm_finish poly : List Int where PMath.RootEvidence poly sum using [-7,12]

/- 第 230J 关 · 循环尾与无理数的区别 · 参考解 -/
example :
      ∃ card : Nat × Nat, (PMath.lowest card (45/99)) ∧
      ∃ cs : List Int, PMath.RootEvidence cs ((card.1:Rat)/card.2) := by
  pm_step card : Nat × Nat where PMath.lowest card (45/99) using (5,11)
  pm_finish cs : List Int where PMath.RootEvidence cs ((card.1:Rat)/card.2) using [-5,11]

/- 第 230K 关 · 正方形同时放大两条边 · 参考解 -/
example (r a : Rat) (positive : 0≤r) (square : r^2=a) :
      0≤3*r ∧ (3*r)^2=9*a := by
  constructor
  exact Rat.mul_nonneg (by decide : (0:Rat)≤3) positive
  rw [←square]; grind

/- 第 230L 关 · 让分母有理的乘法证据 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (r : K) (square : r*r=2) :
      r*(r/2)=1 := by
  have regroup : r*(r/2)=(r*r)/2 := by grind
  rw [regroup,square]; grind

/- 第 231 关 · 平方为二会遇到什么矛盾 · 参考解 -/
example (a b : Nat) (_den : 0<b) (reduced : Nat.Coprime a b) :
      a*a≠2*(b*b) := by
  intro square
  have squaredEven : 2∣a*a := ⟨b*b, square⟩
  have numerator := PMath.evenOfEvenSquare a squaredEven
  obtain ⟨k,hk⟩ := numerator
  have denominator := PMath.evenOfEvenSquare b (PMath.twoSquareOther square hk)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ denominator reduced

/- 第 231A 关 · 用立方验回立方根 · 参考解 -/
example :
      ∃ edge : Nat, (edge^3 = 27) ∧
      ∃ signed : Rat, (signed^3 = -8) ∧
      ∃ piece : Rat, (piece^3 = 1/8) ∧
      ∃ value : Rat, (0 < value ∧ value^3 = 8^2) ∧
      ∀ x y : Rat, x^3=y^3 → x=y := by
  pm_step edge : Nat where edge^3 = 27 using 3
  pm_step signed : Rat where signed^3 = -8 using -2
  pm_step piece : Rat where piece^3 = 1/8 using 1/2
  pm_step value : Rat where 0 < value ∧ value^3 = 8^2 using 4
  intro x y same
  apply Classical.byContradiction; intro different
  have product : (x-y)*(x^2+x*y+y^2)=0 := by grind
  have positive := PMath.cubeFactorPositive x y different
  have difference := (Rat.mul_eq_zero.mp product).resolve_right (Rat.ne_of_gt positive)
  exact different (by grind)

namespace PracticeEnv8

theorem PMath.noFractionSquareTwo (a b : Nat) (_den : 0<b) (reduced : Nat.Coprime a b) :
      a*a≠2*(b*b) := by
  intro square
  have squaredEven : 2∣a*a := ⟨b*b, square⟩
  have numerator := PMath.evenOfEvenSquare a squaredEven
  obtain ⟨k,hk⟩ := numerator
  have denominator := PMath.evenOfEvenSquare b (PMath.twoSquareOther square hk)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ denominator reduced

/- 第 231B 关 · 哪些无理数还是代数数？ · 参考解 -/
example :
      ∃ ratio : Int × Nat, (0<ratio.2 ∧ (ratio.1:Rat)/ratio.2= -0.75) ∧
      ∃ cs : List Int, (cs.length=2 ∧ PMath.RootEvidence cs ((ratio.1:Rat)/ratio.2)) ∧
      ∀ (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0],
        (∀ x : K, PMath.HasRatio x → PMath.Algebraic x) ∧
        (∀ root : K, root*root=2 → PMath.Irrational root ∧ PMath.Algebraic root) ∧
        (∀ t : K, PMath.Transcendental t → PMath.Irrational t) := by
  pm_step ratio : Int × Nat where 0<ratio.2 ∧ (ratio.1:Rat)/ratio.2= -0.75 using (-3,4)
  pm_step cs : List Int where cs.length=2 ∧ PMath.RootEvidence cs ((ratio.1:Rat)/ratio.2) using [3,4]
  intro K field charZero
  have linear (x : K) (r : Rat) (reading : PMath.Represents r x) : PMath.Algebraic x := ⟨[-r.num, r.den], PMath.linearEvidence r reading⟩
  refine ⟨?_, ?_, ?_⟩
  rintro x ⟨r,reading⟩; exact linear x r reading
  intro root square; constructor
  rintro ⟨r,reading⟩
  exact PMath.noFractionSquareTwo r.num.natAbs r.den r.den_pos r.reduced (PMath.clearSquareTwo square r reading)
  exact ⟨[-2,0,1], PMath.squareEvidence square⟩
  intro t known; rintro ⟨r,reading⟩
  exact known (linear t r reading)

end PracticeEnv8

/- 第 231C 关 · 同一根号里移出平方因子 · 参考解 -/
example :
      ∃ square : Nat, (2*square=72) ∧
      ∃ scale : Nat, scale^2=square := by
  pm_step square : Nat where 2*square=72 using 36
  pm_finish scale : Nat where scale^2=square using 6

/- 第 231D 关 · 从小立方块换算长度单位 · 参考解 -/
example :
      ∃ side : Nat, (side^3=8) ∧
      ∃ volume : Nat, volume=(10*side)^3 := by
  pm_step side : Nat where side^3=8 using 2
  pm_finish volume : Nat where volume=(10*side)^3 using 8000

/- 第 231E 关 · 用相邻整数夹住立方根 · 参考解 -/
example :
      ∃ lo : Nat, (lo^3<90 ∧ 90<(lo+1)^3) ∧
      ∃ trial : Rat, trial=(4.5:Rat)^3 ∧ trial>90 := by
  pm_step lo : Nat where lo^3<90 ∧ 90<(lo+1)^3 using 4
  pm_finish trial : Rat where trial=(4.5:Rat)^3 ∧ trial>90 using 91.125

/- 第 231F 关 · 抄长一点就等于圆周率吗 · 参考解 -/
example :
      ∃ a : Nat, ((a:Rat)/10000=3.1416) ∧
      ∃ cs : List Int, PMath.RootEvidence cs (3.1416:Rat) ∧ cs.length=2 := by
  pm_step a : Nat where (a:Rat)/10000=3.1416 using 31416
  pm_finish cs : List Int where PMath.RootEvidence cs (3.1416:Rat) ∧ cs.length=2 using [-31416,10000]

/- 第 231G 关 · 同一个数的方程证据可以不止一条 · 参考解 -/
example :
      ∃ line : List Int, (line.length=2 ∧ PMath.RootEvidence line (2/3:Rat)) ∧
      ∃ curve : List Int, curve.length=3 ∧ curve.getLast?≠some 0 ∧ PMath.RootEvidence curve (2/3:Rat) := by
  pm_step line : List Int where line.length=2 ∧ PMath.RootEvidence line (2/3:Rat) using [-2,3]
  pm_finish curve : List Int where curve.length=3 ∧ curve.getLast?≠some 0 ∧ PMath.RootEvidence curve (2/3:Rat) using [-4,0,9]

/- 第 231G 关 · 同一个数的方程证据可以不止一条 · 备选解 -/
example :
      ∃ line : List Int, (line.length=2 ∧ PMath.RootEvidence line (2/3:Rat)) ∧
      ∃ curve : List Int, curve.length=3 ∧ curve.getLast?≠some 0 ∧ PMath.RootEvidence curve (2/3:Rat) := by
  pm_step line : List Int where line.length=2 ∧ PMath.RootEvidence line (2/3:Rat) using [-4,6]
  pm_finish curve : List Int where curve.length=3 ∧ curve.getLast?≠some 0 ∧ PMath.RootEvidence curve (2/3:Rat) using [0,-2,3]

/- 第 231H 关 · 平方根的方程经过平移会怎样 · 参考解 -/
example :
      ∃ c : Int, (c=(0-1)^2-2) ∧
      ∃ b : Int, 1+b+c=(1-1)^2-2 ∧ b= -2 := by
  pm_step c : Int where c=(0-1)^2-2 using -1
  pm_finish b : Int where 1+b+c=(1-1)^2-2 ∧ b= -2 using -2

/- 第 231I 关 · 平方代入会把次数加倍 · 参考解 -/
example :
      ∃ old : Int, (old=3*(2^2)-12) ∧
      ∃ cs : List Int, cs=[-12,0,3] ∧ PMath.RootEvidence cs (2:Rat) := by
  pm_step old : Int where old=3*(2^2)-12 using 0
  pm_finish cs : List Int where cs=[-12,0,3] ∧ PMath.RootEvidence cs (2:Rat) using [-12,0,3]

/- 第 231J 关 · 有限、循环、无穷不循环 · 参考解 -/
example :
      ∃ k : Nat, (10^k%40=0 ∧ ∀ i : Fin k, 10^i.val%40≠0) ∧
      ∃ period : Nat, PMath.firstReturn 3 1 period := by
  pm_step k : Nat where 10^k%40=0 ∧ ∀ i : Fin k, 10^i.val%40≠0 using 3
  pm_finish period : Nat where PMath.firstReturn 3 1 period using 1

/- 第 231K 关 · 立方根的符号相反时 · 参考解 -/
example (r a : Rat) (h : r^3=a) :
      (-r)^3= -a := by
  have sign : (-r)^(3:Nat) = -(r^(3:Nat) : Rat) := by grind
  rw [sign,h]

/- 第 231L 关 · 有一张非零方程卡就能排除超越性 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] (a : K) (cs : List Int) (witness : PMath.RootEvidence cs a) :
      ¬PMath.Transcendental a := by
  intro none
  exact none ⟨cs,witness⟩

/- 第 231M 关 · 两个等值的点共享方程 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] (x y : K) (same : x=y) (algebraic : PMath.Algebraic x) :
      PMath.Algebraic y := by
  obtain ⟨cs,proof⟩ := algebraic
  exact ⟨cs,same ▸ proof⟩

/- 第 231N 关 · 互为相反数的平方相同，立方何时相同 · 参考解 -/
example (r : Rat) (eq : r^3=(-r)^3) :
      r=0 := by
  have neg : (-r)^(3:Nat) = -(r^(3:Nat) : Rat) := by grind
  have zero : r^(3:Nat)=(0:Rat) := by rw [neg] at eq; grind
  have prod : r*r*r=0 := by grind
  exact (Rat.mul_eq_zero.mp prod).elim (fun h => (Rat.mul_eq_zero.mp h).elim id id) id

/- 第 231O 关 · 平方为二的点平移一格仍有方程 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] (r : K) (square : r*r=2) :
      PMath.Algebraic (r+1) := by
  refine ⟨[-1,-2,1],by decide,?_⟩
  simp only [PMath.evalIntegerPoly,List.foldr]
  grind

/- 第 231P 关 · 超越数为什么不能平方成代数数 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] (t : K) (known : PMath.Transcendental t) :
      PMath.Transcendental (t*t) := by
  rintro ⟨cs,nonzero,atSquare⟩
  apply known; refine ⟨PMath.substituteSquare cs,?_,?_⟩
  rw [PMath.squareSubstitutionKeepsCoefficient]; exact nonzero
  rw [PMath.evalSquareSubstitution]; exact atSquare

/- 第 231Q 关 · 超越数推论能怎样使用 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] (z : K) (known : PMath.Transcendental z) :
      PMath.Irrational z := by
  rintro ⟨r,rep⟩
  have linear := PMath.linearEvidence r rep
  exact known ⟨[-r.num,r.den],linear⟩

/- 第 231R 关 · 把无理数对折到零的另一边 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] (x : K) (irr : PMath.Irrational x) :
      PMath.Irrational (-x) := by
  rintro ⟨r,rep⟩
  apply irr; refine ⟨-r,?_⟩
  have both := PMath.negateReading r rep
  simpa only [show -(-x)=x by grind] using both

namespace PracticeEnv6

/- 第 232 关 · 任何有限素数名单都会漏掉谁 · 参考解 -/
example (ps : List Nat) (good : PMath.primeList ps) :
      ∃ p, PMath.prime p ∧ p∉ps := by
  have big : 1<ps.prod+1 := by have := PMath.factorProductPos good; omega
  obtain ⟨xs, list⟩ := PMath.factorExists (ps.prod+1) big
  obtain ⟨p, prime, divides⟩ := PMath.primeFromFactors big list
  refine ⟨p, prime, ?_⟩; intro old
  have one : p∣1 := (Nat.dvd_add_iff_right (PMath.dividesProductOfMember old)).mpr divides
  have := Nat.eq_one_of_dvd_one one; have := prime.1; omega

end PracticeEnv6

/- 第 232A 关 · 乘积加一不保证素数 · 参考解 -/
example :
      ∃ fresh : Nat, (fresh=2*3*5*7*11*13+1) ∧
      ∃ mate : Nat, 59*mate=fresh ∧ mate>1 := by
  pm_step fresh : Nat where fresh=2*3*5*7*11*13+1 using 30031
  pm_finish mate : Nat where 59*mate=fresh ∧ mate>1 using 509

/- 第 233 关 · 先约分再判小数是否终止 · 参考解 -/
example :
      ∃ fraction : Nat × Nat, (PMath.lowest fraction (3/12)) ∧
      ∃ k : Nat, 10^k%fraction.2=0 ∧ (k=0 ∨ 10^(k-1)%fraction.2≠0) := by
  pm_step fraction : Nat × Nat where PMath.lowest fraction (3/12) using (1,4)
  pm_finish k : Nat where 10^k%fraction.2=0 ∧ (k=0 ∨ 10^(k-1)%fraction.2≠0) using 2

/- 第 234 关 · 验证一组三角形整数边 · 参考解 -/
example :
      ∃ area : Nat, (area=3^2+4^2) ∧
      ∃ side : Nat, 0<side ∧ side^2=area := by
  pm_step area : Nat where area=3^2+4^2 using 25
  pm_finish side : Nat where 0<side ∧ side^2=area using 5

/- 第 234A 关 · 勾股式中的平方单位 · 参考解 -/
example :
      ∃ squares : Nat, (squares=8^2+15^2) ∧
      ∃ long : Nat, 0<long ∧ long^2=squares := by
  pm_step squares : Nat where squares=8^2+15^2 using 289
  pm_finish long : Nat where 0<long ∧ long^2=squares using 17

/- 第 235 关 · 三条边同时缩小 · 参考解 -/
example :
      ∃ scale : Nat, (scale=Nat.gcd (Nat.gcd 9 12) 15) ∧
      ∃ sides : List Nat, sides.map (fun x => scale*x)=[9,12,15] ∧ sides=[9/scale,12/scale,15/scale] := by
  pm_step scale : Nat where scale=Nat.gcd (Nat.gcd 9 12) 15 using 3
  pm_finish sides : List Nat where sides.map (fun x => scale*x)=[9,12,15] ∧ sides=[9/scale,12/scale,15/scale] using [3,4,5]

/- 第 235A 关 · 看着接近直角就能验算吗 · 参考解 -/
example :
      ∃ gap : Nat, (5^2+6^2+gap=8^2) ∧
      ∃ other : Nat, 5^2+12^2+other=13^2 := by
  pm_step gap : Nat where 5^2+6^2+gap=8^2 using 3
  pm_finish other : Nat where 5^2+12^2+other=13^2 using 0

/- 第 235B 关 · 勾股数组能整组放大 · 参考解 -/
example (a b c k : Nat) (h : a^2+b^2=c^2) :
      (k*a)^2+(k*b)^2=(k*c)^2 := by
  have area : (k*a)^2+(k*b)^2=k^2*(a^2+b^2) := by grind
  rw [area,h]; grind

/- 第 236 关 · 用两个参数造勾股数组 · 参考解 -/
example :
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

/- 第 236A 关 · 腿长相同地扩大三倍 · 参考解 -/
example :
      ∃ k : Nat, (13*k=39) ∧
      ∃ product : Nat, product=(5*k)*(12*k) ∧ product=60*k^2 := by
  pm_step k : Nat where 13*k=39 using 3
  pm_finish product : Nat where product=(5*k)*(12*k) ∧ product=60*k^2 using 540

/- 第 237 关 · 用相邻百分位夹住七除以三 · 参考解 -/
example :
      ∃ lo : Nat, (3*lo≤7*100 ∧ 7*100<3*(lo+1)) ∧
      ∃ hi : Rat, hi=(lo+1:Nat)/(100:Rat) ∧ ((lo:Nat):Rat)/100≤7/3 ∧ 7/3<hi := by
  pm_step lo : Nat where 3*lo≤7*100 ∧ 7*100<3*(lo+1) using 233
  pm_finish hi : Rat where hi=(lo+1:Nat)/(100:Rat) ∧ ((lo:Nat):Rat)/100≤7/3 ∧ 7/3<hi using 2.34

/- 第 237A 关 · 用相邻刻度包住长度 · 参考解 -/
example :
      ∃ lo : Nat, (7*lo≤50 ∧ 50<7*(lo+1)) ∧
      ∃ width : Rat, width=((lo+1:Nat):Rat)/10-(lo:Rat)/10 := by
  pm_step lo : Nat where 7*lo≤50 ∧ 50<7*(lo+1) using 7
  pm_finish width : Rat where width=((lo+1:Nat):Rat)/10-(lo:Rat)/10 using 0.1

/- 第 238 关 · 按厘米读米尺 · 参考解 -/
example :
      ∃ millimetres : Nat, ((millimetres:Rat)/1000=1.236) ∧
      ∃ centimetres : Nat, (centimetres=(millimetres+5)/10) ∧
      ∃ metres : Rat, metres=(centimetres:Rat)/100 := by
  pm_step millimetres : Nat where (millimetres:Rat)/1000=1.236 using 1236
  pm_step centimetres : Nat where centimetres=(millimetres+5)/10 using (millimetres+5)/10
  pm_finish metres : Rat where metres=(centimetres:Rat)/100 using 1.24

/- 第 238A 关 · 买多少米布才够用 · 参考解 -/
example :
      ∃ below : Nat, (10*below≤2301 ∧ 2301<10*(below+1)) ∧
      ∃ buy : Nat, 10*buy≥2301 ∧ 10*(buy-1)<2301 := by
  pm_step below : Nat where 10*below≤2301 ∧ 2301<10*(below+1) using 230
  pm_finish buy : Nat where 10*buy≥2301 ∧ 10*(buy-1)<2301 using 231

/- 第 238B 关 · 夹界随刻度细分而继承 · 参考解 -/
example (l x u L U : Rat) (lower : l≤x) (upper : x≤u) (left : L≤l) (right : u≤U) :
      L≤x ∧ x≤U := by
  constructor
  exact Rat.le_trans left lower
  exact Rat.le_trans upper right

/- 第 239 关 · 小数点右边第三栏 · 参考解 -/
example :
      ∃ thousandths : Nat, ((thousandths:Rat)/1000=3.042) ∧
      ∃ digit : Nat, digit=thousandths%10 := by
  pm_step thousandths : Nat where (thousandths:Rat)/1000=3.042 using 3042
  pm_finish digit : Nat where digit=thousandths%10 using 2

/- 第 239A 关 · 数位的零要放到哪里 · 参考解 -/
example :
      ∃ value : Rat, (value=6+2/100+5/1000) ∧
      ∃ tenth : Nat, tenth=(6025/100)%10 := by
  pm_step value : Rat where value=6+2/100+5/1000 using 6.025
  pm_finish tenth : Nat where tenth=(6025/100)%10 using 0

/- 第 240 关 · 小数除法先换共同单位 · 参考解 -/
example :
      ∃ groups : Nat, (6*groups=24 ∧ (groups:Rat)*0.06=0.24) ∧
      ∃ result : Rat, result=groups+0.5 := by
  pm_step groups : Nat where 6*groups=24 ∧ (groups:Rat)*0.06=0.24 using 4
  pm_finish result : Rat where result=groups+0.5 using groups+0.5

/- 第 240A 关 · 移动小数点后商为何不变 · 参考解 -/
example :
      ∃ places : Nat, ((0.12:Rat)*10^places=12) ∧
      ∃ answer : Rat, answer*12=1.44*10^places ∧ answer*0.12=1.44 := by
  pm_step places : Nat where (0.12:Rat)*10^places=12 using 2
  pm_finish answer : Rat where answer*12=1.44*10^places ∧ answer*0.12=1.44 using 12

/- 第 241 关 · 把有限小数约到最简 · 参考解 -/
example :
      ∃ top : Nat, ((top:Rat)/1000=0.125) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((top:Rat)/1000) := by
  pm_step top : Nat where (top:Rat)/1000=0.125 using 125
  pm_finish answer : Nat × Nat where PMath.lowest answer ((top:Rat)/1000) using (1,8)

/- 第 241A 关 · 终止与分母中多出的因子 · 参考解 -/
example :
      ∃ d : Nat, (d*3=30 ∧ PMath.lowest (1,d) (3/30)) ∧
      ∃ e : Nat, PMath.lowest (7,e) (7/30) ∧ e%3=0 := by
  pm_step d : Nat where d*3=30 ∧ PMath.lowest (1,d) (3/30) using 10
  pm_finish e : Nat where PMath.lowest (7,e) (7/30) ∧ e%3=0 using 30

/- 第 242 关 · 百分位也能满十进一 · 参考解 -/
example :
      ∃ hundredths : Nat, ((hundredths:Rat)/100=0.09+0.01) ∧
      ∃ tenths : Nat, 10*tenths=hundredths := by
  pm_step hundredths : Nat where (hundredths:Rat)/100=0.09+0.01 using 10
  pm_finish tenths : Nat where 10*tenths=hundredths using 1

/- 第 243 关 · 中间一个零会改变什么 · 参考解 -/
example :
      ∃ first : Nat, ((first:Rat)/100=0.5) ∧
      ∃ second : Nat, ((second:Rat)/100=0.05) ∧
      ∃ gap : Nat, second+gap=first := by
  pm_step first : Nat where (first:Rat)/100=0.5 using 50
  pm_step second : Nat where (second:Rat)/100=0.05 using 5
  pm_finish gap : Nat where second+gap=first using 45

/- 第 243A 关 · 共同的小数尾能否消去 · 参考解 -/
example (a b t : Rat) (h : a+t=b+t) :
      a=b := by
  have remove := congrArg (fun n : Rat => n-t) h
  simpa only [Rat.add_sub_cancel] using remove

/- 第 244 关 · 小数点右边也能十换一 · 参考解 -/
example (a b u : Rat) :
      (a+1)*(10*u)+b*u=a*(10*u)+(10+b)*u := by
  rw [Rat.add_mul a 1, Rat.one_mul]
  rw [Rat.add_mul 10 b]
  exact Rat.add_assoc _ _ _

/- 第 245 关 · 小数末尾添零为什么不改变值 · 参考解 -/
example (a : Rat) :
      a*(1/10)=(a*10)*(1/100) := by
  have unit : (1/10 : Rat)=10*(1/100) := by decide +kernel
  rw [unit]
  exact (Rat.mul_assoc _ _ _).symm

/- 第 246 关 · 逐位比较两个小数 · 参考解 -/
example :
      ∃ leftMark : Nat, ((leftMark:Rat)/1000=0.099) ∧
      ∃ rightMark : Nat, ((rightMark:Rat)/1000=0.101) ∧
      ∃ larger : Rat, larger=(max leftMark rightMark:Nat)/(1000:Rat) := by
  pm_step leftMark : Nat where (leftMark:Rat)/1000=0.099 using 99
  pm_step rightMark : Nat where (rightMark:Rat)/1000=0.101 using 101
  pm_finish larger : Rat where larger=(max leftMark rightMark:Nat)/(1000:Rat) using (max leftMark rightMark:Nat)/(1000:Rat)

/- 第 246A 关 · 数量级由谁记录 · 参考解 -/
example :
      ∃ big : Nat, ((7.2:Rat)*10^big=720000) ∧
      ∃ small : Nat, (7.2:Rat)*10^small=72000 ∧ small+1=big := by
  pm_step big : Nat where (7.2:Rat)*10^big=720000 using 5
  pm_finish small : Nat where (7.2:Rat)*10^small=72000 ∧ small+1=big using 4

/- 第 246B 关 · 两种单位下的指数 · 参考解 -/
example :
      ∃ power : Int, ((3:Rat)*(10:Rat)^power=0.000003) ∧
      ∃ micro : Rat, micro=0.000003*1000000 := by
  pm_step power : Int where (3:Rat)*(10:Rat)^power=0.000003 using -6
  pm_finish micro : Rat where micro=0.000003*1000000 using 3

/- 第 246C 关 · 科学记数法向右一栏 · 参考解 -/
example (a : Rat) (n : Nat) :
      (a*10^n)*10=a*10^(n+1) := by
  rw [Rat.mul_assoc]
  rw [Rat.pow_succ]

/- 第 247 关 · 用十的幂记录大数 · 参考解 -/
example :
      ∃ mantissa : Rat, (1≤mantissa ∧ mantissa<10 ∧ mantissa*10=45) ∧
      ∃ power : Nat, mantissa*(10:Rat)^power=450000 := by
  pm_step mantissa : Rat where 1≤mantissa ∧ mantissa<10 ∧ mantissa*10=45 using 4.5
  pm_finish power : Nat where mantissa*(10:Rat)^power=450000 using 5

/- 第 247A 关 · 零指数是从哪一格来的 · 参考解 -/
example :
      ∃ origin : Rat, (origin=(3:Rat)^(0:Int) ∧ 3*origin=3) ∧
      ∃ back : Rat, back=(3:Rat)^(-1:Int) ∧ 3*back=origin := by
  pm_step origin : Rat where origin=(3:Rat)^(0:Int) ∧ 3*origin=3 using 1
  pm_finish back : Rat where back=(3:Rat)^(-1:Int) ∧ 3*back=origin using 1/3

/- 第 247B 关 · 负指数与负数的区别 · 参考解 -/
example :
      ∃ reciprocal : Rat, (reciprocal=(2:Rat)^(-4:Int) ∧ reciprocal*16=1) ∧
      ∃ opposite : Int, opposite= -(2^4) ∧ opposite<0 := by
  pm_step reciprocal : Rat where reciprocal=(2:Rat)^(-4:Int) ∧ reciprocal*16=1 using 1/16
  pm_finish opposite : Int where opposite= -(2^4) ∧ opposite<0 using -16

/- 第 247C 关 · 分数指数先还原根 · 参考解 -/
example :
      ∃ root : Rat, (0<root ∧ root^3=27) ∧
      ∃ value : Rat, value=root^2 ∧ value^3=27^2 := by
  pm_step root : Rat where 0<root ∧ root^3=27 using 3
  pm_finish value : Rat where value=root^2 ∧ value^3=27^2 using 9

/- 第 247D 关 · 三倍增长需要几轮 · 参考解 -/
example :
      ∃ ratio : Nat, (2*ratio=162) ∧
      ∃ rounds : Nat, 3^rounds=ratio := by
  pm_step ratio : Nat where 2*ratio=162 using 81
  pm_finish rounds : Nat where 3^rounds=ratio using 4

/- 第 247E 关 · 幂表里遮住哪一个格子 · 参考解 -/
example :
      ∃ power : Nat, (power=5^3) ∧
      ∃ expo : Int, PMath.LogCard 5 power expo 1 := by
  pm_step power : Nat where power=5^3 using 125
  pm_finish expo : Int where PMath.LogCard 5 power expo 1 using 3

/- 第 247F 关 · 底数为一为什么读不出指数 · 参考解 -/
example :
      ∃ same : Nat, (same=1^2) ∧
      ∃ another : Int, another≠2 ∧ (1:Rat)^another=same ∧ ¬PMath.LogCard 1 same another 1 := by
  pm_step same : Nat where same=1^2 using 1
  pm_finish another : Int where another≠2 ∧ (1:Rat)^another=same ∧ ¬PMath.LogCard 1 same another 1 using 0

/- 第 247G 关 · 同一真数可以有不同读数 · 参考解 -/
example :
      ∃ a : Int, (PMath.LogCard 2 16 a 1) ∧
      ∃ b : Int, PMath.LogCard 4 16 b 1 ∧ 2*b=a := by
  pm_step a : Int where PMath.LogCard 2 16 a 1 using 4
  pm_finish b : Int where PMath.LogCard 4 16 b 1 ∧ 2*b=a using 2

/- 第 247H 关 · 合格对数卡自动排除零和一作底 · 参考解 -/
example (b x : Rat) (m : Int) (d : Nat) (card : PMath.LogCard b x m d) :
      b≠0 ∧ b≠1 ∧ 0<x := by
  refine ⟨Rat.ne_of_gt card.basePos, ?_⟩
  exact ⟨card.baseNotOne,card.valuePos⟩

/- 第 247I 关 · 指数表往左一步为什么是除底数 · 参考解 -/
example (b : Rat) (pos : 0<b) (k : Int) :
      b^(k-1)*b=b^k := by
  rw [← Rat.zpow_add_one (Rat.ne_of_gt pos)]
  rw [Int.sub_add_cancel]

/- 第 248 关 · 用负指数记录小数 · 参考解 -/
example :
      ∃ places : Nat, (7.2=(0.00072:Rat)*10^places) ∧
      ∃ power : Int, power= -(places:Int) ∧ (7.2:Rat)*(10:Rat)^power=0.00072 := by
  pm_step places : Nat where 7.2=(0.00072:Rat)*10^places using 4
  pm_finish power : Int where power= -(places:Int) ∧ (7.2:Rat)*(10:Rat)^power=0.00072 using -4

/- 第 248A 关 · 遮住指数，这一格叫对数 · 参考解 -/
example :
      ∃ start : Int, (PMath.LogCard 2 1 start 1 ∧ ¬ PMath.LogCard 1 1 start 1) ∧
      ∃ climb : Int, (PMath.LogCard 2 8 climb 1 ∧ PMath.LogCard 2 (1/8) (-climb) 1) ∧
      ∃ base : Rat, (PMath.LogCard base 8 (-climb) 1 ∧ PMath.LogCard base base 1 1) ∧
      ∃ card : Rat × Rat, (card.1^2=64 ∧ PMath.LogCard 4 card.1 card.2.num card.2.den) ∧
      ∃ lower : Nat, (2^lower < 3 ∧ 3 < 2^(lower+1)) ∧
      ∀ (b x : Rat) (p n : Int) (d t : Nat), PMath.LogCard b x p d → PMath.LogCard b x n t →
        p*(t:Int) = n*(d:Int) := by
  pm_step start : Int where PMath.LogCard 2 1 start 1 ∧ ¬ PMath.LogCard 1 1 start 1 using 0
  pm_step climb : Int where PMath.LogCard 2 8 climb 1 ∧ PMath.LogCard 2 (1/8) (-climb) 1 using 3
  pm_step base : Rat where PMath.LogCard base 8 (-climb) 1 ∧ PMath.LogCard base base 1 1 using 1/2
  pm_step card : Rat × Rat where card.1^2=64 ∧ PMath.LogCard 4 card.1 card.2.num card.2.den using (8,3/2)
  pm_step lower : Nat where 2^lower < 3 ∧ 3 < 2^(lower+1) using 1
  intro b x p n d t first second
  have left := first.refineScale t second.denPos
  have right := second.refineScale d first.denPos
  apply PMath.exponentUnique first.basePos first.baseNotOne
  rw [← left.power, ← right.power, Nat.mul_comm d t]

/- 第 248B 关 · 用指数卡算乘积、商和幂的对数 · 参考解 -/
example :
      ∃ joined : Int, PMath.LogCard 2 (8*4) joined 1 ∧
      ∃ removed : Int, PMath.LogCard 2 (8/4) removed 1 ∧
      ∃ sumColumn : Int, (PMath.LogCard 2 (4+4) sumColumn 1 ∧ sumColumn ≠ 2+2) ∧
      ∀ (b x y : Rat) (m n k : Int) (d e : Nat), PMath.LogCard b x m d → PMath.LogCard b y n e →
        PMath.LogCard b (x*y) (m*e+n*d) (d*e) ∧
        PMath.LogCard b (x/y) (m*e-n*d) (d*e) ∧ PMath.LogCard b (x^k) (m*k) d := by
  pm_step joined : Int where PMath.LogCard 2 (8*4) joined 1 using 3+2
  pm_step removed : Int where PMath.LogCard 2 (8/4) removed 1 using 3-2
  pm_step sumColumn : Int where PMath.LogCard 2 (4+4) sumColumn 1 ∧ sumColumn ≠ 2+2 using 3
  intro b x y m n k d e first second
  have left := first.refineScale e second.denPos
  have right : PMath.LogCard b y (n*d) (d*e) := Nat.mul_comm e d ▸ second.refineScale d first.denPos
  have nz := Rat.ne_of_gt first.basePos
  constructor
  apply left.withValue (Rat.mul_pos first.valuePos second.valuePos)
  rw [PMath.productPower, left.power, right.power, Rat.zpow_add nz]
  constructor
  apply left.withValue (y:=x/y) (Rat.mul_pos first.valuePos (Rat.inv_pos.mpr second.valuePos))
  rw [PMath.quotientPower _ _ second.valuePos, left.power, right.power, Int.sub_eq_add_neg, Rat.zpow_add nz, Rat.zpow_neg, Rat.div_def]
  apply first.withValue (Rat.zpow_pos first.valuePos)
  rw [PMath.swapPowers first.valuePos, first.power, PMath.integerPowerOfPower nz]

/- 第 248C 关 · 底数减半时幂表向哪边走 · 参考解 -/
example :
      ∃ right : Int, (PMath.LogCard (1/2) (1/8) right 1) ∧
      ∃ left : Int, PMath.LogCard (1/2) 4 left 1 := by
  pm_step right : Int where PMath.LogCard (1/2) (1/8) right 1 using 3
  pm_finish left : Int where PMath.LogCard (1/2) 4 left 1 using -2

/- 第 248D 关 · 没有整数列也有对数 · 参考解 -/
example :
      ∃ k : Nat, (3^k<10 ∧ 10<3^(k+1)) ∧
      ∃ top : Nat, top=3^(k+1) := by
  pm_step k : Nat where 3^k<10 ∧ 10<3^(k+1) using 2
  pm_finish top : Nat where top=3^(k+1) using 27

/- 第 248E 关 · 分数底数与分数对数同时出现 · 参考解 -/
example :
      ∃ p : Int, (PMath.LogCard (1/4) (1/2) p 2) ∧
      ∃ n : Int, PMath.LogCard (1/4) 2 n 2 := by
  pm_step p : Int where PMath.LogCard (1/4) (1/2) p 2 using 1
  pm_finish n : Int where PMath.LogCard (1/4) 2 n 2 using -1

/- 第 248F 关 · 用二的表翻译八的表 · 参考解 -/
example :
      ∃ baseTwo : Int, (PMath.LogCard 2 64 baseTwo 1) ∧
      ∃ baseEight : Int, PMath.LogCard 8 64 baseEight 1 ∧ 3*baseEight=baseTwo := by
  pm_step baseTwo : Int where PMath.LogCard 2 64 baseTwo 1 using 6
  pm_finish baseEight : Int where PMath.LogCard 8 64 baseEight 1 ∧ 3*baseEight=baseTwo using 2

/- 第 248G 关 · 同底条件不可丢 · 参考解 -/
example :
      ∃ first : Int, (PMath.LogCard 2 8 first 1) ∧
      ∃ second : Int, PMath.LogCard 4 16 second 1 ∧ ¬PMath.LogCard 2 (8*16) (first+second) 1 := by
  pm_step first : Int where PMath.LogCard 2 8 first 1 using 3
  pm_finish second : Int where PMath.LogCard 4 16 second 1 ∧ ¬PMath.LogCard 2 (8*16) (first+second) 1 using 2

/- 第 248H 关 · 对数的零与零的对数 · 参考解 -/
example :
      ∃ origin : Int, (PMath.LogCard 5 1 origin 1) ∧
      ∃ x : Rat, x=(5:Rat)^origin ∧ x>0 ∧ ¬PMath.LogCard 5 0 origin 1 := by
  pm_step origin : Int where PMath.LogCard 5 1 origin 1 using 0
  pm_finish x : Rat where x=(5:Rat)^origin ∧ x>0 ∧ ¬PMath.LogCard 5 0 origin 1 using 1

/- 第 248I 关 · 响铃的倍率与时间 · 参考解 -/
example :
      ∃ n : Nat, (6*2^n=96) ∧
      ∃ minutes : Nat, minutes=3*n := by
  pm_step n : Nat where 6*2^n=96 using 4
  pm_finish minutes : Nat where minutes=3*n using 12

/- 第 248J 关 · 指数牌出现负号时乘积仍可核对 · 参考解 -/
example :
      ∃ a : Int, (PMath.LogCard 2 (1/4) a 1) ∧
      ∃ b : Int, PMath.LogCard 2 8 b 1 ∧ PMath.LogCard 2 2 (a+b) 1 := by
  pm_step a : Int where PMath.LogCard 2 (1/4) a 1 using -2
  pm_finish b : Int where PMath.LogCard 2 8 b 1 ∧ PMath.LogCard 2 2 (a+b) 1 using 3

/- 第 248K 关 · 同一对数的分数牌可以扩分 · 参考解 -/
example (b x : Rat) (m : Int) (d : Nat) (h : PMath.LogCard b x m d) :
      PMath.LogCard b x (m*2) (d*2) := by
  have positive : 0<(2:Nat) := by decide
  exact h.refineScale 2 positive

/- 第 248L 关 · 幂表的起点与第一格适用于每个合法底 · 参考解 -/
example (b : Rat) (pos : 0<b) (notOne : b≠1) :
      PMath.LogCard b 1 0 1 ∧ PMath.LogCard b b 1 1 := by
  constructor
  exact ⟨pos,notOne,by decide,by decide,by simp [Rat.zpow_zero,Rat.pow_one]⟩
  exact ⟨pos,notOne,pos,by decide,by simp [Rat.pow_one,Rat.zpow_one]⟩

/- 第 248M 关 · 幂表的负指数卡对应倒数 · 参考解 -/
example (b x : Rat) (m : Int) (reading : x=b^m) :
      x⁻¹=b^(-m) := by
  rw [reading]
  exact (Rat.zpow_neg b m).symm

/- 第 248N 关 · 底数在零和一之间的下一格 · 参考解 -/
example (b : Rat) (low : 0<b) (high : b<1) (k : Int) :
      b^(k+1)<b^k := by
  have pos : 0<b^k := Rat.zpow_pos low
  have step := Rat.mul_lt_mul_of_pos_left high pos
  simpa only [Rat.zpow_add_one (Rat.ne_of_gt low),Rat.mul_one] using step

/- 第 249 关 · 重复余数会怎样 · 参考解 -/
example :
      ∃ digit : Nat, (10/3=digit) ∧
      ∃ rest : Nat, 10=3*digit+rest ∧ rest<3 ∧ rest=1%3 := by
  pm_step digit : Nat where 10/3=digit using 3
  pm_finish rest : Nat where 10=3*digit+rest ∧ rest<3 ∧ rest=1%3 using 1

/- 第 249A 关 · 余数是下一轮需要的信息 · 参考解 -/
example :
      ∃ r : Nat, (10=8+r ∧ r<8) ∧
      ∃ digit : Nat, digit=(10*r)/8 := by
  pm_step r : Nat where 10=8+r ∧ r<8 using 2
  pm_finish digit : Nat where digit=(10*r)/8 using 2

/- 第 249B 关 · 初始余数为零就会一直写零 · 参考解 -/
example (d k : Nat) :
      PMath.remainderAt d 0 k=0 := by
  unfold PMath.remainderAt
  simp

/- 第 250 关 · 截断时保留哪些位 · 参考解 -/
example :
      ∃ firstDigits : List Nat, (firstDigits=([1,2,3,4,5,6]:List Nat).take 3) ∧
      ∃ result : Rat, result=(PMath.readIn 10 firstDigits:Rat)/10^firstDigits.length := by
  pm_step firstDigits : List Nat where firstDigits=([1,2,3,4,5,6]:List Nat).take 3 using [1,2,3]
  pm_finish result : Rat where result=(PMath.readIn 10 firstDigits:Rat)/10^firstDigits.length using 0.123

/- 第 251 关 · 从余数确定最短循环节 · 参考解 -/
example :
      ∃ first : Nat, (first=PMath.remainderAt 7 1 1) ∧
      ∃ period : Nat, (PMath.firstReturn 7 1 period ∧ PMath.remainderAt 7 1 1=first) ∧
      (∀ r s : Nat, r=s → ∀ k : Nat, PMath.remainderAt 7 r k=PMath.remainderAt 7 s k) := by
  pm_step first : Nat where first=PMath.remainderAt 7 1 1 using 3
  pm_step period : Nat where PMath.firstReturn 7 1 period ∧ PMath.remainderAt 7 1 1=first using 6
  intro r s same k
  rw [same]

/- 第 251A 关 · 只重复后半段 · 参考解 -/
example :
      ∃ r : Nat, (50=8*6+r ∧ r<6) ∧
      ∃ d : Nat, 10*r=6*d+r := by
  pm_step r : Nat where 50=8*6+r ∧ r<6 using 2
  pm_finish d : Nat where 10*r=6*d+r using 3

/- 第 252 关 · 跳过不循环的开头 · 参考解 -/
example :
      ∃ start : Nat, (10=6*1+start ∧ start<6) ∧
      ∃ digit : Nat, 10*start=6*digit+start ∧ digit<10 := by
  pm_step start : Nat where 10=6*1+start ∧ start<6 using 4
  pm_finish digit : Nat where 10*start=6*digit+start ∧ digit<10 using (10*start)/6

/- 第 252A 关 · 两个循环块不一样长 · 参考解 -/
example :
      ∃ least : Nat, (PMath.firstReturn 33 4 least) ∧
      ∃ later : Nat, later=2*least ∧ PMath.remainderAt 33 4 later=4 := by
  pm_step least : Nat where PMath.firstReturn 33 4 least using 2
  pm_finish later : Nat where later=2*least ∧ PMath.remainderAt 33 4 later=4 using 4

/- 第 252B 关 · 分数长除时同一状态产生相同下一位 · 参考解 -/
example (d r s : Nat) (same : r=s) :
      10*r/d=10*s/d ∧ (10*r)%d=(10*s)%d := by
  constructor
  exact congrArg (fun n : Nat => 10*n/d) same
  exact congrArg (fun n : Nat => (10*n)%d) same

/- 第 253 关 · 写下下一位并保留余数 · 参考解 -/
example (d r : Nat) (positive : 0<d) (bounded : r<d) :
      ∃ digit rem : Nat, digit<10 ∧ rem<d ∧ 10*r=d*digit+rem := by
  refine ⟨(10*r)/d, ?_⟩
  refine ⟨(10*r)%d, ?_, Nat.mod_lt _ positive, ?_⟩
  apply (Nat.div_lt_iff_lt_mul positive).2; omega
  rw [Nat.add_comm (d*_)] ; exact (Nat.mod_add_div _ _).symm

/- 第 254 关 · 用十的幂检查最简分母 · 参考解 -/
example :
      ∃ den : Nat, ((den=6 ∨ den=8 ∨ den=9) ∧ 10^3%den=0) ∧
      ∃ fraction : Nat × Nat, (PMath.lowest fraction ((1:Rat)/den)) ∧
      (∀ k : Nat, ¬6∣10^k ∧ ¬9∣10^k) := by
  pm_step den : Nat where (den=6 ∨ den=8 ∨ den=9) ∧ 10^3%den=0 using 8
  pm_step fraction : Nat × Nat where PMath.lowest fraction ((1:Rat)/den) using (1,8)
  intro k
  have noThree : ¬3∣10^k := fun h => (by have := Nat.mod_eq_zero_of_dvd h; have := PMath.powTenModThree k; omega)
  constructor
  exact fun six => noThree (Nat.dvd_trans (by decide : 3∣6) six)
  exact fun nine => noThree (Nat.dvd_trans (by decide : 3∣9) nine)

/- 第 254A 关 · 分母为二与五的乘积 · 参考解 -/
example :
      ∃ k : Nat, (10^k%80=0 ∧ ∀ i : Fin k, 10^i.val%80≠0) ∧
      ∃ n : Nat, 80*n=3*10^k := by
  pm_step k : Nat where 10^k%80=0 ∧ ∀ i : Fin k, 10^i.val%80≠0 using 4
  pm_finish n : Nat where 80*n=3*10^k using 375

/- 第 254B 关 · 终止以后还能写更多位 · 参考解 -/
example (d k : Nat) (h : d∣10^k) :
      d∣10^(k+1) := by
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_right_of_dvd h 10

/- 第 255 关 · 把一百二十五补到一千 · 参考解 -/
example :
      ∃ scale : Nat, (125*scale=1000) ∧
      ∃ top : Nat, (top=7*scale ∧ (top:Rat)/1000=7/125) ∧
      (∀ a b m k : Nat, Nat.Coprime b a → a*(10^k)=b*m → b∣10^k) := by
  pm_step scale : Nat where 125*scale=1000 using 8
  pm_step top : Nat where top=7*scale ∧ (top:Rat)/1000=7/125 using 7*scale
  intro a b m k reduced same
  have divides : b∣a*(10^k) := ⟨m,same⟩
  exact reduced.dvd_of_dvd_mul_left divides

/- 第 255A 关 · 让分母由十的幂倍增 · 参考解 -/
example :
      ∃ hundred : Nat, (20*hundred=7*100) ∧
      ∃ thousand : Nat, 20*thousand=7*1000 ∧ thousand=10*hundred := by
  pm_step hundred : Nat where 20*hundred=7*100 using 35
  pm_finish thousand : Nat where 20*thousand=7*1000 ∧ thousand=10*hundred using 350

/- 第 256 关 · 非零余数有多少种 · 参考解 -/
example :
      ∃ last : Nat, (last+1=7) ∧
      ∃ number : Nat, (number=((List.range 7).filter (fun r => r≠0)).length ∧ number=last) ∧
      (∀ (d : Nat) (rows : List Nat), 0<d → rows.length=d → (∀ r ∈ rows, 0<r ∧ r<d) → ¬rows.Nodup) := by
  pm_step last : Nat where last+1=7 using 6
  pm_step number : Nat where number=((List.range 7).filter (fun r => r≠0)).length ∧ number=last using 6
  intro d rows pos visits bound distinct
  have inside : rows ⊆ List.range' 1 (d-1) := fun r hr => List.mem_range'_1.mpr (by have := bound r hr; omega)
  have capacity := distinct.length_le_of_subset inside
  simp only [List.length_range'] at capacity; omega

/- 第 257 关 · 对齐两个循环尾 · 参考解 -/
example :
      ∃ shift : Nat, (shift=10^([2,7]:List Nat).length) ∧
      ∃ factor : Nat, (factor+1=shift) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((27:Rat)/factor) ∧ (100*answer.1)/answer.2=27 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 2 := by
  pm_step shift : Nat where shift=10^([2,7]:List Nat).length using 100
  pm_step factor : Nat where factor+1=shift using shift-1
  pm_finish answer : Nat × Nat where PMath.lowest answer ((27:Rat)/factor) ∧ (100*answer.1)/answer.2=27 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 2 using (3,11)

/- 第 257A 关 · 循环节开头也可能为零 · 参考解 -/
example :
      ∃ coefficient : Nat, (coefficient=10^2-1) ∧
      ∃ fraction : Nat × Nat, PMath.lowest fraction (9/(coefficient:Rat)) := by
  pm_step coefficient : Nat where coefficient=10^2-1 using 99
  pm_finish fraction : Nat × Nat where PMath.lowest fraction (9/(coefficient:Rat)) using (1,11)

/- 第 258 关 · 先移过不循环的一位 · 参考解 -/
example :
      ∃ firstShift : Nat, (firstShift=10^1) ∧
      ∃ factor : Nat, (factor=10*firstShift-firstShift) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((16-1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ (10*((10*answer.1)%answer.2))/answer.2=6 ∧ PMath.firstReturn answer.2 ((10*answer.1)%answer.2) 1 := by
  pm_step firstShift : Nat where firstShift=10^1 using 10
  pm_step factor : Nat where factor=10*firstShift-firstShift using 10*firstShift-firstShift
  pm_finish answer : Nat × Nat where PMath.lowest answer ((16-1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ (10*((10*answer.1)%answer.2))/answer.2=6 ∧ PMath.firstReturn answer.2 ((10*answer.1)%answer.2) 1 using (1,6)

/- 第 258A 关 · 有限前缀能判定循环吗 · 参考解 -/
example :
      ∃ a : Nat, ((a:Rat)/100000=0.1234) ∧
      ∃ b : Nat, (b:Rat)/100000=0.12345 ∧ b/100=a/100 ∧ b≠a := by
  pm_step a : Nat where (a:Rat)/100000=0.1234 using 12340
  pm_finish b : Nat where (b:Rat)/100000=0.12345 ∧ b/100=a/100 ∧ b≠a using 12345

/- 第 259 关 · 给无限循环找到有理数 · 参考解 -/
example :
      ∃ factor : Nat, (factor+1=10^1) ∧
      ∃ answer : Nat × Nat, PMath.lowest answer ((1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 1 := by
  pm_step factor : Nat where factor+1=10^1 using 9
  pm_finish answer : Nat × Nat where PMath.lowest answer ((1:Rat)/factor) ∧ (10*answer.1)/answer.2=1 ∧ PMath.firstReturn answer.2 (answer.1%answer.2) 1 using (1,9)

/- 第 259A 关 · 同一循环节可读两遍 · 参考解 -/
example (x p : Rat) (two : 99*x=p) :
      9999*x=101*p := by
  have reg : 9999*x=101*(99*x) := by grind
  rw [reg,two]

/- 第 259B 关 · 零点循环九到底落在哪里 · 参考解 -/
example (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (x : K) (aligned : 10*x=9+x) :
      x=1 := by
  have cancel : 9*x=9 := by grind
  have scaled : 9*x=9*(1:K) := by grind
  grind

/- 第 260 关 · 循环尾为何能消去 · 参考解 -/
example (x t : Rat) (big : 100*x=27+t) (small : x=t) :
      100*x-x=27 := by
  rw [big]
  rw [small]
  exact Rat.add_sub_cancel
