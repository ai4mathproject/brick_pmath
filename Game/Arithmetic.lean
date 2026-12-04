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
