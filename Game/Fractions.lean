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
