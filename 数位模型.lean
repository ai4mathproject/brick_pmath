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
