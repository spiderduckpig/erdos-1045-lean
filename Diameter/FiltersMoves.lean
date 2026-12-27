module

public import Diameter.Filters

@[expose] public section

namespace Erdos1045.Filters

theorem bound_of_bits {x m : ℕ} (h : ∀ i, m ≤ i → x.testBit i = false) :
    x < 2 ^ m := by
  refine Nat.lt_of_testBit m (h m le_rfl) (by simp) ?_
  intro j hj
  rw [h j hj.le, Nat.testBit_two_pow_of_ne hj.ne]

theorem bit_above {x m i : ℕ} (hx : x < 2 ^ m) (hi : m ≤ i) : x.testBit i = false :=
  Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))

theorem bit_toggle (x i j : ℕ) :
    (x ^^^ 2 ^ i).testBit j = if j = i then !(x.testBit j) else x.testBit j := by
  rw [Nat.testBit_xor]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Nat.testBit_two_pow_of_ne (Ne.symm h)]

theorem bound_toggle {m x i : ℕ} (hx : x < 2 ^ m) (hi : i < m) :
    (x ^^^ 2 ^ i) < 2 ^ m := by
  apply bound_of_bits
  intro j hj
  rw [bit_toggle, ite_eq_right (hi.trans_le hj).ne', bit_above hx hj]

theorem Flip.bound {m x y : ℕ} (h : Flip m x y) (hx : x < 2 ^ m) : y < 2 ^ m := by
  cases h with
  | one _ hi => exact bound_toggle hx hi
  | two _ _ hi hj _ => exact bound_toggle (bound_toggle hx hi) hj

theorem bit_turn (m x i : ℕ) :
    (turn m x).testBit i =
      if i = m - 1 ∧ x.testBit 0 = false then !(x.testBit (i + 1))
      else x.testBit (i + 1) := by
  unfold turn
  cases x.testBit 0 with
  | false =>
    rw [ite_eq_right (by decide : ¬(false = true)), bit_toggle, Nat.testBit_shiftRight]
    simp [Nat.add_comm]
  | true => simp [Nat.testBit_shiftRight, Nat.add_comm]

theorem bound_turn {m x : ℕ} (hm : 0 < m) (hx : x < 2 ^ m) :
    turn m x < 2 ^ m := by
  apply bound_of_bits
  intro i hi
  rw [bit_turn, ite_eq_right (by omega : ¬(i = m - 1 ∧ x.testBit 0 = false)),
    bit_above hx (by omega)]

theorem bit_mirror (m x i : ℕ) :
    (mirror m x).testBit i = if i < m then x.testBit (m - 1 - i) else false := by
  induction m generalizing i with
  | zero => simp [mirror]
  | succ m ih =>
    cases i with
    | zero => simp [mirror]
    | succ i =>
      rw [mirror, Nat.testBit_bit_succ, ih,
        show m.succ - 1 - i.succ = m - 1 - i by omega]
      simp only [Nat.succ_lt_succ_iff]

theorem bound_mirror (m x : ℕ) : mirror m x < 2 ^ m := by
  apply bound_of_bits
  intro i hi
  rw [bit_mirror, ite_eq_right (not_lt_of_ge hi)]

theorem Orbit.bound {m x y : ℕ} (h : Orbit m x y) (hm : 0 < m) (hx : x < 2 ^ m) :
    y < 2 ^ m := by
  induction h with
  | refl => exact hx
  | turn _ ih => exact bound_turn hm ih
  | mirror => exact bound_mirror _ _

def prev (m i : ℕ) := if i = 0 then m - 1 else i - 1

theorem prev_lt {m i : ℕ} (hi : i < m) : prev m i < m := by
  unfold prev
  split <;> omega

theorem Short.prev {m i j : ℕ} (h : Short m i j) (hi : i < m) (hj : j < m) :
    Short m (Filters.prev m i) (Filters.prev m j) := by
  unfold Short at *
  unfold Filters.prev
  split_ifs <;> omega

theorem Short.mirror {m i j : ℕ} (h : Short m i j) (hi : i < m) (hj : j < m) :
    Short m (m - 1 - j) (m - 1 - i) := by
  unfold Short at *
  omega

theorem turn_toggle (m x i : ℕ) :
    turn m (x ^^^ 2 ^ i) = (turn m x ^^^ 2 ^ prev m i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_toggle, bit_turn, bit_turn, bit_toggle, bit_toggle]
  by_cases hi : i = 0
  · subst i
    cases h : x.testBit 0 <;> by_cases hj : j = m - 1 <;> simp [prev, hj]
  · have he : j + 1 = i ↔ j = prev m i := by
      unfold prev
      rw [ite_eq_right hi]
      omega
    rw [ite_eq_right (Ne.symm hi), if_congr he rfl rfl]
    split_ifs <;> simp_all

theorem mirror_toggle {m i : ℕ} (hi : i < m) (x : ℕ) :
    mirror m (x ^^^ 2 ^ i) = (mirror m x ^^^ 2 ^ (m - 1 - i)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_toggle, bit_mirror, bit_mirror, bit_toggle]
  by_cases hj : j < m
  · rw [ite_eq_left hj, ite_eq_left hj]
    have he : m - 1 - j = i ↔ j = m - 1 - i := by omega
    simp only [he]
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right (by omega : j ≠ m - 1 - i)]

theorem Flip.turn {m x y : ℕ} (h : Flip m x y) :
    Flip m (Filters.turn m x) (Filters.turn m y) := by
  cases h with
  | one i hi =>
    rw [turn_toggle]
    exact .one _ (prev_lt hi)
  | two i j hi hj h =>
    rw [turn_toggle, turn_toggle]
    exact .two _ _ (prev_lt hi) (prev_lt hj) (h.prev hi hj)

theorem Flip.mirror {m x y : ℕ} (h : Flip m x y) :
    Flip m (Filters.mirror m x) (Filters.mirror m y) := by
  cases h with
  | one i hi =>
    rw [mirror_toggle hi]
    exact .one _ (by omega)
  | two i j hi hj h =>
    rw [mirror_toggle hj, mirror_toggle hi, Nat.xor_assoc, Nat.xor_comm (2 ^ (m - 1 - i)),
      ← Nat.xor_assoc]
    exact .two _ _ (by omega) (by omega) (h.mirror hi hj)

/-- Any witness taking a word to a representative also takes a neighbor
to a neighbor of that representative, including pairs straddling the cut. -/
theorem Orbit.transport {m x y r : ℕ} (g : Orbit m y r) (h : Flip m y x) :
    ∃ s, Flip m r s ∧ Orbit m x s := by
  induction g with
  | refl => exact ⟨x, h, .refl⟩
  | turn _ ih =>
    obtain ⟨s, hs, gs⟩ := ih
    exact ⟨_, hs.turn, gs.turn⟩
  | mirror _ ih =>
    obtain ⟨s, hs, gs⟩ := ih
    exact ⟨_, hs.mirror, gs.mirror⟩

def Invariant {α : Type*} (m : ℕ) (f : ℕ → α) : Prop :=
  ∀ x < 2 ^ m, f (turn m x) = f x ∧ f (mirror m x) = f x

theorem Orbit.invariant {α : Type*} {m x y : ℕ} {f : ℕ → α} (h : Orbit m x y)
    (hm : 0 < m) (hx : x < 2 ^ m) (hf : Invariant m f) : f y = f x := by
  induction h with
  | refl => rfl
  | turn g ih => exact (hf _ (g.bound hm hx)).1.trans ih
  | mirror g ih => exact (hf _ (g.bound hm hx)).2.trans ih

/-- The masks for all perturbations at a word. The number of two-slot
distances tested per slot is exactly floor((m−1)/12). -/
def masks (m : ℕ) : List ℕ :=
  (List.range m).flatMap fun i =>
    2 ^ i :: (List.range ((m - 1) / 12)).map fun d =>
      2 ^ i ^^^ 2 ^ ((i + (d + 1)) % m)

theorem Short.distance {m i j : ℕ} (h : Short m i j) (hi : i < m) (hj : j < m) :
    ∃ d < (m - 1) / 12, (i + (d + 1)) % m = j := by
  rcases h with ⟨hij, hd⟩ | ⟨hij, hd⟩
  · refine ⟨j - i - 1, by omega, ?_⟩
    rw [show i + (j - i - 1 + 1) = j by omega, Nat.mod_eq_of_lt hj]
  · refine ⟨m + j - i - 1, by omega, ?_⟩
    rw [show i + (m + j - i - 1 + 1) = m + j by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hj]

theorem Flip.mask {m x y : ℕ} (h : Flip m x y) : ∃ t ∈ masks m, y = x ^^^ t := by
  cases h with
  | one i hi =>
    refine ⟨2 ^ i, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩, rfl⟩
    exact List.mem_cons_self
  | two i j hi hj h =>
    obtain ⟨d, hd, rfl⟩ := h.distance hi hj
    refine ⟨_, ?_, Nat.xor_assoc _ _ _⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))⟩

/-- Only outgoing edges of the supplied representatives are inspected. -/
def boundaryCheck (m : ℕ) (reps : List ℕ) (test : ℕ → Bool) : Bool :=
  reps.all fun r => (masks m).all fun t => test (r ^^^ t)

theorem boundaryCheck_sound {m : ℕ} {reps : List ℕ} {loss : ℕ → ℝ} {L : ℝ}
    (hm : 0 < m) (hinv : Invariant m loss)
    (improve : ∀ x < 2 ^ m, loss x < L → Covered m reps x ∨
      ∃ y < 2 ^ m, Flip m x y ∧ loss y < loss x)
    {test : ℕ → Bool} (sound : ∀ x, test x = true → loss x < L → Covered m reps x)
    (checked : boundaryCheck m reps test = true)
    (x : ℕ) (hx : x < 2 ^ m) (hL : loss x < L) : Covered m reps x := by
  refine cover_of_improvement ?_ improve ?_ x hx hL
  · intro a b r ha hab hbr
    obtain ⟨s, hrs, has⟩ := hbr.transport hab
    exact ⟨s, hrs, has, has.invariant hm ha hinv⟩
  · intro r hr s hrs hLs
    obtain ⟨t, ht, rfl⟩ := hrs.mask
    exact sound _ (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) t ht) hLs

end Erdos1045.Filters
