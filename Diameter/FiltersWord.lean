module

public import Diameter.FiltersMoves
public import Diameter.BoxCycle

@[expose] public section

namespace Erdos1045.Filters

open Word Box
open scoped Fin.NatCast

/-- Interpret a half-word as the full crossing signs, with true for plus. -/
def word (m x : ℕ) := Word.extend m (fun j => !(x.testBit j))

theorem word_sign {m x : ℕ} (i : Fin (2 * m)) :
    word m x i = sign m x i.val := by
  simp [word, Word.extend, sign]

theorem word_low {m x : ℕ} {i : Fin (2 * m)} (hi : i.val < m) :
    word m x i = !(x.testBit i.val) := by
  simp [word, Word.extend, hi]

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => Nat.bit (f 0) (pack k (fun i => f (i + 1)))

theorem pack_bit (m i : ℕ) (f : ℕ → Bool) :
    (pack m f).testBit i = if i < m then f i else false := by
  induction m generalizing f i with
  | zero => simp [pack]
  | succ m ih =>
    cases i with
    | zero => simp [pack]
    | succ i => simp only [pack, Nat.testBit_bit_succ, ih, Nat.succ_lt_succ_iff]

theorem pack_bound (m : ℕ) (f : ℕ → Bool) : pack m f < 2 ^ m := by
  apply bound_of_bits
  intro i hi
  simp [pack_bit, not_lt_of_ge hi]

def balancedCode (m : ℕ) : ℕ := (2 ^ (m - 2 * width m) - 1) <<< width m

theorem bit_balancedCode (m i : ℕ) :
    (balancedCode m).testBit i = decide (width m ≤ i ∧ i < width m + (m - 2 * width m)) := by
  rw [balancedCode, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Word.sign_eq_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem balancedCode_bound (m : ℕ) : balancedCode m < 2 ^ m := by
  apply bound_of_bits
  intro i hi
  rw [bit_balancedCode, decide_eq_false_iff_not]
  unfold width
  omega

variable {m : ℕ} [NeZero m]

theorem anti_word (m x : ℕ) [NeZero m] : Anti (word m x) :=
  anti_extend m _

theorem word_balancedCode (m : ℕ) [NeZero m] :
    word m (balancedCode m) = canonical m := by
  refine (anti_word m _).ext (anti_canonical m) ?_
  intro i hi
  rw [word_low hi, bit_balancedCode, Word.sign_flip_iff, canonical_true]
  simp only [decide_eq_true_eq]
  unfold width
  omega

theorem word_surjective {s : Fin (2 * m) → Bool} (hs : Anti s) :
    ∃ x < 2 ^ m, word m x = s := by
  let f := fun j : ℕ => !(s (j : Fin (2 * m)))
  refine ⟨pack m f, pack_bound m f, (anti_word m _).ext hs ?_⟩
  intro i hi
  have he : (i.val : Fin (2 * m)) = i :=
    Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt])
  rw [word_low hi, pack_bit, ite_eq_left hi]
  simp [f, he]

omit [NeZero m] in
theorem word_injective {x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : word m x = word m y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · let j : Fin (2 * m) := ⟨i, by omega⟩
    have he := congrFun h j
    rw [word_low (i := j) hi, word_low (i := j) hi] at he
    simpa only [Bool.not_not] using congrArg Bool.not he
  · rw [bit_above hx (le_of_not_gt hi), bit_above hy (le_of_not_gt hi)]

theorem word_turn {x : ℕ} (hx : x < 2 ^ m) :
    word m (turn m x) = fun i => word m x (i + 1) := by
  refine (anti_word m _).ext ((anti_word m x).shift 1) ?_
  intro i hi
  have hone : (1 : Fin (2 * m)).val = 1 := by
    rw [← Nat.cast_one, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
  have he : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add_eq_ite, hone]
    split <;> omega
  change word m (turn m x) i = word m x (i + 1)
  rw [word_low hi, bit_turn, word_sign, he, sign]
  by_cases h : i.val + 1 < m
  · simp [h, show i.val ≠ m - 1 by omega]
  · have h' : i.val + 1 = m := by omega
    rw [ite_eq_right h, h', Nat.testBit_lt_two_pow hx, Nat.sub_self]
    cases x.testBit 0 <;> simp [show i.val = m - 1 by omega]

omit [NeZero m] in
theorem word_mirror (x : ℕ) (i : Fin (2 * m)) :
    word m (mirror m x) i = !(word m x i.rev) := by
  rw [word_sign, word_sign, Fin.val_rev]
  unfold sign
  by_cases h : i.val < m
  · rw [ite_eq_left h, bit_mirror, ite_eq_left h, ite_eq_right (by omega),
      show 2 * m - (i.val + 1) - m = m - 1 - i.val by omega]
  · rw [ite_eq_right h, bit_mirror, ite_eq_left (by omega), ite_eq_left (by omega),
      show 2 * m - (i.val + 1) = m - 1 - (i.val - m) by omega, Bool.not_not]

def turns (m x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => turn m (turns m x k)

omit [NeZero m] in
theorem orbit_turns (m x k : ℕ) : Orbit m x (turns m x k) := by
  induction k with
  | zero => exact .refl
  | succ _ ih => exact ih.turn

theorem word_turns {x : ℕ} (hx : x < 2 ^ m) (k : ℕ) (i : Fin (2 * m)) :
    word m (turns m x k) i = word m x (i + (k : Fin (2 * m))) := by
  induction k generalizing i with
  | zero => simp [turns]
  | succ k ih =>
    rw [turns, word_turn ((orbit_turns m x k).bound (NeZero.pos m) hx)]
    simp only [ih, Nat.cast_succ, add_assoc, add_comm (1 : Fin (2 * m))]

theorem orbit_balanced {x : ℕ} (hx : x < 2 ^ m) (h : Balanced (word m x)) :
    Orbit m x (balancedCode m) := by
  obtain ⟨t, ht⟩ := h.to_canonical
  have he : (t.val : Fin (2 * m)) = t :=
    Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt t.isLt])
  have o := orbit_turns m x t.val
  have hw : word m (turns m x t.val) = word m (balancedCode m) := by
    funext i
    rw [word_turns hx, he, ht, word_balancedCode]
  exact (word_injective (o.bound (NeZero.pos m) hx) (balancedCode_bound m) hw) ▸ o

omit [NeZero m] in
theorem score_mirror (m x : ℕ) : Box.score (word m (mirror m x)) = Box.score (word m x) := by
  let e : Equiv.Perm (Fin (2 * m)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have h (i : Fin (2 * m)) : field (word m (mirror m x)) i = -field (word m x) (e i) := by
    change _ = -field _ i.rev
    unfold field
    rw [word_mirror]
    cases word m x i.rev <;> simp
  have a (i j : Fin (2 * m)) : matrix (2 * m) (e i) (e j) = matrix (2 * m) i j := by
    change matrix _ i.rev j.rev = _
    rw [matrix, matrix, Fin.val_rev, Fin.val_rev,
      show (↑(2 * m - (i.val + 1)) : ℤ) - ↑(2 * m - (j.val + 1)) =
        -((i.val : ℤ) - j.val) by omega, kernel_neg]
  unfold Box.score V energy
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  rw [a, h, h]
  ring

noncomputable def loss (m x : ℕ) : ℝ :=
  ((2 * m : ℕ) : ℝ) ^ 2 * (Box.score (Word.canonical m) - Box.score (word m x))

theorem loss_invariant (m : ℕ) [NeZero m] : Invariant m (loss m) := by
  intro x hx
  constructor
  · rw [loss, loss, word_turn hx, Box.score_shift]
  · rw [loss, loss, score_mirror]

/-- Convert a full-period slot to its independent half-period index. -/
def slot (i : Fin (2 * m)) := if i.val < m then i.val else i.val - m

omit [NeZero m] in
theorem slot_lt (i : Fin (2 * m)) : slot i < m := by
  unfold slot
  split <;> omega

theorem word_toggle (x : ℕ) (i : Fin (2 * m)) :
    word m (x ^^^ 2 ^ slot i) = Box.switch (word m x) i := by
  refine (anti_word m _).ext (anti_switch (anti_word m x) i) ?_
  intro j hj
  have e : j.val = slot i ↔ j = i ∨ j = i + half m := by
    rw [Fin.ext_iff, Fin.ext_iff (a := j) (b := i + half m), val_add_half, slot]
    split_ifs <;> omega
  rw [word_low hj, bit_toggle, Box.switch, word_low hj]
  simp only [e]
  split <;> rfl

theorem slot_short (i : Fin (2 * m)) {d : ℕ} (hd : 0 < d) (hs : 12 * d < m) :
    Short m (slot i) (slot (i + (d : Fin (2 * m)))) := by
  unfold Short slot
  rw [Fin.val_add_eq_ite, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * m)]
  split_ifs <;> omega

/-- The full-period improvement condition used for the reverse search. -/
def Improving (s : Fin (2 * m) → Bool) : Prop :=
  Balanced s ∨ (∃ i, Box.score s < Box.score (Box.switch s i)) ∨
    ∃ (i : Fin (2 * m)) (d : ℕ), 0 < d ∧ 12 * d < m ∧
      Box.score s < Box.score (Box.switch (Box.switch s i) (i + (d : Fin (2 * m))))

theorem loss_lt_of_score_lt {x y : ℕ}
    (h : Box.score (word m x) < Box.score (word m y)) : loss m y < loss m x := by
  unfold loss
  have hm := NeZero.pos m
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left h _) (by positivity)

theorem improve_or_covered {rs : List ℕ} {x : ℕ}
    (hb : Covered m rs (balancedCode m)) (hx : x < 2 ^ m)
    (hi : Improving (word m x)) :
    Covered m rs x ∨ ∃ y < 2 ^ m, Flip m x y ∧ loss m y < loss m x := by
  rcases hi with h | ⟨i, hi⟩ | ⟨i, d, hd, hs, h⟩
  · exact .inl (hb.of_orbit (orbit_balanced hx h))
  · have f := Flip.one (x := x) _ (slot_lt i)
    refine .inr ⟨_, f.bound hx, f, loss_lt_of_score_lt ?_⟩
    rwa [word_toggle]
  · have f := Flip.two (x := x) _ _ (slot_lt i) (slot_lt (i + (d : Fin (2 * m)))) (slot_short i hd hs)
    refine .inr ⟨_, f.bound hx, f, loss_lt_of_score_lt ?_⟩
    rwa [word_toggle, word_toggle]

end Erdos1045.Filters
