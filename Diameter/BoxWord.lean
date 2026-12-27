module

public import Diameter.Defs
public import Diameter.BoxMove
public import Diameter.BoxSpectral
public import Diameter.WordClass

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word

variable {m : ℕ} [NeZero m]

theorem matrix_half_left (i j : Fin (2 * m)) :
    matrix (2 * m) (i + half m) j = -matrix (2 * m) i j := by
  have hm := NeZero.pos m
  unfold matrix
  rw [val_add_half]
  split
  · rw [show (↑(i.val + m) : ℤ) - j.val = (i.val : ℤ) - j.val + m by omega,
      kernel_antiperiodic hm, neg_div]
  · have h := kernel_antiperiodic hm ((↑(i.val - m) : ℤ) - j.val)
    rw [show (↑(i.val - m) : ℤ) - j.val + m = (i.val : ℤ) - j.val by omega] at h
    rw [h, neg_div, neg_neg]

theorem matrix_half_right (i j : Fin (2 * m)) :
    matrix (2 * m) i (j + half m) = -matrix (2 * m) i j := by
  rw [matrix_symmetric _ i _, matrix_half_left, matrix_symmetric _ j i]

theorem potential_half (f : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    potential (matrix (2 * m)) f (i + half m) = -potential (matrix (2 * m)) f i := by
  simp only [potential, matrix_half_left, neg_mul, Finset.sum_neg_distrib]

theorem T_half (f : Fin (2 * m) → ℝ) (i : Fin (2 * m)) : T f (i + half m) = -T f i := by
  rw [T, T, potential_half, mul_neg]

variable {s : Fin (2 * m) → Bool}

theorem field_half (hs : Anti s) (i : Fin (2 * m)) : field s (i + half m) = -field s i := by
  unfold field
  rw [hs i]
  cases s i <;> simp

/-- Round by the potential and break ties by choosing plus in the first half. -/
def roundWord (f : Fin (2 * m) → ℝ) (i : Fin (2 * m)) : Bool :=
  decide (0 < potential (matrix (2 * m)) f i ∨
    (potential (matrix (2 * m)) f i = 0 ∧ i.val < m))

theorem anti_roundWord (f : Fin (2 * m) → ℝ) : Anti (roundWord f) := by
  intro i
  apply sign_eq_iff.mpr
  simp only [roundWord, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    potential_half, val_add_half]
  rcases lt_trichotomy 0 (potential (matrix (2 * m)) f i) with h | h | h
  · simp [h, (neg_neg_of_pos h).not_gt, h.ne']
  · rw [← h]
    simp
    split <;> omega
  · simp [h.not_gt, h.ne, neg_pos.mpr h]

omit [NeZero m] in
theorem pair_roundWord (f : Fin (2 * m) → ℝ) :
    pair (matrix (2 * m)) (field (roundWord f)) f =
      amplitude (2 * m) * ∑ i, |potential (matrix (2 * m)) f i| := by
  rw [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy 0 (potential (matrix (2 * m)) f i) with h | h | h
  · simp [field, roundWord, h, abs_of_pos h]
  · rw [← h, abs_zero, mul_zero, mul_zero]
  · simp [field, roundWord, h.not_gt, h.ne, abs_of_neg h]

omit [NeZero m] in
/-- Even without an antiperiodicity hypothesis, every point of the box
is dominated in energy by an antiperiodic sign list. -/
theorem V_le_roundWord {f : Fin (2 * m) → ℝ} (hf : InBox (amplitude (2 * m)) f) :
    V f ≤ score (roundWord f) := by
  have h := (matrix_symmetric _).support (matrix_positive _) f (field (roundWord f))
  have h' := hf.pair_le (matrix (2 * m)) f
  rw [pair_roundWord] at h
  rw [pair_self] at h'
  unfold score V
  linarith

theorem V_box_upper {B : ℝ} (hb : ∀ t : Fin (2 * m) → Bool, Anti t → score t ≤ B)
    {f : Fin (2 * m) → ℝ} (hf : InBox (amplitude (2 * m)) f) : V f ≤ B :=
  (V_le_roundWord hf).trans (hb _ (anti_roundWord _))

theorem V_potential_bound {B : ℝ} (hb : ∀ t : Fin (2 * m) → Bool, Anti t → score t ≤ B)
    (f : Fin (2 * m) → ℝ) :
    2 * amplitude (2 * m) * (∑ i, |potential (matrix (2 * m)) f i|) ≤ B + V f := by
  have h := (matrix_symmetric _).support (matrix_positive _) f (field (roundWord f))
  have h' := hb _ (anti_roundWord f)
  rw [pair_roundWord] at h
  unfold score V at h'
  unfold V
  linarith

theorem sign_of_V_max (hm : 3 ≤ m) {f : Fin (2 * m) → ℝ}
    (hf : InBox (amplitude (2 * m)) f)
    (hb : ∀ t : Fin (2 * m) → Bool, Anti t → score t ≤ V f) :
    IsSign (amplitude (2 * m)) f :=
  (matrix_symmetric _).sign_of_max (matrix_diag_pos (by omega)) hf
    (fun _ hg => V_box_upper hb hg)

/-- Flip one sign and its antipodal partner. -/
def switch (s : Fin (2 * m) → Bool) (i j : Fin (2 * m)) : Bool :=
  if j = i ∨ j = i + half m then !(s j) else s j

theorem anti_switch (hs : Anti s) (i : Fin (2 * m)) : Anti (switch s i) := by
  intro j
  have hh : j + half m = i ↔ j = i + half m := by
    constructor
    · intro h
      rw [← h, add_half_twice]
    · intro h
      rw [h, add_half_twice]
  simp only [switch, hh, add_left_inj, hs j]
  simp only [or_comm (a := j = i + half m)]
  split <;> rfl

theorem half_ne_self (i : Fin (2 * m)) : i + half m ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_add_half] at h'
  have := NeZero.pos m
  split at h' <;> omega

theorem field_switch (hs : Anti s) (i : Fin (2 * m)) :
    field (switch s i) = field s +
      (spike i (-2 * field s i) - spike (i + half m) (-2 * field s i)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Pi.add_apply, Pi.sub_apply, spike, half_ne_self, ite_false, ite_true]
    unfold field switch
    cases s i <;> simp <;> ring
  by_cases h' : j = i + half m
  · subst j
    rw [Pi.add_apply, Pi.sub_apply, field_half hs]
    simp only [spike, Ne.symm (half_ne_self i), ite_false, ite_true]
    unfold field switch
    rw [hs i]
    cases s i <;> simp <;> ring
  simp [field, switch, spike, h, h', Ne.symm h, Ne.symm h']

/-- The exact gain of a flip in units of the inverse square of the order. -/
theorem switch_gain (hs : Anti s) (i : Fin (2 * m)) :
    ((2 * m : ℕ) : ℝ) ^ 2 * (score (switch s i) - score s) =
      -4 * ((2 * m : ℕ) : ℝ) * field s i * T (field s) i +
      16 * field s i ^ 2 * kernel (2 * m) 0 := by
  have hm := NeZero.pos m
  have hp : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  unfold score V
  rw [field_switch hs, (matrix_symmetric _).energy_exchange, potential_half,
    matrix_half_left, matrix_half_right]
  rw [show matrix (2 * m) i i = kernel (2 * m) 0 / ((2 * m : ℕ) : ℝ) ^ 2 by
    simp [matrix]]
  unfold T
  field_simp
  ring

end Erdos1045.Box
