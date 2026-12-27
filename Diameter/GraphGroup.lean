module

public import Diameter.GraphMatrixLower

/-!
# Consecutive certificates for a lower triangle

Check natural-number indices over a half-open interval. Each lower row scans
precisely its first i+1 columns. Several adjacent proofs can be combined without
case splits on the coordinate type.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Group

open SecantMatrix

def window (f : ℕ → Bool) (a len : ℕ) : Bool :=
  allRows (fun i => f (a+i)) len

theorem window_iff {f : ℕ → Bool} {a n : ℕ} :
    window f a n = true ↔ ∀ i, a ≤ i → i < a+n → f i = true := by
  constructor
  · intro h i hl hu
    have hi : i-a < n := by omega
    simpa only [Nat.add_sub_of_le hl] using allRows_sound h (i-a) hi
  intro h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [window,allRows,Bool.and_eq_true]
    exact ⟨ih (fun i h₁ h₂ => h i h₁ (by omega)),h (a+n) (by omega) (by omega)⟩

theorem join {f : ℕ → Bool} {a m n : ℕ}
    (h₁ : window f a m = true) (h₂ : window f (a+m) n = true) :
    window f a (m+n) = true := by
  apply window_iff.mpr
  intro i hi hj
  by_cases h : i < a+m
  · exact window_iff.mp h₁ i hi h
  exact window_iff.mp h₂ i (le_of_not_gt h) (by omega)

def cell (A : ℕ → ℕ → Box) (Z : ℕ → ℕ → ℤ) (d k b t i j : ℕ) : Bool :=
  (A i j).ok &&
    decide (((if i = j then (d : ℤ) * t + 1 else 0) - t) ≤
      margin (decide (i = j)) ((A i j).bounds b) (dotZ k Z i j))

def lower (A : ℕ → ℕ → Box) (Z : ℕ → ℕ → ℤ) (d k b t i : ℕ) : Bool :=
  allRows (cell A Z d k b t i) (i+1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lower_rows {A : ℕ → ℕ → Box} {Z : ℕ → ℕ → ℤ} {d k b t : ℕ}
    {B : ι → ι → Box} {r : ι → ℕ}
    (h : window (lower A Z d k b t) 0 d = true)
    (hd : Fintype.card ι = d) (hr : Function.Injective r) (hb : ∀ i, r i < d)
    (ha : ∀ i j, A (r i) (r j) = B i j) (i : ι) :
    lowerRow B (fun v (j : Fin k) => Z (r v) j.val) b t r i = true := by
  have hi := window_iff.mp h (r i) (Nat.zero_le _) (by simpa using hb i)
  rw [lowerRow,decide_eq_true_eq]
  intro j hj
  have he := allRows_sound hi (r j) (Nat.lt_succ_of_le hj)
  simpa only [cell,Bool.and_eq_true,ha,decide_eq_true_eq,dotZ,sumZ_eq,gram,
    hr.eq_iff,hd] using he

variable {d k v b t : ℕ}

def label (d i : ℕ) : Option (Fin d) :=
  if h : 0 < i ∧ i ≤ d then some ⟨i-1,by omega⟩ else none

theorem label_number (i : Option (Fin d)) : label d (BForm.number i) = i := by
  cases i with
  | none => rfl
  | some i =>
    change label d (i.val+1) = some i
    rw [label,dite_eq_left (by omega)]
    rfl

theorem number_injective : Function.Injective (BForm.number (d := d)) :=
  Function.LeftInverse.injective label_number

theorem number_lt (i : Option (Fin d)) : BForm.number i < d+1 := by
  cases i with
  | none => exact Nat.zero_lt_succ _
  | some i => exact Nat.succ_lt_succ i.isLt

def charge (a : BForm d k) (i : ℕ) : Bool :=
  if h : i < k then (a.r ⟨i,h⟩).hi 0 else false

theorem charge_sound {a : BForm d k} (h : window (charge a) 0 k = true) : a.chargeOK = true := by
  rw [BForm.chargeOK,decide_eq_true_eq]
  intro i
  simpa only [charge,dite_eq_left i.isLt] using
    window_iff.mp h i.val (Nat.zero_le _) (by simp)

def augment (a : BForm d k) (x : Box) (i j : ℕ) := a.aug x (label d i) (label d j)

def matrix (a : BForm d k) (i j : ℕ) :=
  if h : i < d ∧ j < d then a.m ⟨i,h.1⟩ ⟨j,h.2⟩ else 0

theorem losing {a : BForm d k} {x : Box} {Z : ℕ → ℕ → ℤ}
    (h : window (charge a) 0 k = true)
    (hr : window (lower (augment a x) Z (d+1) v b t) 0 (d+1) = true) :
    a.losing_lower x (fun i (j : Fin v) => Z (BForm.number i) j.val) b t = true := by
  refine BForm.losing_lower_of_rows (charge_sound h) ?_
  exact lower_rows hr (by simp) number_injective number_lt (by simp [augment,label_number])

theorem winning {a q : BForm d k} {Z : ℕ → ℕ → ℤ}
    (h : window (charge a) 0 k = true)
    (hr : window (lower (matrix (a+q)) Z d v b t) 0 d = true) :
    a.winning_lower q (fun i (j : Fin v) => Z i.val j.val) b t = true := by
  refine BForm.winning_lower_of_rows (charge_sound h) ?_
  exact lower_rows hr (Fintype.card_fin d) Fin.val_injective Fin.isLt (by simp [matrix])

end Erdos1045.Sine.Group
