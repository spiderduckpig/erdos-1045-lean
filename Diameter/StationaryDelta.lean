module

public import Diameter.StationaryHalf
import Diameter.BuildAfterTailBulkScaled

/-! # A sparse block formula for the upper sampling test -/

@[expose] public section

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {e : Edges n} {r : Rows n} {Y : Input n} {W : Directions n}
  {w : Fin n → ℂ} {b : Table}

theorem weight_pulse (hr : checkRows e r = true) (Y : Input n) (k i : Fin n) (c : Bool) :
    contactChange e r Y (.inr (.inl k)) i c =
      contactPart (step Y (.inr (.inl k))) e i k c - contactPart Y e i k c := by
  rw [contactChange_eq hr,sumInt_eq,sumInt_eq,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single k (fun l _ h => ?_) (by simp)
  simp [contactPart,diff,Z,L,step,h]

theorem weight_null (hr : checkRows e r = true) (Y : Input n) (k : Fin 3)
    (i : Fin n) (c : Bool) : contactChange e r Y (.inr (.inr k)) i c = 0 := by
  rw [contactChange_eq hr]
  simp [contactPart,diff,Z,L,step]

theorem contact_other (hr : checkRows e r = true) (Y : Input n) (k i : Fin n)
    (a c : Bool) (h : c ≠ a) : contactChange e r Y (.inl (k,a)) i c = 0 := by
  rw [contactChange_eq hr]
  simp [contactPart,diff,Z,L,step,h]

def weightValue (e : Edges n) (Y : Input n) (k i : Fin n) (c : Bool) : ℤ :=
  let v := 10^22 * diff Y (e k).1 (e k).2 c
  (if i = (e k).1 then v else 0) - (if i = (e k).2 then v else 0)

theorem weightValue_eq (hr : checkRows e r = true) (Y : Input n) (k i : Fin n) (c : Bool) :
    weightValue e Y k i c = contactChange e r Y (.inr (.inl k)) i c := by
  rw [weight_pulse hr]
  simp only [weightValue,contactPart,diff,Z,L,step,Sum.inl_ne_inr,ite_false,
    add_zero,ite_true]
  split_ifs <;> ring

def pulseChange (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n)
    (j i : Idx n) : ℤ :=
  match i, j with
  | .inl (k,c), .inl (_,a) =>
      4 * S * logChange Y j k c - if c = a then 2 * contactChange e r Y j k c else 0
  | .inl (k,c), .inr (.inl l) => -2 * weightValue e Y l k c
  | .inl (k,c), .inr (.inr l) => -4 * (10^22 * integerFrame W l k c)
  | .inr _, .inr _ => 0
  | .inr _, .inl _ => evalChange e r W Y j i

theorem pulse_eq (hr : checkRows e r = true) (Y : Input n) (W : Directions n)
    (j i : Idx n) : pulseChange e r W Y j i = evalChange e r W Y j i := by
  rcases i with ⟨k,c⟩ | k
  · rcases j with ⟨l,a⟩ | (l | l)
    · by_cases h : c = a
      · simp [pulseChange,evalChange,gaugeChange,h]
      simp [pulseChange,evalChange,gaugeChange,h,contact_other hr Y l k a c h]
    · simp [pulseChange,evalChange,logChange,gaugeChange,weightValue_eq hr]
    · simp [pulseChange,evalChange,logChange,gaugeChange,weight_null hr]
  · rcases j with l | l
    · rfl
    rcases k with k | k
    · simp [pulseChange,evalChange,eval,denom,diff,Z,step]
    · simp [pulseChange,evalChange,eval,gaugeEq,Z,step]

def pulseColumn (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n) (b : Table)
    (t : ℕ) : Bool :=
  let j := fromNumber n t
  onIdx fun i => decide (number j < number i) ||
    decide (|pulseChange e r W Y j i - 4 * 10^51 * b (number i) (number j)| ≤ 10^54)

theorem check_pulse (hn : n ≤ 126) (hs : checkSeparation Y = true)
    (hy : checkWide Y = true) (hw : Nearby W w) (hr : checkRows e r = true)
    (hb : ∀ i j, b i j = b j i)
    (h : Segment (pulseColumn e r W Y b) 0 (3*n+3)) :
    checkSamples (eval e W) Y b = true := by
  have h' : pulseColumn e r W Y b = upperColumn e r W Y b := by
    funext t
    simp only [pulseColumn,upperColumn,pulse_eq hr]
  rw [h'] at h
  exact check_upper hn hs hy hw hr hb h

end Erdos1045.Stationary.Grid
