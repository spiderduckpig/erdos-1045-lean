module

public import Diameter.StationaryAccuracy

/-! # Finite checks for a stationary cube and its geometry -/

@[expose] public section

noncomputable section

open Complex Metric

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {Y : Input n} {W : Directions n} {w : Fin n → ℂ} {e : Edges n}
  {a b : Table}

def checkSize (Y : Input n) : Bool :=
  onIdx fun i => decide (|Y i| ≤ 99 * S)

def checkSeparation (Y : Input n) : Bool :=
  onFin fun i => onFin fun j =>
    decide (i = j ∨ 441 * S^2 ≤ 1000000 * denom Y i j)

def isContact (e : Edges n) (i j : Fin n) : Bool :=
  !(onFin fun k => decide (e k ≠ (i,j) ∧ e k ≠ (j,i)))

def checkSlack (e : Edges n) (Y : Input n) : Bool :=
  onFin fun i => onFin fun j =>
    isContact e i j || decide (10^24 * denom Y i j ≤ 1999999999999^2 * S^2)

theorem small_of_check (h : checkSize Y = true) :
    Small Y ∧ ∀ j, Small (step Y j) := by
  have hu (i : Idx n) : |Y i| ≤ 99 * S := of_decide_eq_true (onIdx_sound h i)
  constructor
  · intro i
    exact (hu i).trans (by norm_num [S])
  · intro j i
    rw [step]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (hu i) le_rfl).trans ?_
    split_ifs <;> norm_num [S]

theorem separated_of_check (h : checkSeparation Y = true) :
    Separated (decode Y) (21/1000) := by
  intro i j hij
  have hk : i = j ∨ 441 * S^2 ≤ 1000000 * denom Y i j :=
    of_decide_eq_true (onFin_sound (onFin_sound h i) j)
  have hc : 441 * (10:ℝ)^96 ≤ 1000000 * (denom Y i j : ℝ) := by
    have h₁ := hk.resolve_left hij
    rw [S, ← pow_mul] at h₁
    exact_mod_cast h₁
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, denom_eq]
  linarith only [hc]

theorem isContact_sound {i j : Fin n} (h : isContact e i j = true) : Incident e i j := by
  by_contra hs
  have hneg : ∀ k, e k ≠ (i,j) ∧ e k ≠ (j,i) := by
    intro k
    exact ⟨fun he => hs ⟨k, Or.inl he⟩, fun he => hs ⟨k, Or.inr he⟩⟩
  have heq : (fun k => decide (e k ≠ (i,j) ∧ e k ≠ (j,i))) = (fun _ => true) := by
    funext k
    exact decide_eq_true (hneg k)
  have ht : onFin (fun _ : Fin n => true) = true := by
    have hrow (m : ℕ) (hm : m ≤ n) :
        SecantMatrix.allRows (fun i => if _ : i < n then true else false) m = true := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [SecantMatrix.allRows, ih (by omega), dite_eq_left (show m < n by omega)]
        rfl
    exact hrow n le_rfl
  rw [isContact, heq, ht] at h
  contradiction

theorem slack_of_check (h : checkSlack e Y = true) :
    ∀ i j, ¬ Incident e i j →
      ‖points (decode Y) i - points (decode Y) j‖ + 4 * radius < 2 := by
  intro i j hij
  have ht := onFin_sound (onFin_sound h i) j
  rw [Bool.or_eq_true] at ht
  have hu : 10^24 * denom Y i j ≤ 1999999999999^2 * S^2 :=
    of_decide_eq_true (ht.resolve_left (fun hi => hij (isContact_sound hi)))
  rw [S, ← pow_mul] at hu
  have hc : (10:ℝ)^24 * (denom Y i j : ℝ) ≤ 1999999999999^2 * 10^96 := by
    exact_mod_cast hu
  have hd : ‖points (decode Y) i - points (decode Y) j‖ ≤ 1999999999999 / 10^12 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← normSq_eq_norm_sq, denom_eq]
    linarith only [hc]
  unfold radius
  linarith only [hd]

/-- The complete arithmetic data required by the stationary root theorem. -/
structure Certificate (e : Edges n) (Y : Input n) (W : Directions n) (a b : Table) : Prop where
  order : n ≤ 126
  size : checkSize Y = true
  separation : checkSeparation Y = true
  center : checkCenter (eval e W) Y = true
  samples : checkSamples (eval e W) Y b = true
  norm : checkNorm a (3*n+3) = true
  defect : checkDefect a b (3*n+3) = true

theorem Certificate.rootTest (h : Certificate e Y W a b) (hw : Nearby W w) :
    RootTest e w (decode Y) (inverse n a) := by
  obtain ⟨h₁,h₂⟩ := small_of_check h.size
  have hsep := separated_of_check h.separation
  have hacc := accurate_eval e h.order hw h₁
  exact Grid.rootTest h.order h.norm h.defect (samples_enclose h.order hsep hacc
    (fun j => accurate_eval e h.order hw (h₂ j)) h.samples) hsep (center_bound hacc h.center)

theorem Certificate.geometry (h : Certificate e Y W a b) (hw : Nearby W w)
    (hs : checkSlack e Y = true) {x : State n} (hc : x ∈ closedBall (decode Y) radius)
    (hx : kkt e w x = 0) :
    Feasible (points x) ∧ Function.Injective (points x) ∧
    ∀ i j, ‖points x i - points x j‖ = 2 ↔ Incident e i j := by
  obtain ⟨hf,he⟩ := feasible_of_slack hx hc (slack_of_check hs)
  exact ⟨hf, (h.rootTest hw).injective hc, he⟩

end Erdos1045.Stationary.Grid
