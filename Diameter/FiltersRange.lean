module

public import Diameter.FiltersBand
public import Diameter.FiltersNumbers
public import Diameter.IntervalAngles
public import Diameter.IntervalLayers
public import Diameter.IntervalTrials
import Diameter.BuildAfterGraphForceCut

@[expose] public section

namespace Erdos1045.Filters

open GridAngle

/-- A finite sequence of first-harmonic intervals. Endpoints may overlap. -/
def chain (n : ℕ) (b R : ℚ) : ℚ → List (Band ℚ) → Bool
  | left, [] => decide (1.572 ≤ left)
  | left, q :: qs => decide (q.lo ≤ left) &&
      q.check n (multiplier n).1 (multiplier n).2 (table n).tau (table n).delta b R (cutoff n) &&
      chain n b R q.hi qs

def ranges (m : ℕ) (b R : ℚ) (qs : List (Band ℚ)) : Bool :=
  let n := 2*m
  decide (0.245 ≤ GridTrial.target n) && chain n b R 0 qs &&
    (List.range m).all fun i =>
      decide (angleCap n (i+1) ≤ b ∧ radiusCap n (i+1) ≤ R)

structure LocalPrices (m : ℕ) (P : ℝ) (q : Band ℝ) (b R : ℝ) : Prop where
  trial : 0.245 ≤ (GridTrial.target (2*m) : ℝ)
  layers : ∀ k : ℕ, 1 ≤ k → k ≤ m →
    (angleCap (2*m) k : ℝ) ≤ b ∧ (radiusCap (2*m) k : ℝ) ≤ R
  low : q.lo ≤ P
  high : P ≤ q.hi
  valid : q.Valid (2*m) (multiplier (2*m)).1 (multiplier (2*m)).2
    (table (2*m)).tau (table (2*m)).delta b R (cutoff (2*m))

theorem chain_sound {n : ℕ} {b R left : ℚ} {qs : List (Band ℚ)} {P : ℝ}
    (h : chain n b R left qs = true) (h₁ : (left : ℝ) ≤ P) (h₂ : P ≤ 1.572) (h₃ : (left:ℝ) < 1.572) :
    ∃ q : Band ℝ, q.lo ≤ P ∧ P ≤ q.hi ∧
      q.Valid n (multiplier n).1 (multiplier n).2 (table n).tau (table n).delta b R (cutoff n) := by
  induction qs generalizing left with
  | nil =>
    have h' := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
    push_cast at h'
    exact (h₃.not_ge h').elim
  | cons q qs ih =>
    rw [chain, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases le_or_gt P (q.hi : ℝ) with he | he
    · have hv := Band.sound h.1.2
      rw [Rat.cast_natCast] at hv
      exact ⟨q.cast, ((Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h.1.1)).trans h₁, he, hv⟩
    · exact ih h.2 he.le (he.trans_le h₂)

def Selection (m : ℕ) : Prop :=
  ∀ P : ℝ, 0 ≤ P → P ≤ 1.572 → ∃ q b R, LocalPrices m P q b R

theorem ranges_sound {m : ℕ} {b R : ℚ} {qs : List (Band ℚ)}
    (h : ranges m b R qs = true) : Selection m := by
  intro P hp hp'
  simp only [ranges, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q,hl,hu,hv⟩ := chain_sound h.1.2 (by simpa using hp : ((0:ℚ):ℝ) ≤ P) hp' (by norm_num)
  have ht := (Rat.cast_le (K := ℝ)).mpr h.1.1
  push_cast at ht
  refine ⟨q, b, R, ht, ?_, hl, hu, hv⟩
  intro k hk hk'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hi := List.all_eq_true.mp h.2 i (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hi
  exact ⟨Rat.cast_le.mpr hi.1, Rat.cast_le.mpr hi.2⟩

end Erdos1045.Filters
