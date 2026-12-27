module

public import Diameter.FiltersAssemble
public import Diameter.FiltersSelections
public import Diameter.RegularEffective
public import Diameter.IntervalComparison

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Tail

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
  {θ : Fin (2*m) → ℝ} {Y : ZMod (2*m) → ℂ}

/-- The spectral cutoff follows from the contact equations and
the layer caps on the actual polygon. -/
theorem Ready.cut (h : Ready s z θ Y) (hl : 17 ≤ m) (hu : m ≤ 63) :
    ((2*m:ℕ):ℝ)^2*(Box.score (Word.canonical m) - Box.score s) < (cutoff (2*m):ℝ) := by
  let P := √(2 * ‖first (Box.field s)‖ ^ 2)
  have hp : 0 ≤ P := sqrt_nonneg _
  have hp' : P^2 = 2 * ‖first (Box.field s)‖^2 := sq_sqrt (by positivity)
  have r := rates hl hu
  have hg := (Box.gamma_nonneg _ _).trans (r.coeff 0 (by omega))
  have hp₁ := (coarse (by omega) (even_two_mul m) r hg s hp').1
  have hp₂ := (le_of_sq_le_sq hp₁ r.low.le).trans r.high
  obtain ⟨q,b,R,hq⟩ := select_band hl hu P hp hp₂
  have he := hq.valid.effective (by omega) (even_two_mul m) r hp' hq.low hq.high
  have he' := h.upper hl r hp hp' hq.valid.priced he.usable hq.layers
  have ht := GridTrial.log_lt (n := 2*m) (even_two_mul m) (by omega) (by omega)
  rcases hq.valid.target_bound (by omega) (even_two_mul m) r hp' hq.low (hq.trial.trans ht.le) with ht'|ht'
  · have hgap := GridModel.max_gap (m := m) (by omega) hu
    linarith only [he',ht',hgap]
  · exact False.elim (he'.not_ge ht')

end Erdos1045.Filters
