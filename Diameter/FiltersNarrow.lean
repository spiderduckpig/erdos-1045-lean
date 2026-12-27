module

public import Diameter.FiltersCut
public import Diameter.FiltersCover
public import Diameter.FiltersRows
import Diameter.BuildAfterStationaryGrid124

@[expose] public section

namespace Erdos1045.Filters

open Real Tail

variable {m x : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {θ : Fin (2*m) → ℝ}
  {Y : ZMod (2*m) → ℂ}

omit [NeZero m] in
theorem reps_eq_samples (hl : 17 ≤ m) (hu : m ≤ 63) :
    reps m = (reps m).headD 0 :: (samples m).map Sample.x := by
  interval_cases m <;> decide +kernel

theorem Ready.exclude {a : Sample} (h : Ready (word m a.x) z θ Y)
    (hl : 17 ≤ m) (hu : m ≤ 63) (hf : Facts m a.x) (ha : a ∈ samples m) : False := by
  let P := √(2 * ‖first (Box.field (word m a.x))‖ ^ 2)
  have hp : 0 ≤ P := sqrt_nonneg _
  have hp' : P^2 = 2 * ‖first (Box.field (word m a.x))‖^2 := sq_sqrt (by positivity)
  obtain ⟨b,R,q,⟨hq,he,hg⟩,hb⟩ := discounts hl hu a ha hf P hp hp'
  have hlog := h.upper hl (rates hl hu) hp hp' hq he hb
  have hw := GridTrial.log_lt (n := 2*m) (even_two_mul m) (by omega) (by omega)
  exact hlog.not_ge (hg.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hw.le le_rfl) (sq_nonneg _)))

theorem Ready.narrow (h : Ready (word m x) z θ Y) (hl : 17 ≤ m) (hu : m ≤ 63)
    (hf : Facts m x) (hx : x ∈ reps m) : x = (reps m).headD 0 := by
  rw [reps_eq_samples hl hu, List.mem_cons, List.mem_map] at hx
  rcases hx with h | ⟨a,ha,rfl⟩
  · exact h
  · exact (h.exclude hl hu hf ha).elim

end Erdos1045.Filters
