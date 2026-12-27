module

public import Diameter.ConeMediumCover
public import Diameter.ConeMediumFacts
public import Diameter.FiltersAssemble
public import Diameter.FiltersSelections
public import Diameter.WordGridRegion
public import Diameter.WordReady
import Diameter.BuildAfterGraphNearby10

/-!
# Balanced contact words at orders 34 through 46

The grid bounds imply a spectral cutoff for any ordered maximizer.
Among the surviving words the potential and moment estimates exclude
every orbit except the balanced one.
-/

@[expose] public section

namespace Erdos1045.Cone.Medium

open Filters Real Tail

variable {m : ℕ} {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
  {θ : Fin (2*m) → ℝ} {Y : ZMod (2*m) → ℂ}

theorem codes_eq (hl : 17 ≤ m) (hu : m ≤ 23) :
    codes m = Word.firstCode m :: (samples m).map Sample.x := by
  interval_cases m <;> decide +kernel

variable [NeZero m]

theorem cut (hl : 17 ≤ m) (hu : m ≤ 23) (h : Ready s z θ Y) :
    ((2*m:ℕ):ℝ)^2*(Box.score (Word.canonical m) - Box.score s) < (cutoff (2*m):ℝ) := by
  let P := √(2 * ‖first (Box.field s)‖ ^ 2)
  have hp : 0 ≤ P := sqrt_nonneg _
  have hp' : P^2 = 2 * ‖first (Box.field s)‖^2 := sq_sqrt (by positivity)
  have hu' : m ≤ 63 := by omega
  have r := rates hl hu'
  have hg := (Box.gamma_nonneg _ _).trans (r.coeff 0 (by omega))
  have hp₁ := (coarse (by omega) (even_two_mul m) r hg s hp').1
  have hp₂ := (le_of_sq_le_sq hp₁ r.low.le).trans r.high
  obtain ⟨q,b,R,hq⟩ := select_band hl hu' P hp hp₂
  have he := hq.valid.effective (by omega) (even_two_mul m) r hp' hq.low hq.high
  have he' := h.upper hl r hp hp' hq.valid.priced he.usable hq.layers
  have ht := GridTrial.log_lt (n := 2*m) (even_two_mul m) (by omega) (by omega)
  rcases hq.valid.target_bound (by omega) (even_two_mul m) r hp' hq.low (hq.trial.trans ht.le)
      with ht'|ht'
  · have hgap := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le _) (sq_nonneg _)) (target_gap hl hu)
    linarith only [he',ht',hgap]
  · exact False.elim (he'.not_ge ht')

theorem excluded {a : Sample} (hl : 17 ≤ m) (hu : m ≤ 23)
    (h : Ready (word m a.x) z θ Y) (ha : a ∈ samples m) : False := by
  let P := √(2 * ‖first (Box.field (word m a.x))‖ ^ 2)
  have hp : 0 ≤ P := sqrt_nonneg _
  have hp' : P^2 = 2 * ‖first (Box.field (word m a.x))‖^2 := sq_sqrt (by positivity)
  have hu' : m ≤ 63 := by omega
  obtain ⟨b,R,q,⟨hq,he,hg⟩,hb⟩ := discounts hl hu' a ha (facts hl hu a.x) P hp hp'
  have hlog := h.upper hl (rates hl hu') hp hp' hq he hb
  have hw := GridTrial.log_lt (n := 2*m) (even_two_mul m) (by omega) (by omega)
  exact hlog.not_ge (hg.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hw.le le_rfl) (sq_nonneg _)))

end Erdos1045.Cone.Medium

namespace Erdos1045.Word

open Filters Cone.Medium

theorem selects_medium {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 23)
    (hr : GridRegion m) : Selects m := by
  intro s z hz h
  obtain ⟨x,hx,rfl⟩ := word_surjective h.anti
  obtain ⟨r,hmem,ho⟩ := retained hl hu x hx (cut hl hu (h.ready hz hr))
  apply (balanced_orbit_iff hx ho).mp
  rw [codes_eq hl hu, List.mem_cons, List.mem_map] at hmem
  rcases hmem with rfl | ⟨a,ha,rfl⟩
  · exact firstCode_balanced (by omega)
  obtain ⟨e,w,hw,hd⟩ := h.orbit hx ho
  exact (excluded hl hu (hw.ready (hd.optimal (hz.comp_perm e)) hr) ha).elim

end Erdos1045.Word
