module

public import Diameter.FiltersAssemble
public import Diameter.FiltersSelections
public import Diameter.FiltersRows
public import Diameter.FiltersImprovement
public import Diameter.WordGridRegion
public import Diameter.WordReady
public import Diameter.IntervalPotentialChecks

/-!
# Selecting the balanced orbit from a local improvement criterion

A maximizing sign word cannot admit a strict improvement. For an optimum
of the original geometric problem one also needs a bound on its spectral
loss, a cover by representatives, and a comparison at each noninitial
representative. These are distinct uses of the strict improvement test.
-/

@[expose] public section

namespace Erdos1045.Cone

open Filters Real Tail

variable {m : ℕ} [NeZero m]

/-- A negative loss would give a maximizer with negative loss. The local
test either recognizes the balanced orbit or strictly increases its score. -/
theorem best_of_single (h : SingleImproves m) {s : Fin (2*m) → Bool} (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) := by
  classical
  let S := Finset.univ.filter (fun t : Fin (2*m) → Bool => Word.Anti t)
  have mem {t : Fin (2*m) → Bool} (ht : Word.Anti t) : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  obtain ⟨t,ht,hmax⟩ := S.exists_max_image (fun t => Box.score t) ⟨s,mem hs⟩
  have ha : Word.Anti t := (Finset.mem_filter.mp ht).2
  by_contra! hlt
  have he : Box.score (Word.canonical m) < Box.score t := hlt.trans_le (hmax s (mem hs))
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hneg : ((2*m:ℕ):ℝ)^2 * (Box.score (Word.canonical m) - Box.score t) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)
  rcases h t ha (hneg.trans_le (by positivity)) with hb | ⟨i,hi⟩
  · exact he.ne (Box.score_of_balanced hb).symm
  · exact hi.not_ge (hmax _ (mem (Box.anti_switch ha i)))

/-- Data needed to discharge the noninitial sign cases with no exceptional
fourth moment test. The two exceptional cases occur at smaller orders. -/
structure Selection (m : ℕ) [NeZero m] : Prop where
  one : SingleImproves m
  covers : ∀ x < 2^m, loss m x < (cutoff (2*m) : ℝ) →
    Covered m (Word.firstCode m :: (samples m).map Sample.x) x
  gap : ((2*m:ℕ):ℝ)^2 * (Box.score (Word.canonical m) - (GridTrial.target (2*m) : ℝ)) < 0.299369
  pv : ∀ a ∈ samples m, a.PV m
  td : ∀ a ∈ selected m, a.TD m

namespace Selection

theorem of_tables {rs : List ℕ} (hi : SingleImproves m)
    (hc : Improves m → ∀ x < 2^m, loss m x < (cutoff (2*m) : ℝ) → Covered m rs x)
    (hr : rs = Word.firstCode m :: (samples m).map Sample.x)
    (hg : ((2*m:ℕ):ℝ)^2 * (Box.score (Word.canonical m) - (GridTrial.target (2*m) : ℝ)) < 0.299369)
    (hp : ∀ a ∈ samples m, a.PV m)
    (ht : Potential.Ready m) (hd : (selected m).all (Potential.check m) = true) :
    Selection m :=
  ⟨hi, hr ▸ hc hi.improves, hg, hp, fun _ ha => Potential.batch ht hd ha⟩

theorem facts (d : Selection m) (hl : 21 ≤ m) (x : ℕ) : Facts m x := by
  refine ⟨d.pv, d.td, ?_⟩
  intro a ha _
  unfold extra at ha
  split at ha <;> first | omega | contradiction

variable {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
  {θ : Fin (2*m) → ℝ} {Y : ZMod (2*m) → ℂ}

theorem cut (d : Selection m) (hl : 17 ≤ m) (hu : m ≤ 63) (h : Ready s z θ Y) :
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
  rcases hq.valid.target_bound (by omega) (even_two_mul m) r hp' hq.low (hq.trial.trans ht.le)
      with ht'|ht'
  · have hgap := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le _) (sq_nonneg _)) d.gap
    linarith only [he',ht',hgap]
  · exact False.elim (he'.not_ge ht')

theorem excluded (d : Selection m) (hl : 21 ≤ m) (hu : m ≤ 63)
    {a : Sample} (h : Ready (word m a.x) z θ Y) (ha : a ∈ samples m) : False := by
  let P := √(2 * ‖first (Box.field (word m a.x))‖ ^ 2)
  have hp : 0 ≤ P := sqrt_nonneg _
  have hp' : P^2 = 2 * ‖first (Box.field (word m a.x))‖^2 := sq_sqrt (by positivity)
  have hl' : 17 ≤ m := by omega
  obtain ⟨b,R,q,⟨hq,he,hg⟩,hb⟩ := discounts hl' hu a ha (d.facts hl a.x) P hp hp'
  have hlog := h.upper hl' (rates hl' hu) hp hp' hq he hb
  have hw := GridTrial.log_lt (n := 2*m) (even_two_mul m) (by omega) (by omega)
  exact hlog.not_ge (hg.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hw.le le_rfl) (sq_nonneg _)))

theorem selects (d : Selection m) (hl : 21 ≤ m) (hu : m ≤ 63) (hr : Word.GridRegion m) :
    Word.Selects m := by
  intro s z hz h
  obtain ⟨x,hx,rfl⟩ := word_surjective h.anti
  obtain ⟨r,hmem,ho⟩ := d.covers x hx (d.cut (by omega) hu (h.ready hz hr))
  apply (Word.balanced_orbit_iff hx ho).mp
  rw [List.mem_cons, List.mem_map] at hmem
  rcases hmem with rfl | ⟨a,ha,rfl⟩
  · exact Word.firstCode_balanced (by omega)
  obtain ⟨e,w,hw,hd⟩ := h.orbit hx ho
  exact (d.excluded hl hu (hw.ready (hd.optimal (hz.comp_perm e)) hr) ha).elim

end Selection

end Erdos1045.Cone
