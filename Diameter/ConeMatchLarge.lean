module

public import Diameter.ConeReal
public import Diameter.ConeSine
public import Diameter.ConeLarge
public import Diameter.GraphForceCut
public import Diameter.GraphOptimal

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem data_of_bounds (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z)
    (hr : RadiusBounds z) (ha : AngleBounds z) :
    ShortCutData (edgeAngle z) (V z 1 1) (totalEntropy z) (angularTotal z)
      (deviationSum z) (realSum z) (reciprocalSum z) (sineSum z) (maxEdge z) := by
  have hu := V_nonneg hi one_pos (by decide : 0 < 1) (by omega : 1 ≤ n/2)
  refine ⟨angularTotal_nonneg _, deviationSum_nonneg _, ?_, ?_, ?_, ?_,
    hr.deviation, hr.reciprocal, realSum_bound hr ha, sineSum_bound hn ho hi hr, le_rfl⟩
  · exact sum_nonneg fun k _ => mul_nonneg (weight_pos n k).le (sum_nonneg fun _ _ => sq_nonneg _)
  · exact sum_nonneg fun k _ => mul_nonneg (weight_pos n k).le
      (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
  · exact sum_nonneg fun k _ => mul_nonneg (weight_pos n k).le
      (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  · unfold maxEdge
    positivity

variable {m : ℕ} [NeZero m] {x : Fin (2*m) → ℂ}

theorem optimal_radii (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hz : Optimal x)
    (hg : Word.Gauge x) : RadiusBounds x :=
  let h := optimal_localized hn ho hz hg
  all_radii hn hz.1 hz.injective h.edge h.entropy.le

theorem optimal_angles (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hz : Optimal x)
    (hg : Word.Gauge x) : AngleBounds x :=
  let h := optimal_localized hn ho hz hg
  all_angles hn (optimal_caps hn ho hz hg) (optimal_radii hn ho hz hg) h.edge h.entropy.le

theorem optimal_energy (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hz : Optimal x)
    (hg : Word.Gauge x) :
    ∑ k ∈ layers (2*m), weight (2*m) k * (∑ i, ‖ratio x k i - 1‖^2) < 3.5 :=
  full_deviation (optimal_radii hn ho hz hg) (optimal_localized hn ho hz hg).full

/-- The force inequalities exclude every missing opposite contact. -/
theorem matching_large (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hz : Optimal x)
    (hg : Word.Gauge x) :
    ∀ i, ∃ j, (diameterGraph x).Adj i j ∧ (j-i).val = m := by
  have hi := hz.injective
  have ht := diameterGraph_thrackle hz.1 hi ho
  have hf := hz.diameterEdges_card (by omega) ho
  obtain ⟨ν,he⟩ := hz.exists_equilibrium (by omega)
  have h := optimal_budget hn ho hz hg
  have hl := optimal_localized hn ho hz hg
  have hr := optimal_radii hn ho hz hg
  have hc := data_of_bounds hn ho hi hr (optimal_angles hn ho hz hg)
  have hd := deficit_le_edge hn ho hz.1 hi ((by norm_num : (0:ℝ) < 0.224).trans_le h.trial)
  have hw := edge_le (by omega : 2 ≤ 2*m) hi
  have hforce := force_cut hn hz.1 hi hd hr hw he
  have hn' : 0 < (2*m:ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
  apply Projection.matched_of_cut hn ht hf he
  · intro a b _ hsp
    obtain ⟨Lx,Ly,hs,_,_,hxy⟩ := hforce a b hsp.le
    obtain ⟨hx,hy⟩ := hxy hsp
    apply (div_le_iff₀ hn').mp
    linarith only [hs, short_cut_special h hl hc hx hy]
  · intro a b _ hsp
    obtain ⟨Lx,Ly,hs,hx,hy,_⟩ := hforce a b (by omega)
    apply (div_le_iff₀ hn').mp
    linarith only [hs, short_cut_general h hl hc hx hy]

/-- All contacts of an even optimum of order at least 128, with no
normalization assumptions on translation and rotation. -/
theorem contacts_large (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hz : Optimal x) :
    ∃! s, Word.Anti s ∧ Word.Contacts s x := by
  obtain ⟨hg,ho',hd⟩ := Word.normalize_ccw (by omega) ho
  have hz' := hd.optimal hz
  have ht := diameterGraph_thrackle hz'.1 hz'.injective ho'
  obtain ⟨s,ha,hc⟩ := exists_anti_contacts ht (hz'.diameterEdges_card (by omega) ho')
    (by omega) (matching_large hn ho' hz' hg)
  have hs := hd.symm.contacts hc
  exact ⟨s, ⟨ha,hs⟩, fun _ h => Word.Contacts.unique (by omega) h.2 hs⟩

theorem no_long_large (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hz : Optimal x) :
    ∀ i j, (j-i).val = m+2 → ‖x i - x j‖ < 2 :=
  (hz.word_iff_no_long (by omega) ho).mp (contacts_large hn ho hz)

end Erdos1045.Cone
