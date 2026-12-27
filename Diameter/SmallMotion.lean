module

public import Diameter.SmallConclusion
public import Diameter.WordTarget

@[expose] public section

namespace Erdos1045.Small

open Word

variable {m : ℕ} [NeZero m] {z x : Fin (2*m) → ℂ}

theorem Matches.sameDistances (h : Matches x z) :
    ∃ e : Equiv.Perm (Fin (2*m)), SameDistances (x ∘ e) z := by
  obtain ⟨e,he⟩ := h.2
  refine ⟨e.symm, fun i j => ?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using (he (e.symm i) (e.symm j)).symm

theorem Matches.motion (h : Matches x z) (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2*m)), Motion (x ∘ e) z := by
  obtain ⟨e,he⟩ := h.sameDistances
  exact ⟨e,he.motion ((hx.comp_perm e).injective.ne (half_ne_zero m))⟩

theorem classification (hz : Optimal z)
    (h : ∀ {x : Fin (2*m) → ℂ}, Optimal x → Matches x z) (x : Fin (2*m) → ℂ) :
    Optimal x ↔ ∃ e : Equiv.Perm (Fin (2*m)), Motion (x ∘ e) z := by
  refine ⟨fun hx => (h hx).motion hx, ?_⟩
  rintro ⟨e,he⟩
  have hw := he.sameDistances.symm.optimal hz
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using hw.comp_perm e.symm

theorem Matches.graph (hm : 3 ≤ m) (h : Matches x z) (hz : Canonical z) :
    ThreeLeaf x (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1) := by
  obtain ⟨e, he⟩ := h.sameDistances
  obtain ⟨hp,hq,hr,hn,d,hd⟩ := hz.threeLeaf hm
  apply ThreeLeaf.reindex e
  refine ⟨hp,hq,hr,hn,d,fun i j => ?_⟩
  rw [← he (d i) (d j),hd]

end Erdos1045.Small
