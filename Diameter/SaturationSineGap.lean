module

public import Diameter.SaturationSinePath

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Real Fin.NatCast

variable {n m : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

theorem cycle_point (j : ℕ) (hj : j ≤ d.h) : ∃ i, d.point i = d.P j := by
  rcases hj.eq_or_lt with h|h
  · rw [h,d.P_end]
    exact ⟨_,(d.point_index (d.J 0)).trans (d.site_start 0 (by have := d.h_min; omega))⟩
  · exact ⟨_,(d.point_index (d.J j)).trans (d.site_start j h)⟩

theorem inc_ne (k : ℕ) : d.inc k ≠ 0 := by
  have hn := d.h_min.trans d.h_le
  have h := d.inc_det (Nat.lt_succ_self k) (by omega)
  intro he
  simp [he,planeDet] at h

/-- The center for each lifted slot is itself a site. -/
theorem center_site (k : ℕ) (s : ℂ) (hs : d.edge k = s * d.inc k) :
    ∃ i, d.point i = d.point (d.index k) - s * d.u k := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hk : k < n
    · obtain ⟨j,⟨hj,hl,hu⟩,_⟩ := d.locate k hk
      obtain ⟨i,hi⟩ := d.cycle_point (j+1) hj
      have he := mul_right_cancel₀ (d.inc_ne k) (hs.symm.trans (d.edge_block j k hj hl hu))
      refine ⟨i,?_⟩
      rw [hi,d.point_index,d.site_eq j k hj hl hu,he]
      ring
    · have he := Nat.sub_add_cancel (le_of_not_gt hk)
      have hn := NeZero.ne n
      have h₁ := d.edge_period (k-n)
      have h₂ := d.inc_neg (k-n)
      have h₃ := d.index_period (k-n)
      have h₄ := d.u_neg (k-n)
      rw [he] at h₁ h₂ h₃ h₄
      rw [h₁,h₂,mul_neg,← neg_mul] at hs
      rw [h₃,h₄,mul_neg,← neg_mul]
      exact ih _ (by omega) (-s) hs

namespace Path

variable {d} (p : d.Path m)

/-- The skipped slots span the chord between the two centers of the
neighboring selected slots. This also covers a gap crossing the antipode. -/
theorem gap_chord {i : ℕ} (hi : 0 < i) (him : i < m) :
    ‖d.u (p.l i) - d.u (p.l (i-1)+1)‖ ≤ 1 := by
  have h (j : ℕ) (hj : j < m) : d.edge (p.l j) = p.side * d.inc (p.l j) := by
    have he := p.edge_eq j hj
    rw [show p.B (j+1) = p.B j + 1 by rw [B,B,Nat.cast_add,Nat.cast_one,add_assoc],
      ← p.label j hj] at he
    exact he
  have hpre : i-1 < m := by omega
  obtain ⟨a,ha⟩ := d.center_site _ _ (h (i-1) hpre)
  obtain ⟨b,hb⟩ := d.center_site _ _ (h i him)
  have he := h (i-1) hpre
  have hs := p.next (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hs
  rw [edge,hs,inc] at he
  have heq : p.side * (d.u (p.l i) - d.u (p.l (i-1)+1)) = d.point a - d.point b := by
    rw [ha,hb,sub_eq_iff_eq_add.mp he]
    ring
  have hh := d.point_le a b
  rwa [← heq,norm_mul,p.norm_side,one_mul] at hh

theorem gap_le {i : ℕ} (hi : 0 < i) (him : i < m) :
    d.S (p.gap i) ≤ π/6 := by
  have hle := p.strict (show i-1 < i by omega) him
  have h₁ := d.strict_t.monotone (show p.l (i-1)+1 ≤ p.l i from hle)
  have h₂ := d.strict_t.monotone
    (show p.l 0 ≤ p.l (i-1)+1 from (p.mono (Nat.zero_le _) (by omega : i-1 < m)).trans
      (Nat.le_succ _))
  have h₃ := d.strict_t (p.span i him)
  rw [d.t_period] at h₃
  have hh := p.gap_chord hi him
  change ‖segment (d.t (p.l (i-1)+1)) (d.t (p.l i))‖ ≤ 1 at hh
  rw [norm_segment _ _ h₁ (by linarith [pi_pos])] at hh
  rw [p.gap_eq hi him]
  by_contra! hf
  have ht := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ π/6 by linarith [pi_pos]) (by linarith : (d.t (p.l i) - d.t (p.l (i-1)+1))/2 ≤ π/2) hf
  rw [sin_pi_div_six] at ht
  linarith

def missing : Finset ℕ := (Ioo 0 m).filter fun i => p.l (i-1)+1 < p.l i

theorem mem_missing {i : ℕ} :
    i ∈ p.missing ↔ (0 < i ∧ i < m) ∧ p.l (i-1)+1 < p.l i := by
  simp only [missing,mem_filter,mem_Ioo]

theorem gap_pos {i : ℕ} (hi : i ∈ p.missing) : 0 < d.S (p.gap i) :=
  d.S_pos ⟨_,mem_Ico.mpr ⟨le_rfl,(p.mem_missing.mp hi).2⟩⟩

theorem gap_zero {i : ℕ} (hi : 0 < i) (him : i < m) (hn : i ∉ p.missing) :
    d.S (p.gap i) = 0 := by
  have h := p.strict (show i-1 < i by omega) him
  have he : p.l (i-1)+1 = p.l i :=
    le_antisymm h (not_lt.mp fun h' => hn (p.mem_missing.mpr ⟨⟨hi,him⟩,h'⟩))
  rw [p.gap_eq hi him,he,sub_self,zero_div]

end Path

end Erdos1045.Sine.Chart
