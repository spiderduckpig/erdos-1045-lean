module

public import Diameter.SaturationSineChunks

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart.Path

open Finset Real

variable {n m : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z} (p : d.Path m)
variable {a b j : ℕ} {A : Finset ℕ} {r s : ℕ × ℕ}

/-- Half of a selected span is additive at a cut. -/
theorem S_add {c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ m) :
    d.S (p.U a c) = d.S (p.U a b) + d.S (p.U b c) := by
  linarith only [p.span_eq hab (hbc.trans hc),p.span_eq hbc hc,p.span_eq (hab.trans hbc) hc]

/-- The angle used in one sine loss term. Its four summands come from the
two end arcs, the new gap, the selected interior slots and earlier gaps. -/
def H (A : Finset ℕ) (j : ℕ) (r s : ℕ × ℕ) : ℝ :=
  p.X r + p.X s + d.S (p.gap j) + 2 * d.S (p.U r.2 s.1) +
    2 * ∑ i ∈ A with r.1 < i ∧ i < s.2, d.S (p.gap i)

def term (A : Finset ℕ) (j : ℕ) (r s : ℕ × ℕ) : ℝ :=
  loss (p.X r) (p.X s) (d.S (p.gap j)) (p.H A j r s) (d.S (p.U 0 m))

/-- All changed cross terms for a single insertion. -/
def changeLoss (A : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ r ∈ parts A 0 j, ∑ s ∈ parts A j m, p.term A j r s

theorem H_eq (hr : r ∈ parts A 0 j) (hs : s ∈ parts A j m) :
    p.H A j r s =
      (p.phase A s.1 + p.finish A s)/2 - (p.phase A r.1 + p.finish A r)/2 + d.S (p.gap j) := by
  obtain ⟨_,h₁,h₂,_⟩ := mem_parts.mp hr
  obtain ⟨h₃,h₄,h₅,_,_,hn⟩ := mem_parts.mp hs
  have he : (A.filter fun i => r.1 < i ∧ i < s.2) = A.filter fun i => r.1 < i ∧ i ≤ s.1 := by
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi,ha,hb⟩
      exact ⟨hi,ha,not_lt.mp (fun h => hn i hi ⟨h,hb⟩)⟩
    · rintro ⟨hi,ha,hb⟩
      exact ⟨hi,ha,hb.trans_lt h₄⟩
  have ht := p.phase_diff A (h₁.le.trans (h₂.trans h₃)) (h₄.le.trans h₅)
  rw [p.S_add h₁.le (h₂.trans h₃) (h₄.le.trans h₅)] at ht
  rw [H,he,finish,finish]
  unfold X
  linarith only [ht]

theorem X_bounds (hr : r ∈ parts A a b) (hb : b ≤ m) :
    0 < p.X r ∧ p.X r ≤ π/3 := by
  obtain ⟨_,h₁,h₂,_⟩ := mem_parts.mp hr
  exact ⟨p.S_pos h₁,p.S_le h₁.le (h₂.trans hb)⟩

theorem H_mem (hA : A ⊆ p.missing) (hj : j ∈ p.missing) (hnew : j ∉ A)
    (hr : r ∈ parts A 0 j) (hs : s ∈ parts A j m) : p.H A j r s ∈ Set.Ioo 0 π := by
  have hjm := (p.mem_missing.mp hj).1.2
  have hx := (p.X_bounds hr hjm.le).1
  have hy := (p.X_bounds hs le_rfl).1
  have hg := p.gap_pos hj
  constructor
  · unfold H
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (add_pos hx hy) hg)
      (mul_nonneg zero_le_two (d.S_nonneg _)))
      (mul_nonneg zero_le_two (sum_nonneg fun i _ => d.S_nonneg _))
  · obtain ⟨ha,hb,hc,hd,he,hn⟩ := mem_parts.mp hs
    have hs' : s ∈ parts (insert j A) j m := by
      refine mem_parts.mpr ⟨ha,hb,hc,hd.imp_right (fun h => mem_insert_of_mem h),
        he.imp_right (fun h => mem_insert_of_mem h),?_⟩
      intro i hi
      rcases mem_insert.mp hi with h|h
      · omega
      · exact hn i h
    have hu := p.finish_le (insert_subset hj hA) hs' le_rfl
    rw [finish,p.phase_insert _ hnew,ite_eq_left ha] at hu
    rw [p.H_eq hr hs,finish,finish]
    linarith only [hu,hx,hy,hg,p.phase_nonneg A r.1]

theorem term_pos (hA : A ⊆ p.missing) (hj : j ∈ p.missing) (hnew : j ∉ A)
    (hr : r ∈ parts A 0 j) (hs : s ∈ parts A j m) : 0 < p.term A j r s := by
  obtain ⟨hj₀,hjm⟩ := (p.mem_missing.mp hj).1
  have hx := p.X_bounds hr hjm.le
  have hy := p.X_bounds hs le_rfl
  have hg := p.gap_le hj₀ hjm
  have hm := p.S_le (Nat.zero_le m) le_rfl
  exact loss_pos ⟨hx.1,by linarith [hx.2,pi_pos]⟩ ⟨hy.1,by linarith [hy.2,pi_pos]⟩
    ⟨p.gap_pos hj,by linarith [pi_pos]⟩ (p.H_mem hA hj hnew hr hs)
    ⟨p.S_pos (hj₀.trans hjm),by linarith [pi_pos]⟩

theorem changeLoss_pos (hA : A ⊆ p.missing) (hj : j ∈ p.missing) (hnew : j ∉ A) :
    0 < p.changeLoss A j := by
  obtain ⟨hj₀,hjm⟩ := (p.mem_missing.mp hj).1
  obtain ⟨r,hr,_⟩ := part_exists A (show 0 ∈ Ico 0 j from mem_Ico.mpr ⟨le_rfl,hj₀⟩)
  obtain ⟨s,hs,_⟩ := part_exists A (show j ∈ Ico j m from mem_Ico.mpr ⟨le_rfl,hjm⟩)
  exact sum_pos (fun _ hu => sum_pos (fun _ hv => p.term_pos hA hj hnew hu hv) ⟨s,hs⟩) ⟨r,hr⟩

theorem term_eq (hr : r ∈ parts A 0 j) (hs : s ∈ parts A j m) :
    2 * (planeDot (p.chunk A r) (p.chunk A s) -
      planeDot (p.chunk A r) (p.chunk A s * ray (2*d.S (p.gap j)))) =
    (2*sin (d.S (p.U 0 m)))^2 * p.term A j r s := by
  have hm : 0 < m := by
    have h := mem_parts.mp hs
    omega
  have hn := sin_pos_of_pos_of_lt_pi (p.S_pos hm)
    (by linarith [p.S_le (Nat.zero_le m) le_rfl,pi_pos])
  have he (a b G : ℝ) : segment a b * ray G = segment (a+G) (b+G) := by
    rw [segment,segment,sub_mul,ray_add,ray_add]
  rw [term,loss,chunk,chunk,he,gap_cross,← p.H_eq hr hs]
  have hx (q : ℕ × ℕ) : (p.finish A q - p.phase A q.1)/2 = p.X q := by rw [finish]; ring
  rw [hx,hx]
  field_simp
  ring

end Erdos1045.Sine.Chart.Path
