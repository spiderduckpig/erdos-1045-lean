module

public import Diameter.SaturationSineNumerator

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ} (d : Chart z)

theorem sum_wordBlock (hc : List.ofFn d.c = c) (f : ℕ → ℝ) :
    (∑ j ∈ range c.length, ∑ i ∈ wordBlock c j, f i) = ∑ i ∈ range n, f i := by
  let F (j : ℕ) := ∑ i ∈ range (d.J j), f i
  have he (j : ℕ) (hj : j ∈ range d.h) :
      (∑ i ∈ wordBlock c j, f i) = F (j+1) - F j := by
    have h := mem_range.mp hj
    rw [d.wordBlock_eq hc j h]
    unfold F
    rw [← sum_range_add_sum_Ico f (d.J_step _ h).le,add_sub_cancel_left]
  rw [d.word_length hc,sum_congr rfl he,sum_range_sub F]
  simp [F,d.J_end,d.J_zero]

theorem block_weight (hc : List.ofFn d.c = c) (L : AngleTerms) (t j : ℕ)
    (hj : j < c.length) :
    (∑ i ∈ wordBlock c j, (coefficient L i : ℝ) * d.q i) ≤
      (t : ℝ) * (∑ i ∈ wordBlock c j, d.q i) + ((peak c L j - t : ℕ) : ℝ) * (π/3) := by
  have hq : (∑ i ∈ wordBlock c j, d.q i) ≤ π/3 := by
    rw [d.word_length hc] at hj
    rw [d.wordBlock_eq hc j hj]
    exact d.block_sum_le j hj
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))
  rw [← add_mul,mul_sum]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (d.q_pos_all i).le
  have hw : coefficient L i ≤ peak c L j := le_sup hi
  exact_mod_cast (show coefficient L i ≤ t + (peak c L j - t) by omega)

theorem charge_bound (hc : List.ofFn d.c = c) (L : AngleTerms) (t : ℕ) :
    (∑ i ∈ range n, (coefficient L i : ℝ) * d.q i) ≤ (charge c L t : ℝ) * (π/3) := by
  have hh := sum_le_sum (s := range c.length)
    fun j hj => d.block_weight hc L t j (mem_range.mp hj)
  rw [d.sum_wordBlock hc,sum_add_distrib,← mul_sum,← sum_mul,d.sum_wordBlock hc,d.sum_q] at hh
  apply hh.trans_eq
  rw [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  ring

theorem cap_sound (hc : List.ofFn d.c = c) (L : AngleTerms) (m : ℕ) (back : AngleTerms)
    (h : capOk c L m back = true) :
    let y := (L.map fun t => (t.2 : ℝ) * d.keyS t.1).sum
    y ∈ Set.Ioo 0 π ∧
      (if m < 6 then y ≤ π * m / 6 else
        (back.map fun t => (t.2 : ℝ) * d.keyS t.1).sum = π - y) := by
  dsimp only
  obtain ⟨hf,hw,⟨i,hi,hi'⟩,⟨j,hj,hj'⟩,hcap⟩ := cap_data h
  rw [d.word_sum hc] at hf hw hi hj
  have he : 2 * (L.map fun t => (t.2 : ℝ) * d.keyS t.1).sum =
      ∑ k ∈ range n, (coefficient L k : ℝ) * d.q k := coefficient_sum d.q hf
  have h₁ : 0 < ∑ k ∈ range n, (coefficient L k : ℝ) * d.q k := by
    refine sum_pos' (fun k _ => mul_nonneg (Nat.cast_nonneg _) (d.q_pos_all _).le) ?_
    exact ⟨i,mem_range.mpr hi,mul_pos (by exact_mod_cast hi') (d.q_pos_all i)⟩
  have h₂ : (∑ k ∈ range n, (coefficient L k : ℝ) * d.q k) < 2 * π := by
    rw [← d.sum_q,mul_sum]
    refine sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_right ?_ (d.q_pos_all k).le)
      ⟨j,mem_range.mpr hj,mul_lt_mul_of_pos_right ?_ (d.q_pos_all _)⟩
    · exact_mod_cast hw k (mem_range.mp hk)
    · exact_mod_cast hj'
  refine ⟨⟨by linarith only [he,h₁],by linarith only [he,h₂]⟩,?_⟩
  split
  next hm =>
    rw [ite_eq_left hm] at hcap
    obtain ⟨t,ht⟩ : ∃ t, charge c L t ≤ m := hcap.elim (fun he => ⟨0,he⟩) (fun he => ⟨1,he⟩)
    have hb := (d.charge_bound hc L t).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (show 0 ≤ π/3 by linarith [pi_pos]))
    linarith only [he,hb]
  next hm =>
    exact cap_complement h (le_of_not_gt hm) d.q (by rw [d.word_sum hc,d.sum_q])

end Erdos1045.Sine.Chart
