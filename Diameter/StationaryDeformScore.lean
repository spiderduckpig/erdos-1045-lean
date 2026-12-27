module

public import Diameter.StationaryDeform
public import Diameter.SaturationVariation

/-! # Logarithmic first variation along closed deformations -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Filter Finset Coeff
open scoped Topology

namespace Corner

variable {c : List ℕ} {t : ℕ → ℝ}

theorem block_at_start (hp : ∀ k ∈ c, 0 < k) {j : ℕ} (hj : j < c.length) :
    block c (start c j) = j := by
  induction c generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    have ha := hp a (List.mem_cons_self ..)
    cases j with
    | zero => simp [start,block,ha]
    | succ j =>
      rw [start,List.take_succ_cons,List.sum_cons,block,ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
      rw [show block l (l.take j).sum = j from ih (fun k hk => hp k (List.mem_cons_of_mem a hk))
        (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj)]

theorem value_at_start (hp : ∀ k ∈ c, 0 < k) (t : ℕ → ℝ)
    {j : ℕ} (hj : j < c.length) : slotValue c t (start c j) = vertexValue c t j := by
  simp only [slotValue, block_at_start hp hj]
  rw [vertexValue_step,start,add_sub_cancel_right]

theorem centered_unit (hp : ∀ k ∈ c, 0 < k) (hclose : vertexValue c t c.length = 0)
    {i j : ℕ} (h : centered c i j = true) : ‖slotValue c t i - slotValue c t j‖ = 1 := by
  obtain ⟨hv,hj⟩ := Bool.and_eq_true_iff.mp h
  simp only [valid,decide_eq_true_eq] at hv
  have hb := hv.1
  have hm : (block c i + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  have he : vertexValue c t ((block c i + 1) % c.length) =
      vertexValue c t (block c i + 1) := by
    rcases (show block c i + 1 ≤ c.length from hb).eq_or_lt with h | h
    · rw [h,Nat.mod_self,hclose]; simp [vertexValue]
    rw [Nat.mod_eq_of_lt h]
  rw [← beq_iff_eq.mp hj, value_at_start hp t hm, he]
  simp only [slotValue, sub_sub_cancel_left, norm_neg, norm_mul, norm_pow, norm_one, one_pow,
    norm_ray,one_mul]

theorem contact_unit (hp : ∀ k ∈ c, 0 < k) (hclose : vertexValue c t c.length = 0)
    {i j : ℕ} (h : Contact c i j = true) : ‖slotValue c t i - slotValue c t j‖ = 1 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact centered_unit hp hclose h
  rw [norm_sub_rev]
  exact centered_unit hp hclose h

end Corner

variable {n : ℕ} {p : ℝ → Fin n → ℂ}

/-- It suffices that each contact of the central configuration remains
a unit chord for the whole germ of the path. -/
theorem F_stationary (hp : ∀ i, DifferentiableAt ℝ (fun a => p a i) 0)
    (hi : Function.Injective (p 0))
    (hc : ∀ i j, ‖p 0 i - p 0 j‖ = 1 → ∀ᶠ a in 𝓝 (0:ℝ), ‖p a i - p a j‖ = 1)
    (hstat : ∀ v : Fin n → ℂ, (∀ i j, ‖p 0 i - p 0 j‖ = 1 →
      ((v i - v j) / (p 0 i - p 0 j)).re = 0) →
      (∑ i, ∑ j ∈ Iio i, ((v i - v j) / (p 0 i - p 0 j)).re) = 0) :
    HasDerivAt (fun a => F (p a)) 0 0 := by
  let v (i : Fin n) := deriv (fun a => p a i) 0
  have hd (i : Fin n) : HasDerivAt (fun a => p a i) (v i) 0 := (hp i).hasDerivAt
  have ht (i j : Fin n) (h : ‖p 0 i - p 0 j‖ = 1) :
      ((v i - v j) / (p 0 i - p 0 j)).re = 0 := by
    have hn : p 0 i - p 0 j ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)
    have h₁ := Saturation.log_norm_deriv ((hd i).sub (hd j)) hn
    refine h₁.unique ((hasDerivAt_const (0:ℝ) (Real.log 1)).congr_of_eventuallyEq ?_)
    filter_upwards [hc i j h] with a ha
    exact congrArg Real.log ha
  have hz := hstat v ht
  have h : HasDerivAt (fun a => F (p a))
      (∑ i, ∑ j ∈ Iio i, ((v i - v j) / (p 0 i - p 0 j)).re) 0 := by
    unfold F
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    exact Saturation.log_norm_deriv ((hd i).sub (hd j))
      (sub_ne_zero.mpr (hi.ne (mem_Iio.mp hj).ne.symm))
  rwa [hz] at h

namespace Seed

variable [NeZero n] {w : Fin n → ℂ} {c : List ℕ} (s : Seed w c)

theorem F_deform (hsum : c.sum = n) (hpos : ∀ k ∈ c, 0 < k)
    (hi : Function.Injective w)
    (hc : ∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 ↔ Contact c i.val j.val = true)
    (hstat : ∀ v : Fin n → ℂ, (∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 →
      ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re = 0) →
      (∑ i, ∑ j ∈ Iio i, ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re) = 0)
    {u : ℝ → ℕ → ℝ} {x : ℕ → ℝ} (h0 : u 0 = s.t)
    (hd : ∀ k, HasDerivAt (fun a => u a k) (x k) 0)
    (hclose : ∀ᶠ a in 𝓝 (0:ℝ), ∑ j ∈ range c.length,
      (-1:ℂ)^j * ray (u a ((c.take j).sum)) = 0) :
    HasDerivAt (fun a => F (fun i : Fin n => slotValue c (u a) i.val)) 0 0 := by
  let p := fun a (i : Fin n) => slotValue c (u a) i.val
  have hp : p 0 = s.slotsFn := by
    funext i
    rw [s.slotsFn_eq_slotValue hsum]
    simp only [p,h0]
  refine F_stationary (p := p) ?_ ?_ ?_ ?_
  · intro i
    exact ((hasDerivAt_vertexValue hd c (block c i.val+1)).sub
      ((hasDerivAt_ray (hd i.val)).const_mul ((-1:ℂ)^block c i.val))).differentiableAt
  · rw [hp]; exact s.represents.injective hi
  · intro i j hij
    rw [hp] at hij
    filter_upwards [hclose] with a ha
    exact Corner.contact_unit (t := u a) hpos ha ((hc i j).mp hij)
  · rw [hp]; exact hstat

end Seed
end Erdos1045.Sine
