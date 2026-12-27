module

public import Diameter.StationaryBlocks

/-! # Closed angular deformations tangent to the linearized equation -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Seed

open Real Finset Filter Coeff Corner
open scoped Topology

variable {n : ℕ} [NeZero n] {w : Fin n → ℂ} {c : List ℕ} (s : Seed w c)

/-- A direction tangent to the closure equation is realized by a nearby
closed family. Only the angles at the first two interior starts are corrected. -/
theorem deform (hlen : 3 ≤ c.length) (hsum : c.sum = n) (hpos : ∀ k ∈ c, 0 < k)
    (x : ℕ → ℝ) (hx0 : x 0 = 0) (hxn : x n = 0)
    (hx : ∑ j ∈ range c.length, (-1:ℂ)^j * ray (s.t ((c.take j).sum)) *
      (x ((c.take j).sum) : ℂ) = 0) :
    ∃ u : ℝ → ℕ → ℝ, u 0 = s.t ∧
      (∀ k, HasDerivAt (fun a => u a k) (x k) 0) ∧
      ∀ᶠ a in 𝓝 (0:ℝ), u a 0 = 0 ∧ u a n = π ∧ (∀ k, k < n → u a k < u a (k+1)) ∧
        ∑ j ∈ range c.length, (-1:ℂ)^j * ray (u a ((c.take j).sum)) = 0 := by
  let f : ℝ → ℕ → ℝ := fun a k => s.t k + a * x k
  have hf₀ : f 0 = s.t := by funext k; simp [f]
  have hd (k : ℕ) : HasDerivAt (fun a => f a k) (x k) 0 := by
    simpa only [f,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (x k)).const_add (s.t k)
  let e : ℝ → ℂ := fun a => vertexValue c (f a) c.length
  have he : e 0 = 0 := by change vertexValue c (f 0) _ = 0; rw [hf₀]; exact s.closure
  have hde : HasDerivAt e 0 0 := by
    have h := hasDerivAt_vertexValue hd c c.length
    rw [hf₀,hx,zero_mul] at h
    exact h
  obtain ⟨hp,hpq,hq⟩ := starts_bounds hpos hlen
  rw [hsum] at hq
  have ht : StrictMonoOn s.t (Set.Iic n) := strictMonoOn_Iic_of_lt_succ s.t_step
  have hl : 0 < f 0 (start c 1) := by
    rw [hf₀,← s.t_zero]
    exact ht (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hp
  have hm : f 0 (start c 1) < f 0 (start c 2) := by
    rw [hf₀]
    exact ht (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hq.le) hpq
  have hu : f 0 (start c 2) < π := by
    rw [hf₀,← s.t_end]
    exact ht (Set.mem_Iic.mpr hq.le) (Set.mem_Iic.mpr le_rfl) hq
  let z := fun a => segment (f a (start c 1)) (f a (start c 2)) - e a
  obtain ⟨hinit,hleft,hright,hclose⟩ := correct (f := fun a => f a (start c 1))
    (g := fun a => f a (start c 2)) (e := e) hl hm hu (hd _) (hd _) he hde
  change left (z 0) = f 0 (start c 1) ∧ right (z 0) = f 0 (start c 2) at hinit
  let u := fun a => adjust c (f a) (z a)
  have hu₀ : u 0 = s.t := by
    funext k
    by_cases h : k = start c 1
    · simp only [u,adjust,h,ite_true,hinit.1,hf₀]
    by_cases h' : k = start c 2
    · simp only [u,adjust,ite_false,h',hpq.ne.symm,ite_true,hinit.2,hf₀]
    simp only [u,adjust,h,h',ite_false,hf₀]
  have hdu (k : ℕ) : HasDerivAt (fun a => u a k) (x k) 0 := by
    by_cases h : k = start c 1
    · simp only [u,adjust,h,ite_true]; exact hleft
    by_cases h' : k = start c 2
    · simp only [u,adjust,h',hpq.ne.symm,ite_false,ite_true]; exact hright
    simp only [u,adjust,h,h',ite_false]
    exact hd k
  have hstep : ∀ᶠ a in 𝓝 (0:ℝ), ∀ k ∈ range n, u a k < u a (k+1) := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    exact (hdu k).continuousAt.eventually_lt (hdu (k+1)).continuousAt
      (by rw [hu₀]; exact s.t_step k (mem_range.mp hk))
  refine ⟨u,hu₀,hdu,?_⟩
  filter_upwards [hstep,hclose] with a ha hc
  refine ⟨?_,?_,fun k hk => ha k (mem_range.mpr hk),adjust_closed hpos hlen (f a) (z := z a) hc⟩
  · simp [u,adjust,hp.ne,(hp.trans hpq).ne,f,s.t_zero,hx0]
  · simp [u,adjust,hq.ne.symm,(hpq.trans hq).ne.symm,f,s.t_end,hxn]

end Erdos1045.Sine.Seed
