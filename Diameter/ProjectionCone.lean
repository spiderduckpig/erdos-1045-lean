module

public import Diameter.ProjectionConeSum
public import Diameter.ConeKernel
public import Diameter.FourierWeighted
import Diameter.BuildGroup0305

/-!
# Concrete Fourier kernel for the cone estimate
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem form_reindex (e : ι ≃ κ) (P : κ → κ → ℝ) (x : ι → ℝ) :
    form (fun i j => P (e i) (e j)) x x = form P (x ∘ e.symm) (x ∘ e.symm) := by
  unfold form act
  conv_rhs =>
    rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  simp

theorem KernelBounds.reindex {P : κ → κ → ℝ} {B S T : ℝ} (hp : KernelBounds P B S)
    (e : ι ≃ κ) (hst : S ≤ T) : KernelBounds (fun i j => P (e i) (e j)) B T := by
  refine ⟨fun _ _ => hp.symm _ _,?_,?_,?_⟩
  · intro x
    rw [form_reindex]
    exact hp.pos _
  · intro x
    rw [form_reindex]
    refine (hp.top _).trans_eq ?_
    rw [← Equiv.sum_comp e]
    simp
  · intro i
    exact (Equiv.sum_comp e (fun j => P (e i) j ^ 2)).le.trans ((hp.row _).trans hst)

variable {n : ℕ} [NeZero n]

def coneKernel (hn : 128 ≤ n) : Cone.Kernel n where
  matrix i j := kernel siteColumn (fun l : ZMod n => coneJ n l.val)
    (ZMod.finEquiv n i) (ZMod.finEquiv n j)
  bounds := by
    have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
    refine (site_kernel_bounds (a := fun l : ZMod n => coneJ n l.val)
      (B := 0.37) (fun l => (coneJ_bounds hn).1) (fun l => (coneJ_bounds hn).2)
      (by norm_num)).reindex (ZMod.finEquiv n).toEquiv ?_
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith only [hn',coneJ_sq_sum hn]
  diagonal i := (site_kernel_diag _ _).le.trans (coneJ_sum hn)

theorem coneKernel_cost (hn : 128 ≤ n) (z : Fin n → ℂ) :
    (coneKernel hn).cost z = (n:ℝ)^2 / 2 * ∑ l : ZMod n, coneJ n l.val *
      ‖hat (fun i => ((Cone.edgeImag z ((ZMod.finEquiv n).symm i) : ℝ) : ℂ)) l‖^2 := by
  have h := form_reindex (ZMod.finEquiv n).toEquiv
    (kernel siteColumn (fun l : ZMod n => coneJ n l.val)) (Cone.edgeImag z)
  rw [site_kernel_form] at h
  rw [Cone.Kernel.cost]
  change (n:ℝ)/2 * form (fun i j => kernel siteColumn (fun l : ZMod n => coneJ n l.val)
    ((ZMod.finEquiv n).toEquiv i) ((ZMod.finEquiv n).toEquiv j)) (Cone.edgeImag z) (Cone.edgeImag z) = _
  rw [h, ← mul_assoc, show (n:ℝ)/2 * n = (n:ℝ)^2/2 by ring]
  rfl

end Erdos1045.Projection
