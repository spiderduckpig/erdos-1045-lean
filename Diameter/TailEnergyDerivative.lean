module

public import Diameter.Defs
public import Diameter.TailControls
public import Diameter.FrozenCurve
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

variable {n m : ℕ} {x : ℝ} {q f g dq : ℝ → Fin n → ℝ} {a b : Fin n → ℝ}

theorem pair_derivative (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => Box.pair (Box.matrix n) (f t) (g t))
      (Box.pair (Box.matrix n) a (g x) + Box.pair (Box.matrix n) (f x) b) x := by
  simp only [Box.pair_eq, ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  exact ((hasDerivAt_pi.mp hf i).const_mul (Box.matrix n i j)).mul (hasDerivAt_pi.mp hg j)

def modelSlope (q a : Fin n → ℝ) := 2 * Box.pair (Box.matrix n) a q

def modelBend (q a b : Fin n → ℝ) := 2 * Box.V a + modelSlope q b

theorem V_derivative (h : HasDerivAt q a x) :
    HasDerivAt (fun t => Box.V (q t)) (modelSlope (q x) a) x := by
  have he := pair_derivative h h
  rw [(Box.matrix_symmetric n).pair_comm (q x) a, ← two_mul] at he
  simp only [Box.pair_self] at he
  exact he

theorem V_slope_derivative (h : HasDerivAt q (dq x) x) (h' : HasDerivAt dq b x) :
    HasDerivAt (fun t => modelSlope (q t) (dq t)) (modelBend (q x) (dq x) b) x := by
  have he := (pair_derivative h' h).const_mul 2
  rw [mul_add, Box.pair_self, add_comm] at he
  exact he

theorem V_second (h : ∀ᶠ y in 𝓝 x, HasDerivAt q (dq y) y) (h' : HasDerivAt dq b x) :
    deriv (deriv (fun t => Box.V (q t))) x = modelBend (q x) (dq x) b := by
  have he : deriv (fun t => Box.V (q t)) =ᶠ[𝓝 x] (fun t => modelSlope (q t) (dq t)) :=
    h.mono fun y hy => (V_derivative hy).deriv
  rw [he.deriv_eq]
  exact (V_slope_derivative h.self_of_nhds h').deriv

variable [NeZero n]

theorem slope_bound (hm : n = 2*m) (hn : 128 ≤ n) {q b : Fin n → ℝ}
    (hq : ∀ i, |q i| ≤ 1.8) :
    modelSlope q b ≤ 0.63 * 1.8 * mean (fun i => |b i|) := by
  rw [modelSlope, ← mean_T, ← mean_mul]
  apply mean_le
  intro i
  have ht : |Box.T q i| ≤ 0.63 * 1.8 := by
    subst n
    let _ : NeZero m := ⟨by omega⟩
    exact T_sup hn q (by norm_num) (rms_of_sup (by norm_num) hq).sq i
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem bend_bound (hm : n = 2*m) (hn : 128 ≤ n) {q a b : Fin n → ℝ}
    (hq : ∀ i, |q i| ≤ 1.8) (ha : Frozen.RMS a 0.35)
    (hb : mean (fun i => |b i|) ≤ 0.225) : modelBend q a b < 0.29 := by
  refine Frozen.energy_curvature (by norm_num : (0 : ℝ) ≤ 0.35) le_rfl hb ?_
  unfold modelBend
  linarith only [slope_bound hm hn (b := b) hq, V_bound (show Even n from ⟨m, by omega⟩) hn a,
    ha.sq]

theorem V_curvature (hm : n = 2*m) (hn : 128 ≤ n)
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt q (dq y) y) (h' : HasDerivAt dq b x)
    (hq : ∀ i, |q x i| ≤ 1.8) (ha : Frozen.RMS (dq x) 0.35)
    (hb : mean (fun i => |b i|) ≤ 0.225) :
    deriv (deriv (fun t => Box.V (q t))) x < 0.29 := by
  rw [V_second h h']
  exact bend_bound hm hn hq ha hb

end Erdos1045.Tail
