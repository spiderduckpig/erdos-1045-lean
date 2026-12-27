module

public import Diameter.Defs
public import Diameter.EvenContactSmooth
public import Diameter.TailLine
public import Diameter.BoxAngleDeriv

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Filter Frozen Box.Chart
open scoped Topology

variable {n m : ℕ} {x : ℝ} {q : ℝ → Fin n → ℝ}

theorem line_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : X) (x : ℝ) :
    ContDiffAt ℝ 2 (fun u : ℝ => a + u • b) x :=
  contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

/-- Differentiate a local identity between one coordinate and a scalar function twice. -/
theorem scalar_derivatives {i : Fin n} {f : ℝ → ℝ} {a b : ℝ}
    (hq : ContDiffAt ℝ 2 q x) (hf : ContDiffAt ℝ 2 f x)
    (he : ∀ᶠ u in 𝓝 x, a * q u i = b * f u) :
    a * deriv q x i = b * deriv f x ∧
    a * deriv (deriv q) x i = b * deriv (deriv f) x := by
  have hs : (fun u => a * deriv q u i) =ᶠ[𝓝 x] (fun u => b * deriv f u) := by
    filter_upwards [Tail.slope_near hq, Tail.slope_near hf, he.eventually_nhds] with u hu hv h
    exact ((hasDerivAt_pi.mp hu i).const_mul a).unique ((hv.const_mul b).congr_of_eventuallyEq h)
  exact ⟨hs.self_of_nhds, ((hasDerivAt_pi.mp (Tail.slope_slope hq) i).const_mul a).unique
    (((Tail.slope_slope hf).const_mul b).congr_of_eventuallyEq hs)⟩

variable [NeZero n] {θ η : Fin n → ℝ} {v w : ZMod n → ℂ}

theorem r_derivatives (s : Fin n → Bool) (v w : ZMod n → ℂ) (hq : ContDiffAt ℝ 2 q x)
    (i : Fin n) :
    deriv (fun u : ℝ => r s (v + u • w) (q u) i) x = σ s i * eps n * p w (deriv q x) i ∧
    deriv (deriv (fun u : ℝ => r s (v + u • w) (q u) i)) x =
      σ s i * eps n * Tail.J n (deriv (deriv q) x) i := by
  have hs : deriv (fun u : ℝ => r s (v + u • w) (q u) i) =ᶠ[𝓝 x]
      fun u => σ s i * eps n * p w (deriv q u) i := by
    filter_upwards [Tail.slope_near hq] with u hu
    have hd := (Tail.linear_derivative (Tail.J n) hu).add (Tail.free_curve_deriv v w u)
    exact ((hasDerivAt_pi.mp hd i).const_mul (σ s i * eps n)).deriv
  refine ⟨hs.self_of_nhds, ?_⟩
  rw [hs.deriv_eq]
  have hJ := Tail.linear_derivative (Tail.J n) (Tail.slope_slope hq)
  have hp := hJ.add_const (Tail.transverse w)
  exact ((hasDerivAt_pi.mp hp i).const_mul (σ s i * eps n)).deriv

namespace Data

variable (hd : Data m (θ + x • η) (v + x • w)) (s : Fin n → Bool)
include hd

theorem smooth_line :
    ContDiffAt ℝ 2 (fun u : ℝ => solve s (θ + u • η) (v + u • w)) x :=
  smooth (θ := fun u : ℝ => θ + u • η) (v := fun u : ℝ => v + u • w) (t := x)
    hd s (line_smooth θ η x) (line_smooth v w x)

theorem slot_derivatives (i : Fin n) :
    let q := fun u : ℝ => solve s (θ + u • η) (v + u • w)
    let f := fun u : ℝ => G (D (θ + u • η) i) (h (θ + u • η) i) (r s (v + u • w) (q u) i)
    eps n * deriv q x i = σ s i * deriv f x ∧
    eps n * deriv (deriv q) x i = σ s i * deriv (deriv f) x := by
  let q := fun u : ℝ => solve s (θ + u • η) (v + u • w)
  let d := fun u : ℝ => D (θ + u • η) i
  let a := fun u : ℝ => h (θ + u • η) i
  let b := fun u : ℝ => r s (v + u • w) (q u) i
  have hc : Domain n (d x) (a x) (b x) := hd.domain s (fun j => (hd.bound s j).le) i
  have hq : ContDiffAt ℝ 2 q x := hd.smooth_line s
  have hb : ContDiffAt ℝ 2 b x := smooth_r s (line_smooth v w x) hq i
  have hf := hc.smooth (D_smooth θ η i).contDiffAt (h_smooth θ η i).contDiffAt hb
  refine scalar_derivatives (i := i) hq hf ?_
  have he := eventually_eq (θ := fun u : ℝ => θ + u • η) (v := fun u : ℝ => v + u • w)
    (t := x) hd s (line_smooth θ η x) (line_smooth v w x)
  filter_upwards [he] with u hu
  have hu' : q u i = σ s i * G (d u) (a u) (b u) / eps n := congrFun hu i
  exact (mul_comm _ _).trans ((eq_div_iff (eps_pos hd.hn).ne').mp hu')

end Data

end Erdos1045.EvenContact
