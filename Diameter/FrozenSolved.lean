module

public import Diameter.Defs
public import Diameter.FrozenHessian
public import Diameter.FrozenAccelRMS
public import Diameter.BoxAngle
public import Diameter.EvenContactDeriv
public import Diameter.TailCurveUnit

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean J)
open Erdos1045.Spectral (V)
open Box.Chart (D₁ D₂ h₁ D₁_sup D₁_rms D₂_rms D₂_mean h₁_sup h₁_rms)
open EvenContact (p solve abs_σ)

variable {m : ℕ} [NeZero m] {θ η : Fin (2*m) → ℝ} {v w : ZMod (2*m) → ℂ} {x : ℝ}

/-- Uniform derivative control on the implicit radial coordinates along a normalized line. -/
theorem solve_derivatives (s : Fin (2*m) → Bool)
    (hd : EvenContact.Data m (θ + x • η) (v + x • w))
    (hθ : ∀ i, (θ + x • η) (i + Word.half m) = (θ + x • η) i)
    (hη : ∀ i, η (i + Word.half m) = η i) (hz : mean η = 0)
    (hs : aS (θ + x • η) ≤ 8 / ((2*m:ℕ):ℝ)) (hw : Tail.Free w m)
    (hunit : aS η ^ 2 + (√(V (Tail.edgeReal w))) ^ 2 = 1) :
    let q := fun t : ℝ => solve s (θ + t • η) (v + t • w)
    RMS (deriv q x) 0.35 ∧ RMS (deriv (deriv q) x) 1.10 ∧
    mean (fun i => |deriv (deriv q) x i|) ≤ 0.225 := by
  let q := fun t : ℝ => solve s (θ + t • η) (v + t • w)
  let P := p w (deriv q x)
  let Y := J (2*m) (deriv (deriv q) x)
  have hn := hd.hn
  obtain ⟨hu, hb⟩ := Tail.unit_bounds hunit
  have h₁ := h₁_rms θ x hn hη hz hu
  have h₂ := h₁_sup θ x hn hη hz hu
  have h₃ := D₁_rms hn hθ hs hu
  have h₄ := D₁_sup hn hθ hη hs hu
  have ha := rates hn
  have hc := hd.domain s (fun j => (hd.bound s j).le)
  have hq : RMS (deriv q x) 0.35 := speed_rms rfl hn hw hb h₃ h₁
    (fun i => ha.first_partial (hc i) (abs_σ s i) (hd.first_eq s i))
  obtain ⟨hp, hm⟩ := speed_p rfl hn hw hb hq
  have ht := small_rms hn h₃ h₁ h₂ hp
  have hh : ∀ i, |deriv (deriv q) x i| ≤ accelBound (2*m : ℕ) (eps (2*m)) (D₂ θ η x i)
      (D₁ θ η x i) (Box.Chart.h₁ θ η x i) (P i) (Y i) :=
    fun i => ha.second_partial (hc i) (abs_σ s i) (h₄ i) (hd.second_eq s i)
  have hk := accel_rms hn (D₂_rms θ x hη hu) h₂ hp hm ht hh
  exact ⟨hq, hk, accel_mean hn (D₂_mean θ x hu) h₁ hp ht hk hh⟩

end Erdos1045.Frozen
