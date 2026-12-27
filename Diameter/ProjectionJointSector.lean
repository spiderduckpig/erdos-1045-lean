module

public import Diameter.ProjectionPenalty
public import Diameter.SecantJointData

/-!
# Sector matrix shared by the sign words of a fixed order

The coupling of the normal increment with the prescribed sign row is
polarized into three squares. This leaves a sum of eight rank-one terms
per slot, two difference energies, and the global gauge.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix.Joint

open Secant.Joint (scaled ticks)

structure Weights (α : Type) where
  t : α
  r : α
  dr : α
  p : α
  q : α
  dt : α
  f : α
  mix : α

variable {m : ℕ} [NeZero m]

def data (m : ℕ) [NeZero m] : SectorData m :=
  Secant.data (fun _ => false) (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta 0
    (Secant.epsilon m) (Secant.cosine m) 0

def prices (n ρ χ α c d q : ℝ) : Weights ℝ where
  t := 2 * 0.6 * n * ρ^2 + (2/n*c*n^2/0.4) * α^2 - (n-1)
  r := -(2 * 0.6 * n) - (n-1)
  dr := (2/n*c/0.03) * χ^2
  p := (2/n*c/0.57) * χ^2
  q := 2/n*(q-d)
  dt := 2/n*(c*d/(c-d))
  f := 2/n*(q^2/(c-d)+q)
  mix := -(2/n*q)

def jointPrices (m : ℕ) [NeZero m] : Weights ℝ :=
  prices (2*m) (data m).ρ (data m).χ (data m).α
    (scaled (ticks m).c) (scaled (ticks m).d) (scaled (ticks m).q)

def jointRows (m : ℕ) [NeZero m] : Rows m (Index m) :=
  let A := Secant.rows Secant.grid Secant.mid (Secant.epsilon m)
  ⟨fun i => yRow (A.R i), fun i => yRow (A.T i),
    fun i => yRow (A.Q i), fun i => yRow (A.P i)⟩

def site (w : Weights ℝ) (i : Fin m) : Mat (Index m) :=
  let A := jointRows m
  w.t • square (A.T i) + w.r • square (A.R i) +
    w.dr • square (omegaRow (2*m : ℕ) A.R i) +
    w.p • square (A.P i + pRow i) + w.q • square (A.Q i) +
    w.dt • square (omegaRow (2*m : ℕ) A.T i) +
    w.f • square (fRow i) + w.mix • square (A.Q i + fRow i)

def sector (m : ℕ) [NeZero m] : Mat (Index m) :=
  let A := jointRows m
  let D := data m
  (∑ i, site (jointPrices m) i) +
    (D.k^2 • energyMatrix D.W A.T - energyMatrix D.W A.R) -
    gaugeMatrix (yRow (translation (2*m) false)) (yRow (translation (2*m) true)) A.T

theorem site_symm (w : Weights ℝ) (i : Fin m) : Sym (site w i) := by
  unfold site
  repeat' first | apply Sym.add | apply Sym.smul | apply Sym.sq

theorem sector_symm (m : ℕ) [NeZero m] : Sym (sector m) :=
  ((Sym.sum fun _ _ => site_symm _ _).add
    ((Sym.smul _ (Sym.energy _ _)).sub (Sym.energy _ _))).sub (Sym.gauge _ _ _)

private theorem site_identity (n ρ χ α c d q T R dR P Q dT f : ℝ) :
    let w := prices n ρ χ α c d q
    w.t * T^2 + w.r * R^2 + w.dr * dR^2 + w.p * P^2 + w.q * Q^2 +
      w.dt * dT^2 + w.f * f^2 + w.mix * (Q+f)^2 =
    2 * 0.6 * n * (ρ^2 * T^2 - R^2) +
      (2/n) * (c * (α^2 * n^2 / 0.4 * T^2 + χ^2 / 0.03 * dR^2 + χ^2 / 0.57 * P^2)
        - d * Q^2 + c*d/(c-d) * dT^2 - 2*q*f*Q + q^2/(c-d)*f^2) -
      (n-1) * (R^2+T^2) := by
  dsimp only [prices]
  ring

theorem quad_sector (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ) :
    let R := Secant.radial Secant.grid y
    let T := Secant.tangent Secant.grid y
    let t := ticks m
    quad (sector m) (vector y x g s) =
      Secant.Joint.sector (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta
        (scaled t.c) (scaled t.d) (scaled t.q) R T
        (Secant.normal Secant.mid (Secant.epsilon m) y)
        (Secant.transverse Secant.mid (Secant.epsilon m) y)
        (fun i => Secant.Joint.amp m * s i) (Secant.Joint.freq g) -
        (2*(m:ℝ)-1) * (∑ i, (R i ^ 2 + T i ^ 2)) - Secant.gauge y T := by
  have hre := (lin_yRow y x g s (translation (2*m) false)).trans (lin_translation_re y)
  have him := (lin_yRow y x g s (translation (2*m) true)).trans (lin_translation_im y)
  simp only [sector, quad_minus, quad_plus, quad_gaugeMatrix _ _ _ y _ hre him,
    quad_finset_sum, site, quad_plus, quad_smul, quad_square, quad_energyMatrix, lin_omegaRow,
    lin_add, lin_fRow, lin_pRow, jointRows, lin_yRow, Secant.lin_R, Secant.lin_T,
    Secant.lin_Q, Secant.lin_P, jointPrices, Nat.cast_mul, Nat.cast_ofNat, site_identity]
  simp only [Secant.Joint.sector, data, Secant.data, Secant.energyError, zero_mul, zero_div,
    add_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Erdos1045.SecantMatrix.Joint
