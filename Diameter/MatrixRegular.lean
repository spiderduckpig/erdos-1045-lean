module

public import Diameter.MatrixParameters
public import Diameter.SecantRegular
import Diameter.BuildAfterMatrixFastPoly

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure.Regular

/-- Rounding grid for the transcendental inputs before polynomial evaluation. -/
def den : ℕ := 10^25

theorem den_pos : 0 < den := by decide

def phase (n j t : ℕ) : CQI :=
  (CQI.cisPi ((j : ℚ) / n) t).round den

theorem phase_holds (n j t : ℕ) : (phase n j t).Holds (Spectral.phase n j) := by
  have h := (CQI.holds_cisPi ((j : ℚ) / n) t).round den den_pos
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    show (j : ℝ) / n * Real.pi = Real.pi * j / n by ring] at h
  exact h

variable {n m : ℕ}

def vertices (t : ℕ) (i : Fin n) : CQI :=
  (phase n i.val t * phase n i.val t).round den

theorem vertices_hold [NeZero n] (t : ℕ) (i : Fin n) :
    (vertices t i).Holds (Secant.grid i) := by
  rw [Secant.grid_phase]
  exact ((phase_holds _ _ _).mul (phase_holds _ _ _)).round den den_pos

def midpoints (t : ℕ) (i : Fin m) : CQI :=
  (vertices t (Secant.slot i) * phase (2*m) 1 t).round den

theorem midpoints_hold [NeZero m] (t : ℕ) (i : Fin m) :
    (midpoints t i).Holds (Secant.mid i) :=
  ((vertices_hold t _).mul (phase_holds _ _ _)).round den den_pos

def eps (m t : ℕ) : QI := ((phase (2*m) 1 t).im / QI.point m).round den

def cos (m t : ℕ) : QI := (phase (2*m) 1 t).re

theorem phase_first (m t : ℕ) :
    (phase (2*m) 1 t).re.Holds (Secant.cosine m) ∧
      (phase (2*m) 1 t).im.Holds (Real.sin (Secant.step m)) := by
  have h := phase_holds (2*m) 1 t
  simp only [Spectral.phase, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat, CQI.Holds,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
  exact h

theorem eps_holds (m t : ℕ) [NeZero m] : (eps m t).Holds (Secant.epsilon m) := by
  have hm : (QI.point m).Away := Or.inl (by
    change (0 : ℚ) < m
    exact_mod_cast NeZero.pos m)
  have h : (QI.point m).Holds (m : ℝ) := by simpa using QI.holds_point (m : ℚ)
  exact (((phase_first m t).2).div h hm).round den den_pos

def measurements (m t : ℕ) [NeZero m] : RowBoxes m (Coord (2*m)) :=
  frameRows (vertices t) (midpoints t) (eps m t)

theorem measurements_hold (m t : ℕ) [NeZero m] (h : (eps m t).Away) :
    (measurements m t).Holds (Secant.rows Secant.grid Secant.mid (Secant.epsilon m)) :=
  frameRows_hold (vertices_hold t) (midpoints_hold t) (eps_holds m t) h

def parameters (m t : ℕ) (τ δ a₀ v : ℚ) : Parameters :=
  ⟨QI.point τ, QI.point δ, QI.point a₀, eps m t, cos m t, QI.point v⟩

theorem parameters_hold (m t : ℕ) [NeZero m] (τ δ a₀ v : ℚ) :
    (parameters m t τ δ a₀ v).Holds τ δ a₀ (Secant.epsilon m) (Secant.cosine m) v :=
  ⟨QI.holds_point _, QI.holds_point _, QI.holds_point _, eps_holds m t,
    (phase_first m t).1, QI.holds_point _⟩

def rounded (B : SectorBoxes m) : SectorBoxes m where
  ρ := B.ρ.round den
  k := B.k.round den
  χ := B.χ.round den
  α := B.α.round den
  W i j := (B.W i j).round den
  σ := B.σ

theorem rounded_holds {B : SectorBoxes m} {D : SectorData m} (h : B.Holds D) :
    (rounded B).Holds D :=
  ⟨h.rho.round den den_pos, h.k.round den den_pos, h.chi.round den den_pos,
    h.alpha.round den den_pos, fun i j hji => (h.W i j hji).round den den_pos, h.sign⟩

variable [NeZero m]

def coefficients (s : Fin (2*m) → Bool) (t : ℕ) (τ δ a₀ v : ℚ) : SectorBoxes m :=
  rounded ((parameters m t τ δ a₀ v).boxes s t den)

theorem coefficients_hold (s : Fin (2*m) → Bool) (t : ℕ) (τ δ a₀ v : ℚ)
    (h : (parameters m t τ δ a₀ v).Safe m t) :
    (coefficients s t τ δ a₀ v).Holds
      (Secant.data s τ δ a₀ (Secant.epsilon m) (Secant.cosine m) v) :=
  rounded_holds ((parameters_hold m t τ δ a₀ v).boxes s h den_pos)

end Erdos1045.SecantMatrix.Enclosure.Regular
