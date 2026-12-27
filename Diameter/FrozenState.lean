module

public import Diameter.Defs
public import Diameter.FrozenAngularProof
public import Diameter.FrozenGreen
public import Diameter.TailGauge

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (grid mean edgeReal first ratios Pair Split)
open Erdos1045.Spectral (V angleField)
open Word (matchDirection)
open Secant (center diameter)

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}
  {X v : ZMod (2 * m) → ℂ} {τ : ℝ}

/-- The state measured directly on the vertices and a splitting of their centers. -/
def state (z : Fin (2 * m) → ℂ) (s : Fin (2 * m) → Bool) (v : ZMod (2 * m) → ℂ) : State where
  n := ((2 * m : ℕ) : ℝ)
  S := aS (matchDirection z)
  W := √(V (edgeReal v))
  Q := √(mean (fun i => (data z s).q i ^ 2))
  P := √2 * ‖first (data z s).q‖
  V := Box.V (data z s).q
  B := Box.score (Word.canonical m)
  d := Box.loss s

def frame (z : Fin (2 * m) → ℂ) (hs : Split (grid (center z)) X v m) :=
  Tail.frame rfl (diameter_period z) hs

theorem state_W (z : Fin (2 * m) → ℂ) (s : Fin (2 * m) → Bool) (v : ZMod (2 * m) → ℂ) :
    (state z s v).W ^ 2 = V (edgeReal v) := Real.sq_sqrt (Erdos1045.Spectral.V_nonneg _)

theorem state_P (z : Fin (2 * m) → ℂ) (s : Fin (2 * m) → Bool) (v : ZMod (2 * m) → ℂ) :
    (state z s v).P ^ 2 = 2 * ‖first (Tail.radial (grid (center z)))‖ ^ 2 :=
  Tail.first_square_of_sqrt rfl

theorem state_P₀ (z : Fin (2 * m) → ℂ) (s : Fin (2 * m) → Bool) (v : ZMod (2 * m) → ℂ) :
    0 ≤ (state z s v).P := by change 0 ≤ √2 * ‖first (data z s).q‖; positivity

def forced (hn : 128 ≤ 2 * m) (s : Fin (2 * m) → Bool)
    (hs : Split (grid (center z)) X v m) : Center (state z s v) (data z s) (frame z hs) where
  z := X
  re := hs.first_sup rfl (by omega) (state_P₀ z s v) (state_P z s v)
  im := by
    intro i
    change Tail.edgeImag X i = -grid (Tail.radial (grid (center z))) i
    rw [Tail.grid_radial, neg_neg, hs.q]
  chord := fun i => ⟨i.val.1, i.val.2, rfl⟩

theorem frame_angular (hc : Word.Contacts s z) (hs : Split (grid (center z)) X v m) :
    (frame z hs).Z = ratios (angleField (grid (matchDirection z))) := by
  change ratios (fun i => grid (diameter z) i - Erdos1045.Spectral.w i) = _
  rw [diameter_direction z hc]
  rfl

theorem frame_ratio (hs : Split (grid (center z)) X v m) (p : Pair (2 * m)) :
    1 + (frame z hs).X p + ((frame z hs).Z p + (frame z hs).U p) = ratios (grid z) p := by
  rw [vertex_split z]
  exact Tail.frame_sum rfl (diameter_period z) hs p

theorem frame_opt (hz : Optimal z) (hs : Split (grid (center z)) X v m) :
    (frame z hs).objective = Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ) ^ (2 * m)) := by
  apply Tail.frame_optimal rfl (diameter_period z) hs
  rw [← vertex_split z, grid_comp]
  exact hz

theorem field_data (hn : 128 ≤ 2 * m) (hc : Word.Contacts s z) (hf : Feasible z)
    (ha : AngleData (matchDirection z) τ) (hs : Split (grid (center z)) X v m) :
    FieldData (state z s v) (data z s) where
  order := rfl
  angle := (aS_sq _).ge
  slots := slots hn hc hf ha.upper
  radial := (Real.sq_sqrt (show 0 ≤ mean (fun i => (data z s).q i ^ 2) by
    unfold mean; positivity)).symm
  omega := ha.omega_rms
  omegaMax := Tail.omega_sup _ ha.period (aS₀ _) (aS_sq _).ge
  mid := ha.mid_sq
  midMax := by
    intro i
    have hn₀ : 0 < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    apply (ha.midpoint_le i).trans
    exact (le_div_iff₀ hn₀).mpr (by rw [mul_comm]; exact ha.scaled)
  transverse := hs.transverse_rms rfl hn (state_P₀ z s v) (state_P z s v)
    (Real.sqrt_nonneg _) (state_W z s v)
  transMax := hs.transverse_sup rfl hn (state_P₀ z s v) (state_P z s v)
    (Real.sqrt_nonneg _) (state_W z s v)

end Erdos1045.Frozen
