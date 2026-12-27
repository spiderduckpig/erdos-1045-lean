module

public import Diameter.Defs
public import Diameter.EvenFixed
public import Diameter.BoxChart
public import Diameter.TailControls

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

variable {n : ℕ} [NeZero n]

def D (θ : Fin n → ℝ) (i : Fin n) := 2 * Real.cos (Frozen.applied n (Tail.omegaField θ i))
def h (θ : Fin n → ℝ) (i : Fin n) := (θ i + θ (i+1))/2
def σ (s : Fin n → Bool) (i : Fin n) := if s i then (1:ℝ) else -1
def p (v : ZMod n → ℂ) (q : Fin n → ℝ) := Tail.J n q + Tail.transverse v
def r (s : Fin n → Bool) (v : ZMod n → ℂ) (q : Fin n → ℝ) (i : Fin n) := σ s i * Frozen.eps n * p v q i
def rhs (s : Fin n → Bool) (θ : Fin n → ℝ) (v : ZMod n → ℂ) (q : Fin n → ℝ) (i : Fin n) := σ s i * Box.Chart.G (D θ i) (h θ i) (r s v q i) / Frozen.eps n
def solve (s : Fin n → Bool) (θ : Fin n → ℝ) (v : ZMod n → ℂ) := root 1.8 (rhs s θ v)
structure Data (m : ℕ) (θ : Fin n → ℝ) (v : ZMod n → ℂ) : Prop where
  hm : n = 2*m
  hn : 128 ≤ n
  lower : ∀ i, 2 - D θ i ≤ 11 / (n:ℝ)^2
  angle : ∀ i, |h θ i| ≤ 34.4 * Frozen.kappa n / (n:ℝ)^2
  free : Tail.Free v m
  W : Real.sqrt (Spectral.V (Tail.edgeReal v)) ≤ 5/n

variable {m : ℕ} {θ : Fin n → ℝ} {v : ZMod n → ℂ} {q : Fin n → ℝ}

omit [NeZero n] in
theorem abs_σ (s : Fin n → Bool) (i : Fin n) : |σ s i| = 1 := by
  simp only [σ]
  split <;> norm_num

theorem Data.domain (hd : Data m θ v) (s : Fin n → Bool) (hq : ∀ i, |q i| ≤ 1.8)
    (i : Fin n) : Box.Chart.Domain (n:ℝ) (D θ i) (h θ i) (r s v q i) := by
  refine Box.Chart.Domain.of_eps hd.hn ?_ (hd.lower i) (hd.angle i) ?_
  · unfold D
    linarith only [Real.cos_le_one (Frozen.applied n (Tail.omegaField θ i))]
  · have he := Frozen.eps_pos hd.hn
    rw [r, abs_mul, abs_mul, abs_σ, one_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (hd.free.p_box hd.hm hd.hn hd.W hq i) he.le

end Erdos1045.EvenContact
