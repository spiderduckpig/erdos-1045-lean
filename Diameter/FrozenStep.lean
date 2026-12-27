module

public import Diameter.Frozen
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

/-- Order, angle norm, free norm, radial and first harmonic norms, two model energies,
and the word deficit already multiplied by the square of the order. -/
structure State where
  n : ℝ
  S : ℝ
  W : ℝ
  Q : ℝ
  P : ℝ
  V : ℝ
  B : ℝ
  d : ℝ

/-- A rectangular enclosure. The optional refinement uses the deficit bound 50. -/
structure Region where
  s : ℝ
  w : ℝ
  p : ℝ
  v : ℝ
  sharp : Bool

structure Inside (a : State) (b : Region) : Prop where
  angle : a.S ≤ b.s
  free : a.W ≤ b.w
  first : a.P ≤ b.p
  energy : b.v ≤ a.V
  loss : b.sharp = true → a.d ≤ 50

/-- A sector or disk test and the bounds used in both energy comparisons. -/
structure Row where
  box : Region
  initial : Bool
  useWord : Bool
  q : ℝ
  X : ℝ
  F : ℝ
  L : ℝ
  K : ℝ
  lam : ℝ

/-- The harmonic upper bound is allowed to grow as the square root of the order. -/
def kappa (n : ℝ) := Real.sqrt (n / 128)

theorem kappa_one {n : ℝ} (hn : 128 ≤ n) : 1 ≤ kappa n := by
  apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ n / 128)).mpr
  linarith

theorem kappa_scale {n : ℝ} (hn : 128 ≤ n) : 128 * kappa n ≤ n := by
  have he : kappa n ^ 2 = n / 128 := Real.sq_sqrt (by linarith : 0 ≤ n / 128)
  nlinarith only [he, kappa_one hn, sq_nonneg (kappa n - 1)]

theorem kappa_order {n : ℝ} (hn : 128 ≤ n) : (128 * kappa n) * kappa n = n := by
  have he : kappa n ^ 2 = n / 128 := Real.sq_sqrt (by linarith : 0 ≤ n / 128)
  linarith only [he]

structure Ready (a : State) (r : Row) : Prop extends Inside a r.box where
  scaled : r.initial = false → kappa a.n * a.S ≤ r.box.s

namespace Row

variable (r : Row)

def scale (n : ℝ) := if r.initial then 128 * kappa n else n

theorem scale_range {n : ℝ} (hn : 128 ≤ n) :
    128 ≤ 128 * kappa n ∧ 128 * kappa n ≤ r.scale n ∧ r.scale n ≤ n := by
  refine ⟨by linarith only [kappa_one hn], ?_⟩
  unfold scale
  split
  · exact ⟨le_rfl, kappa_scale hn⟩
  · exact ⟨kappa_scale hn, le_rfl⟩
def t := 4.32 * r.box.s / 128
def sec := 1 / (1 - r.t ^ 2 / 2)
def D := 1.571 + 2 * r.box.s + 0.64 * r.box.s ^ 2
def x := r.X / 128

/-- A quadratic test for the square root in the amplitude estimate. -/
def amp := r.q * (1 - r.t ^ 2 / 2) -
  4.32 * r.box.s * (r.box.p / 128 + 0.0815 * r.box.w)
def ampSq := 1.571 ^ 2 +
  (1 + 0.32 * 1.571 + 0.64 * r.box.s + 0.1024 * r.box.s ^ 2) * 8 * r.box.s ^ 2 / 128
def size := r.sec * r.D +
  r.sec * 4.32 * r.box.s * (1.415 * r.box.p / 128 + 0.653 * r.box.w) + 1.415 * r.box.p

def massV := r.q ^ 2 / 2 - (1 / 0.251 - 1.52) * r.box.v
def massP := 1.52 * 0.251 * r.q ^ 2 / 2 + r.box.p ^ 2 / 2

def Sector : Prop :=
  r.L * (1 + 3.6 / (1 - r.x)) ≤ 3 ∧
  (1 - r.L) * ((r.K + r.L) * (2 - 0.057) - 2 * (1 + r.L)) >
    0.057 * (1 + r.L) ^ 2

def rad := 0.64 * r.box.s + r.t + 0.653 * r.box.w
def Disk : Prop :=
  r.rad < 1 - r.x ∧
  2 * r.rad ≤ 3 * (1 - r.x - r.rad) * (1 - r.L) ∧
  2 * r.rad ≤ 3 * (1 - r.x - r.rad) * (r.K - 1)

def ell := (r.L * r.lam / (r.lam + r.L) - r.lam * r.x ^ 2) / (1 - r.x ^ 2) ^ 2
def kap := (r.K * r.lam / (r.lam - r.K) + r.lam * r.x ^ 2) / (1 - r.x ^ 2) ^ 2
def corr := (1 - 1 / 128) * (1 - r.t ^ 2 / 12) - (r.ell + r.kap) / 2

/-- Numeric hypotheses for using the comparisons. -/
structure Valid : Prop where
  s₀ : 0 ≤ r.box.s
  w₀ : 0 ≤ r.box.w
  p₀ : 0 ≤ r.box.p
  t₁ : r.t ≤ 0.078
  q₀ : 0 ≤ r.q
  x₀ : 0 ≤ r.x
  x₁ : r.x ≤ 0.065
  F₀ : 0 ≤ r.F
  start : r.initial = true → 2.05 ≤ r.q ∧ 8.3 ≤ r.X ∧ r.useWord = false
  next : r.initial = false → 0 ≤ r.amp ∧ r.ampSq ≤ r.amp ^ 2 ∧ r.size ≤ r.X
  mass : r.X ^ 2 * r.massV ≤ r.F ^ 2 ∨ r.X ^ 2 * r.massP ≤ r.F ^ 2
  low : 0 < r.L
  unit : r.L < 1
  high : 1 < r.K
  pen : r.K < r.lam
  pos : 0 < r.ell
  sign : r.corr ≤ 0
  scalar : r.Sector ∨ r.Disk
  signed : r.useWord = true → r.box.s < 0.5 ∧ r.box.w < 0.3 ∧ r.t < 0.02

/-- Coefficients in the upper log comparison. -/
def A := r.ell * (1 - r.t ^ 2) - r.kap * r.t ^ 2 - r.ell * r.t * 0.714 -
  2 * r.kap * r.t * 0.505 + 0.509 * r.corr
def B := r.ell - 0.26 * (r.kap - r.ell)
def P := 2 * r.F * (1 + 1.4 * r.t) / (1 - r.x ^ 2)
def Q := 2 * r.F * r.x * 1.234 / (1 - r.x ^ 2)
def R := 0.9 + r.F ^ 2 / (2 * (1 - r.x ^ 2))

def upper (y z : ℝ) := form r.A r.B 0 r.P r.Q r.R y z

/-- Coefficients bounding n times the rms discrepancy from the signed field. -/
def p₂ := r.box.p + r.t * r.q
def peak := (1.415 * r.box.p + r.t * r.X) / 128 + 0.653 * r.box.w
def a₁ := (1 + 0.32 * r.box.s) * 0.25 +
  0.51 * r.D * 1.01 * r.t / 128 + 4.32 * r.sec * r.box.p / 128
def a₂ := (4.32 * r.sec * r.box.s + 1.58 * r.peak) * 0.0815
def a₃ := 1.58 * r.peak * r.p₂
def diff := r.a₁ * r.box.s + r.a₂ * r.box.w + r.a₃ / 128

def G := 0.63 * (if r.useWord then 1.571 else r.q)
def alpha := if r.useWord then 1 - 4 * r.box.s / 3.14 else 0
def slope := if r.useWord then (if r.box.sharp then (2.46 : ℝ) else 2.80)
  else 6.29 * 0.355 * r.q
def theta := 1.28 / 128 + 0.51 * r.D * (2 * 0.509) / 128 ^ 2
def mix := r.sec * 1.01

/-- Support error with the two extra terms in the signed comparison. -/
def error (y z : ℝ) :=
  r.slope * y + r.G * (r.theta * y ^ 2 + r.mix * y * (r.box.p + 0.0815 * z)) +
    if r.useWord then
      r.G * 1.58 * (r.p₂ + 0.0815 * z) ^ 2 +
      0.251 / 2 * (r.a₁ * y + r.a₂ * z + r.a₃) ^ 2
    else 0

def A' := r.A - r.G * r.theta - if r.useWord then 0.251 / 2 * r.a₁ ^ 2 else 0
def B' := r.B - if r.useWord then r.G * 1.58 * 0.0815 ^ 2 + 0.251 / 2 * r.a₂ ^ 2 else 0
def C' := r.G * r.mix * 0.0815 + if r.useWord then 0.251 * r.a₁ * r.a₂ else 0
def P' := r.P + r.G * r.mix * r.box.p + r.slope +
  if r.useWord then 0.251 * r.a₁ * r.a₃ else 0
def Q' := r.Q + if r.useWord then
  2 * r.G * 1.58 * 0.0815 * r.p₂ + 0.251 * r.a₂ * r.a₃ else 0
def R' := r.R + if r.useWord then r.G * 1.58 * r.p₂ ^ 2 + 0.251 / 2 * r.a₃ ^ 2 else 0

def combined (y z : ℝ) := form r.A' r.B' r.C' r.P' r.Q' r.R' y z

theorem combined_eq (y z : ℝ) : r.combined y z = r.upper y z + r.error y z := by
  unfold combined upper error A' B' C' P' Q' R' form
  split <;> ring

end Row

/-- Geometric and spectral inputs, separated from the finite bootstrap. -/
structure Inputs (a : State) : Prop where
  order : 128 ≤ a.n
  angle₀ : 0 ≤ a.S
  free₀ : 0 ≤ a.W
  radial₀ : 0 ≤ a.Q
  loss₀ : 0 ≤ a.d
  trial : 0.256 ≤ a.B
  spectral : a.V ≤ 0.251 / 2 * (a.Q ^ 2 - a.P ^ 2)
  amplitude : ∀ r : Row, r.Valid → Ready a r → a.Q ≤ r.q
  log : ∀ r : Row, r.Valid → Ready a r →
    (r.scale a.n) ^ 2 * (a.B - a.V) ≤ r.upper (r.scale a.n * a.S) (r.scale a.n * a.W)
  support : ∀ r : Row, r.Valid → Ready a r →
    r.alpha * a.d ≤ (r.scale a.n) ^ 2 * (a.B - a.V) +
      r.error (r.scale a.n * a.S) (r.scale a.n * a.W)
  discrepancy : ∀ r : Row, r.Valid → Ready a r → r.useWord = true →
    a.d < 27 → a.P ≤ 25 / 128 + r.diff

namespace Row

variable {a : State} {r : Row} {Y Z : ℝ}

theorem scale_ge (r : Row) (ha : Inputs a) : 128 ≤ r.scale a.n := by
  exact (r.scale_range ha.order).1.trans (r.scale_range ha.order).2.1

theorem loss (ha : Inputs a) (hr : r.Valid) (hb : Ready a r) :
    r.alpha * a.d ≤ r.combined (r.scale a.n * a.S) (r.scale a.n * a.W) := by
  rw [combined_eq]
  exact (ha.support r hr hb).trans (add_le_add (ha.log r hr hb) le_rfl)

theorem energy (ha : Inputs a) (hr : r.Valid) (hb : Ready a r) {v : ℝ}
    (hv : v ≤ 0.256) (hB : 0 < r.B) (hD : 0 < det r.A r.B 0)
    (hM : top r.A r.B 0 r.P r.Q r.R < det r.A r.B 0 * (128 ^ 2 * (0.256 - v))) :
    v ≤ a.V := by
  have he := (ha.log r hr hb).trans_lt (form_lt hB hD hM)
  by_contra! h
  have hn := scale_ge r ha
  have h₁ : 128 ^ 2 * (0.256 - v) ≤ (r.scale a.n) ^ 2 * (a.B - a.V) := by
    have := ha.trial
    have h₂ : 0.256 - v ≤ a.B - a.V := by linarith
    have h₃ := sub_nonneg.mpr hv
    gcongr
  exact he.not_ge h₁

theorem first_mode (ha : Inputs a) (hr : r.Valid) (hb : Ready a r) {v p : ℝ}
    (hv : v ≤ a.V) (hp : 0 ≤ p) (hc : 0.251 / 2 * (r.q ^ 2 - p ^ 2) ≤ v) : a.P ≤ p := by
  have hQ := pow_le_pow_left₀ ha.radial₀ (ha.amplitude r hr hb) 2
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0 < a.P + p by linarith)
  linarith only [hh, hQ, ha.spectral, hv, hc]

theorem bounds (ha : Inputs a) (hr : r.Valid) (hb : Ready a r)
    (hα : 0 ≤ r.alpha) (h : Ellipse r.A' r.B' r.C' r.P' r.Q' r.R' Y Z) :
    r.scale a.n * a.S < Y ∧ r.scale a.n * a.W < Z :=
  h.bounds ((mul_nonneg hα ha.loss₀).trans (loss ha hr hb))

theorem deficit (ha : Inputs a) (hr : r.Valid) (hb : Ready a r)
    (hα : 0 < r.alpha) (h : Ellipse r.A' r.B' r.C' r.P' r.Q' r.R' Y Z)
    {d : ℝ} (hm : top r.A' r.B' r.C' r.P' r.Q' r.R' < det r.A' r.B' r.C' * (r.alpha * d)) :
    a.d < d :=
  h.loss_lt hα (loss ha hr hb) hm

end Row

end Erdos1045.Frozen
