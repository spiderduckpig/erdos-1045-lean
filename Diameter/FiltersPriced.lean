module

public import Diameter.FiltersBand
public import Diameter.FiltersInput
public import Diameter.FrozenRMS

@[expose] public section

noncomputable section

namespace Erdos1045.Filters.Band

structure Priced (q : Band ℝ) (n : ℕ) (G τ δ b R : ℝ) : Prop where
  lo₀ : 0 ≤ q.lo
  order : q.lo ≤ q.hi
  stop : q.hi ≤ 1.572
  positive : 0 ≤ G
  pair : q.K ≤ 1.567
  mass : q.K*G ≤ 1
  small : τ ≤ 0.057
  angles : τ+δ ≤ 0.088
  delta : 0 ≤ δ
  ratio : τ ≤ q.t*(1-τ^2/2)
  t₀ : 0 ≤ q.t
  t₁ : q.t ≤ 0.06
  tangent : 0.501*(τ+δ) ≤ q.e
  e₀ : 0 ≤ q.e
  e₁ : q.e < 1
  o₀ : 0 ≤ q.o
  diff : 8 ≤ (n:ℝ)*q.o^2
  v₀ : 0 ≤ q.v
  free : 0.92*(n:ℝ) ≤ q.v^2
  peak : 1.111^2 * (1.572^2 + 2*q.hi^2) ≤ ((n:ℝ)*q.x)^2
  g₀ : 0 ≤ q.g
  F₀ : 0 ≤ q.F
  disk : DiskPrice b R q.x q.d q.h q.L q.U q.c q.l q.k
  odd : OddPrice n q.K G q.u q.w q.B q.C
  lower : q.w-q.u = q.l
  upper : q.u+q.w = q.k
  l₀ : 0 ≤ q.l
  ordered : q.l ≤ q.k
  correction : 0 ≤ q.rho
  corr : (n:ℝ)*q.l+((n:ℝ)-2)*q.k-2*((n:ℝ)-1) ≤ 4*((n:ℝ)-2)*q.rho
  angular : q.A+q.rho+q.k*q.t^2+0.73*(q.k-q.l)*q.t ≤ q.l
  co₀ : 0 ≤ q.twice
  co : 2*q.F ≤ q.twice*(1-q.x^2)
  ys : q.o+1.006*δ*(n:ℝ)*1.031/6.27+q.e*q.t*q.o ≤ (1-q.e)*q.alpha
  zs : q.e*q.v ≤ (1-q.e)*q.beta
  cs : q.e*(n:ℝ)*q.hi ≤ (1-q.e)*q.eta
  pass : (q.form n).Pass q.target

theorem Valid.priced {q : Band ℝ} {n : ℕ} {G H τ δ b R L : ℝ}
    (h : q.Valid n G H τ δ b R L) : q.Priced n G τ δ b R :=
  ⟨h.lo₀, h.order, h.stop, h.positive, h.pair, h.mass, h.small, h.angles, h.delta, h.ratio, h.t₀, h.t₁, h.tangent, h.e₀, h.e₁, h.o₀, h.diff, h.v₀, h.free, h.peak, h.g₀, h.F₀, h.disk, h.odd, h.lower, h.upper, h.l₀, h.ordered, h.correction, h.corr, h.angular, h.co₀, h.co, h.ys, h.zs, h.cs, h.pass⟩

structure Effective (q : Band ℝ) {n : ℕ} [NeZero n] (s : Fin n → Bool) (P : ℝ) : Prop where
  high : P ≤ q.hi
  fourth : ((n:ℝ)*q.x)^2*(q.K*Box.score s+P^2/2) ≤ q.F^2
  operator : ∀ i, |Box.T (Box.field s) i| ≤ q.g
  slope : ∀ t : Fin n → ℝ, ∀ S : ℝ, 0 ≤ S →
    Frozen.RMS t (1.031*S/n) → Frozen.RMS (Tail.omegaField t) (q.o*S) →
    (n:ℝ)*Tail.mean (fun i => Sample.potential s i * Tail.omegaField t i) ≤ q.s*S

end Erdos1045.Filters.Band
