module

public import Diameter.FiltersForm
public import Diameter.FiltersSector
public import Diameter.FiltersOdd
import Diameter.BuildGroup0271

@[expose] public section

namespace Erdos1045.Filters

/-- Rational comparison data for a closed interval of the first harmonic. -/
structure Band (α : Type) where
  lo : α
  hi : α
  K : α
  t : α
  e : α
  o : α
  v : α
  x : α
  g : α
  s : α
  F : α
  d : α
  h : α
  L : α
  U : α
  c : α
  l : α
  k : α
  u : α
  w : α
  rho : α
  A : α
  B : α
  C : α
  alpha : α
  beta : α
  eta : α
  twice : α
  target : α

namespace Band

def cast (q : Band ℚ) : Band ℝ :=
  ⟨q.lo, q.hi, q.K, q.t, q.e, q.o, q.v, q.x, q.g, q.s, q.F, q.d, q.h, q.L, q.U, q.c, q.l, q.k, q.u, q.w, q.rho, q.A, q.B, q.C, q.alpha, q.beta, q.eta, q.twice, q.target⟩

def testForm (q : Band ℚ) (N : ℚ) : Form ℚ :=
  ⟨q.A, q.B, q.C, q.alpha, q.beta, q.eta,
    q.alpha + q.t*q.o, q.beta+q.v, q.eta+N*q.hi, q.F^2/2,
    q.twice*(1+q.t)+q.s, q.twice*q.x*1.253, q.twice*q.x*0.708,
    q.g*((q.o^2+0.011*1.031^2)/6.27), q.g*(1.003*1.031/N),
    q.g*(1.003*6.284/4/N^2)⟩

noncomputable def form (q : Band ℝ) (N : ℝ) : Form ℝ :=
  ⟨q.A, q.B, q.C, q.alpha, q.beta, q.eta,
    q.alpha + q.t*q.o, q.beta+q.v, q.eta+N*q.hi, q.F^2/2,
    q.twice*(1+q.t)+q.s, q.twice*q.x*1.253, q.twice*q.x*0.708,
    q.g*((q.o^2+0.011*1.031^2)/6.27), q.g*(1.003*1.031/N),
    q.g*(1.003*6.284/4/N^2)⟩

structure Valid (q : Band ℝ) (n : ℕ) (G H τ δ b R L : ℝ) : Prop where
  lo₀ : 0 ≤ q.lo
  order : q.lo ≤ q.hi
  stop : q.hi ≤ 1.572
  positive : 0 ≤ G
  second : 0 ≤ H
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
  operator : H^2*(1.572^2-q.lo^2) ≤ q.g^2
  slope : G*1.572*q.o*(n:ℝ)/2 ≤ q.s
  F₀ : 0 ≤ q.F
  fourth : ((n:ℝ)*q.x)^2*(q.K*G/2*(1.572^2-q.hi^2)+q.hi^2/2) ≤ q.F^2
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
  goal : q.target+0.3 ≤ L ∨ q.target ≤ (n:ℝ)^2*(0.245-G*(1.572^2-q.lo^2)/2)
  pass : (q.form n).Pass q.target

def check (q : Band ℚ) (n : ℕ) (G H τ δ b R L : ℚ) : Bool :=
  let N := (n:ℚ)
  (q.testForm N).test q.target &&
  decide (0 ≤ q.lo ∧
    q.lo ≤ q.hi ∧
    q.hi ≤ 1.572 ∧
    0 ≤ G ∧
    0 ≤ H ∧
    q.K ≤ 1.567 ∧
    q.K*G ≤ 1 ∧
    τ ≤ 0.057) &&
  decide (τ+δ ≤ 0.088 ∧
    0 ≤ δ ∧
    τ ≤ q.t*(1-τ^2/2) ∧
    0 ≤ q.t ∧
    q.t ≤ 0.06 ∧
    0.501*(τ+δ) ≤ q.e ∧
    0 ≤ q.e ∧
    q.e < 1) &&
  decide (0 ≤ q.o ∧
    8 ≤ N*q.o^2 ∧
    0 ≤ q.v ∧
    0.92*N ≤ q.v^2 ∧
    1.111^2 * (1.572^2 + 2*q.hi^2) ≤ (N*q.x)^2 ∧
    0 ≤ q.g ∧
    H^2*(1.572^2-q.lo^2) ≤ q.g^2 ∧
    G*1.572*q.o*N/2 ≤ q.s) &&
  decide (0 ≤ q.F ∧
    (N*q.x)^2*(q.K*G/2*(1.572^2-q.hi^2)+q.hi^2/2) ≤ q.F^2 ∧
    q.x < 1 ∧
    0 ≤ q.x ∧
    0 ≤ q.d ∧
    q.d^2+q.x^2 ≤ 1 ∧
    b ≤ 1 ∧
    1-(1-b^2/2)*q.d+b*q.x ≤ q.h) &&
  decide (0 ≤ q.L ∧
    q.L < 1 ∧
    q.L*(1-q.x+2*R) ≤ 3*(1-q.x) ∧
    0 < q.U ∧
    q.h*(1+q.L)^2 ≤ (1-q.L)*((q.U+q.L)*(2-q.h)-2*(1+q.L)) ∧
    q.U < q.c ∧
    (q.l*(1-q.x^2)^2+q.c*q.x^2)*(q.c+q.L) ≤ q.L*q.c ∧
    q.U*q.c ≤ (q.k*(1-q.x^2)^2-q.c*q.x^2)*(q.c-q.U)) &&
  decide (1 ≤ q.K ∧
    N ≤ (q.K-1)*(2*(N-4)) ∧
    0 ≤ q.u ∧
    0 ≤ q.w ∧
    q.u/2 ≤ q.C ∧
    0 < q.w-q.u*q.K-q.B ∧
    (q.u*(q.K-1))^2*G ≤ (q.w-q.u*q.K-q.B)*(2*q.C-(q.w+q.u*q.K)*G) ∧
    q.w-q.u = q.l) &&
  decide (q.u+q.w = q.k ∧
    0 ≤ q.l ∧
    q.l ≤ q.k ∧
    0 ≤ q.rho ∧
    N*q.l+(N-2)*q.k-2*(N-1) ≤ 4*(N-2)*q.rho ∧
    q.A+q.rho+q.k*q.t^2+0.73*(q.k-q.l)*q.t ≤ q.l ∧
    0 ≤ q.twice ∧
    2*q.F ≤ q.twice*(1-q.x^2)) &&
  decide (q.o+1.006*δ*N*1.031/6.27+q.e*q.t*q.o ≤ (1-q.e)*q.alpha ∧
    q.e*q.v ≤ (1-q.e)*q.beta ∧
    q.e*N*q.hi ≤ (1-q.e)*q.eta) &&
  decide (q.target+0.3 ≤ L ∨ q.target ≤ N^2*(0.245-G*(1.572^2-q.lo^2)/2))

set_option maxHeartbeats 1500000 in
theorem sound {q : Band ℚ} {n : ℕ} {G H τ δ b R L : ℚ}
    (hc : q.check n G H τ δ b R L = true) :
    q.cast.Valid n G H τ δ b R L := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩,⟨h8,h9,h10,h11,h12,h13,h14,h15⟩⟩,⟨h16,h17,h18,h19,h20,h21,h22,h23⟩⟩,⟨h24,h25,h26,h27,h28,h29,h30,h31⟩⟩,⟨h32,h33,h34,h35,h36,h37,h38,h39⟩⟩,⟨h40,h41,h42,h43,h44,h45,h46,h47⟩⟩,⟨h48,h49,h50,h51,h52,h53,h54,h55⟩⟩,⟨h56,h57,h58⟩⟩,hgoal⟩ := hc
  have p0 := (Rat.cast_le (K := ℝ)).mpr h0
  have p1 := (Rat.cast_le (K := ℝ)).mpr h1
  have p2 := (Rat.cast_le (K := ℝ)).mpr h2
  have p3 := (Rat.cast_le (K := ℝ)).mpr h3
  have p4 := (Rat.cast_le (K := ℝ)).mpr h4
  have p5 := (Rat.cast_le (K := ℝ)).mpr h5
  have p6 := (Rat.cast_le (K := ℝ)).mpr h6
  have p7 := (Rat.cast_le (K := ℝ)).mpr h7
  have p8 := (Rat.cast_le (K := ℝ)).mpr h8
  have p9 := (Rat.cast_le (K := ℝ)).mpr h9
  have p10 := (Rat.cast_le (K := ℝ)).mpr h10
  have p11 := (Rat.cast_le (K := ℝ)).mpr h11
  have p12 := (Rat.cast_le (K := ℝ)).mpr h12
  have p13 := (Rat.cast_le (K := ℝ)).mpr h13
  have p14 := (Rat.cast_le (K := ℝ)).mpr h14
  have p15 := (Rat.cast_lt (K := ℝ)).mpr h15
  have p16 := (Rat.cast_le (K := ℝ)).mpr h16
  have p17 := (Rat.cast_le (K := ℝ)).mpr h17
  have p18 := (Rat.cast_le (K := ℝ)).mpr h18
  have p19 := (Rat.cast_le (K := ℝ)).mpr h19
  have p20 := (Rat.cast_le (K := ℝ)).mpr h20
  have p21 := (Rat.cast_le (K := ℝ)).mpr h21
  have p22 := (Rat.cast_le (K := ℝ)).mpr h22
  have p23 := (Rat.cast_le (K := ℝ)).mpr h23
  have p24 := (Rat.cast_le (K := ℝ)).mpr h24
  have p25 := (Rat.cast_le (K := ℝ)).mpr h25
  have p26 := (Rat.cast_lt (K := ℝ)).mpr h26
  have p27 := (Rat.cast_le (K := ℝ)).mpr h27
  have p28 := (Rat.cast_le (K := ℝ)).mpr h28
  have p29 := (Rat.cast_le (K := ℝ)).mpr h29
  have p30 := (Rat.cast_le (K := ℝ)).mpr h30
  have p31 := (Rat.cast_le (K := ℝ)).mpr h31
  have p32 := (Rat.cast_le (K := ℝ)).mpr h32
  have p33 := (Rat.cast_lt (K := ℝ)).mpr h33
  have p34 := (Rat.cast_le (K := ℝ)).mpr h34
  have p35 := (Rat.cast_lt (K := ℝ)).mpr h35
  have p36 := (Rat.cast_le (K := ℝ)).mpr h36
  have p37 := (Rat.cast_lt (K := ℝ)).mpr h37
  have p38 := (Rat.cast_le (K := ℝ)).mpr h38
  have p39 := (Rat.cast_le (K := ℝ)).mpr h39
  have p40 := (Rat.cast_le (K := ℝ)).mpr h40
  have p41 := (Rat.cast_le (K := ℝ)).mpr h41
  have p42 := (Rat.cast_le (K := ℝ)).mpr h42
  have p43 := (Rat.cast_le (K := ℝ)).mpr h43
  have p44 := (Rat.cast_le (K := ℝ)).mpr h44
  have p45 := (Rat.cast_lt (K := ℝ)).mpr h45
  have p46 := (Rat.cast_le (K := ℝ)).mpr h46
  have p47 := (Rat.cast_inj (α := ℝ)).mpr h47
  have p48 := (Rat.cast_inj (α := ℝ)).mpr h48
  have p49 := (Rat.cast_le (K := ℝ)).mpr h49
  have p50 := (Rat.cast_le (K := ℝ)).mpr h50
  have p51 := (Rat.cast_le (K := ℝ)).mpr h51
  have p52 := (Rat.cast_le (K := ℝ)).mpr h52
  have p53 := (Rat.cast_le (K := ℝ)).mpr h53
  have p54 := (Rat.cast_le (K := ℝ)).mpr h54
  have p55 := (Rat.cast_le (K := ℝ)).mpr h55
  have p56 := (Rat.cast_le (K := ℝ)).mpr h56
  have p57 := (Rat.cast_le (K := ℝ)).mpr h57
  have p58 := (Rat.cast_le (K := ℝ)).mpr h58
  push_cast at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55 p56 p57 p58
  refine ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, ⟨p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39⟩, ⟨p40,p41,p42,p43,p44,p45,p46⟩, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, ?_, ?_⟩
  · rcases hgoal with l | r
    · have h := (Rat.cast_le (K := ℝ)).mpr l
      push_cast at h
      exact .inl h
    · have h := (Rat.cast_le (K := ℝ)).mpr r
      push_cast at h
      exact .inr h
  · have e : (q.testForm (n:ℚ)).cast = q.cast.form (n:ℝ) := by
      unfold testForm Form.cast cast form
      push_cast
      rfl
    rw [← e]
    exact Form.sound ht

end Band
end Erdos1045.Filters
