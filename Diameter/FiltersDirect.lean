module

public import Diameter.FiltersPriced

@[expose] public section

namespace Erdos1045.Filters.Band

def direct (q : Band ℚ) (n : ℕ) (G τ δ b R : ℚ) : Bool :=
  let N := (n:ℚ)
  (q.testForm N).test q.target &&
  decide (0 ≤ q.lo ∧
    q.lo ≤ q.hi ∧
    q.hi ≤ 1.572 ∧
    0 ≤ G ∧
    q.K ≤ 1.567 ∧
    q.K*G ≤ 1 ∧
    τ ≤ 0.057 ∧
    τ+δ ≤ 0.088) &&
  decide (0 ≤ δ ∧
    τ ≤ q.t*(1-τ^2/2) ∧
    0 ≤ q.t ∧
    q.t ≤ 0.06 ∧
    0.501*(τ+δ) ≤ q.e ∧
    0 ≤ q.e ∧
    q.e < 1 ∧
    0 ≤ q.o) &&
  decide (8 ≤ N*q.o^2 ∧
    0 ≤ q.v ∧
    0.92*N ≤ q.v^2 ∧
    1.111^2 * (1.572^2 + 2*q.hi^2) ≤ (N*q.x)^2 ∧
    0 ≤ q.g ∧
    0 ≤ q.F ∧
    q.x < 1 ∧
    0 ≤ q.x) &&
  decide (0 ≤ q.d ∧
    q.d^2+q.x^2 ≤ 1 ∧
    b ≤ 1 ∧
    1-(1-b^2/2)*q.d+b*q.x ≤ q.h ∧
    0 ≤ q.L ∧
    q.L < 1 ∧
    q.L*(1-q.x+2*R) ≤ 3*(1-q.x) ∧
    0 < q.U) &&
  decide (q.h*(1+q.L)^2 ≤ (1-q.L)*((q.U+q.L)*(2-q.h)-2*(1+q.L)) ∧
    q.U < q.c ∧
    (q.l*(1-q.x^2)^2+q.c*q.x^2)*(q.c+q.L) ≤ q.L*q.c ∧
    q.U*q.c ≤ (q.k*(1-q.x^2)^2-q.c*q.x^2)*(q.c-q.U) ∧
    1 ≤ q.K ∧
    N ≤ (q.K-1)*(2*(N-4)) ∧
    0 ≤ q.u ∧
    0 ≤ q.w) &&
  decide (q.u/2 ≤ q.C ∧
    0 < q.w-q.u*q.K-q.B ∧
    (q.u*(q.K-1))^2*G ≤ (q.w-q.u*q.K-q.B)*(2*q.C-(q.w+q.u*q.K)*G) ∧
    q.w-q.u = q.l ∧
    q.u+q.w = q.k ∧
    0 ≤ q.l ∧
    q.l ≤ q.k ∧
    0 ≤ q.rho) &&
  decide (N*q.l+(N-2)*q.k-2*(N-1) ≤ 4*(N-2)*q.rho ∧
    q.A+q.rho+q.k*q.t^2+0.73*(q.k-q.l)*q.t ≤ q.l ∧
    0 ≤ q.twice ∧
    2*q.F ≤ q.twice*(1-q.x^2) ∧
    q.o+1.006*δ*N*1.031/6.27+q.e*q.t*q.o ≤ (1-q.e)*q.alpha ∧
    q.e*q.v ≤ (1-q.e)*q.beta ∧
    q.e*N*q.hi ≤ (1-q.e)*q.eta)

set_option maxHeartbeats 1500000 in
theorem direct_sound {q : Band ℚ} {n : ℕ} {G τ δ b R : ℚ}
    (hc : q.direct n G τ δ b R = true) :
    q.cast.Priced n G τ δ b R := by
  simp only [direct, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩,⟨h8,h9,h10,h11,h12,h13,h14,h15⟩⟩,⟨h16,h17,h18,h19,h20,h21,h22,h23⟩⟩,⟨h24,h25,h26,h27,h28,h29,h30,h31⟩⟩,⟨h32,h33,h34,h35,h36,h37,h38,h39⟩⟩,⟨h40,h41,h42,h43,h44,h45,h46,h47⟩⟩,⟨h48,h49,h50,h51,h52,h53,h54⟩⟩ := hc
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
  have p14 := (Rat.cast_lt (K := ℝ)).mpr h14
  have p15 := (Rat.cast_le (K := ℝ)).mpr h15
  have p16 := (Rat.cast_le (K := ℝ)).mpr h16
  have p17 := (Rat.cast_le (K := ℝ)).mpr h17
  have p18 := (Rat.cast_le (K := ℝ)).mpr h18
  have p19 := (Rat.cast_le (K := ℝ)).mpr h19
  have p20 := (Rat.cast_le (K := ℝ)).mpr h20
  have p21 := (Rat.cast_le (K := ℝ)).mpr h21
  have p22 := (Rat.cast_lt (K := ℝ)).mpr h22
  have p23 := (Rat.cast_le (K := ℝ)).mpr h23
  have p24 := (Rat.cast_le (K := ℝ)).mpr h24
  have p25 := (Rat.cast_le (K := ℝ)).mpr h25
  have p26 := (Rat.cast_le (K := ℝ)).mpr h26
  have p27 := (Rat.cast_le (K := ℝ)).mpr h27
  have p28 := (Rat.cast_le (K := ℝ)).mpr h28
  have p29 := (Rat.cast_lt (K := ℝ)).mpr h29
  have p30 := (Rat.cast_le (K := ℝ)).mpr h30
  have p31 := (Rat.cast_lt (K := ℝ)).mpr h31
  have p32 := (Rat.cast_le (K := ℝ)).mpr h32
  have p33 := (Rat.cast_lt (K := ℝ)).mpr h33
  have p34 := (Rat.cast_le (K := ℝ)).mpr h34
  have p35 := (Rat.cast_le (K := ℝ)).mpr h35
  have p36 := (Rat.cast_le (K := ℝ)).mpr h36
  have p37 := (Rat.cast_le (K := ℝ)).mpr h37
  have p38 := (Rat.cast_le (K := ℝ)).mpr h38
  have p39 := (Rat.cast_le (K := ℝ)).mpr h39
  have p40 := (Rat.cast_le (K := ℝ)).mpr h40
  have p41 := (Rat.cast_lt (K := ℝ)).mpr h41
  have p42 := (Rat.cast_le (K := ℝ)).mpr h42
  have p43 := (Rat.cast_inj (α := ℝ)).mpr h43
  have p44 := (Rat.cast_inj (α := ℝ)).mpr h44
  have p45 := (Rat.cast_le (K := ℝ)).mpr h45
  have p46 := (Rat.cast_le (K := ℝ)).mpr h46
  have p47 := (Rat.cast_le (K := ℝ)).mpr h47
  have p48 := (Rat.cast_le (K := ℝ)).mpr h48
  have p49 := (Rat.cast_le (K := ℝ)).mpr h49
  have p50 := (Rat.cast_le (K := ℝ)).mpr h50
  have p51 := (Rat.cast_le (K := ℝ)).mpr h51
  have p52 := (Rat.cast_le (K := ℝ)).mpr h52
  have p53 := (Rat.cast_le (K := ℝ)).mpr h53
  have p54 := (Rat.cast_le (K := ℝ)).mpr h54
  push_cast at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54
  refine ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, ⟨p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35⟩, ⟨p36,p37,p38,p39,p40,p41,p42⟩, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, ?_⟩
  have e : (q.testForm (n:ℚ)).cast = q.cast.form (n:ℝ) := by
    unfold testForm Form.cast cast form
    push_cast
    rfl
  rw [← e]
  exact Form.sound ht

end Erdos1045.Filters.Band
