module

public import Diameter.ConvexSmallSound
public import Diameter.ConvexSmallTest
public import Diameter.OddScale

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Perimeter SmallCaps

variable {n k s : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- A centered direction bound from entropy and alignment alone. -/
theorem angle_of_sufficient {D U b L : ℝ} (hn : 16 ≤ n)
    (ho : BoundaryOrder z) (hi : Function.Injective z) (hf : Feasible z) (hg : Word.Gauge z)
    (hk : k ∈ layers n) (hd : deficit z ≤ D) (hu : V z 1 1 ≤ U)
    (hb : 0 < b) (hbπ : b < π/2) (hL : 0 < L) (ht : Sufficient n k D U b L)
    (i : Fin n) : |(ratio z k i).arg| < b := by
  have hn₂ : 2 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs : OddCase.sideRadius z ≤ radiusTop n := by
    rw [radiusTop, one_div]
    exact OddCase.sideRadius_le hn₂ ho hf
  have ha : edgeAngle z / (n : ℝ) ≤ deviationTop n D := by
    rw [edge_eq hn₂, deviationTop, pow_two]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hs le_rfl) (by positivity)) hd) hn'.le
  have hr : 1 - D / ((n : ℝ)*n) ≤ ‖Spectral.hat (z ∘ (ZMod.finEquiv n).symm) 1‖ := by
    rw [deficit_eq_hat hg, pow_two] at hd
    rw [sub_le_comm, le_div_iff₀ (by positivity), mul_comm]
    exact hd
  have h₀ := control hn₂ hi hg
  have he : EdgeControl z (regular n) U (deviationTop n D)
      (‖Spectral.hat (z ∘ (ZMod.finEquiv n).symm) 1‖) (OddCase.sideRadius z) :=
    ⟨h₀.base, h₀.pos, h₀.entropy.trans hu, h₀.deviation.trans ha, h₀.length, h₀.mean⟩
  exact control_test hn hk he hs hr hb hbπ hL ht i

/-- All nonzero angle entries for the finite induction. Deficit and entropy refer
to the output of the preceding stage. -/
theorem angle_of_small (hn : 16 ≤ n) (hn₁ : n ≤ 126) (he : Even n)
    (ho : BoundaryOrder z) (hi : Function.Injective z) (hf : Feasible z) (hg : Word.Gauge z)
    (hk : k ∈ layers n) (hs : 0 < s)
    (hd : deficit z ≤ (SmallCaps.D n (s-1) : ℝ)/10000)
    (hu : V z 1 1 ≤ (SmallCaps.U n (s-1) : ℝ)/10000)
    (hb : 0 < SmallCaps.b n s k) (i : Fin n) :
    |(ratio z k i).arg| ≤ (SmallCaps.b n s k : ℝ)/100 := by
  obtain ⟨hL,hbπ,ht⟩ := Band.sound hn hk hb (verified hn hn₁ he hs hb)
  exact (angle_of_sufficient hn ho hi hf hg hk hd hu (by positivity) hbπ hL ht i).le

end Erdos1045.Cone

