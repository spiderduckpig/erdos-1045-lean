module

public import Diameter.WordRephase
public import Diameter.TailDelta
public import Diameter.TailRecover
public import Mathlib.Topology.Order.LocalExtr

/-!
# Local maxima along a moving contact graph

Only the pairs already attaining the diameter must remain constrained.
Strict slack and injectivity persist by continuity near the endpoint.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Tail Filter Secant
open scoped Topology

variable {n m : ℕ} [NeZero n] [NeZero m] {a : ℝ}

omit [NeZero n] in
theorem feasible_near {f : ℝ → Fin n → ℂ} (hf : ContinuousAt f a)
    (hz : Feasible (f a))
    (ha : ∀ᶠ t in 𝓝 a, ∀ i j, ‖f a i - f a j‖ = 2 → ‖f t i - f t j‖ ≤ 2) :
    ∀ᶠ t in 𝓝 a, Feasible (f t) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  rcases (hz i j).eq_or_lt with h | h
  · exact ha.mono fun t ht => ht i j h
  have hi := (tendsto_pi_nhds.mp hf) i
  have hj := (tendsto_pi_nhds.mp hf) j
  exact ((hi.sub hj).norm.eventually (eventually_lt_nhds h)).mono fun _ ht => ht.le

theorem localMax_ratios {f : ℝ → ZMod n → ℂ}
    (hf : ContinuousAt (fun t => f t ∘ ZMod.finEquiv n) a)
    (hz : Optimal (f a ∘ ZMod.finEquiv n))
    (ha : ∀ᶠ t in 𝓝 a, Feasible (f t ∘ ZMod.finEquiv n)) :
    IsLocalMax (fun t => ∑ p, 2 * Real.log ‖ratios (f t) p‖) a := by
  have hp : ∀ᶠ t in 𝓝 a, 0 < Δ (f t ∘ ZMod.finEquiv n) :=
    ((continuous_Δ n).continuousAt.comp hf).eventually (eventually_gt_nhds hz.Δ_pos)
  filter_upwards [hp, ha] with t ht hfeas
  have hi : Function.Injective (f t) := by
    intro i j
    obtain ⟨i, rfl⟩ := (ZMod.finEquiv n).surjective i
    obtain ⟨j, rfl⟩ := (ZMod.finEquiv n).surjective j
    exact fun he => congrArg _ (Δ_pos_iff.mp ht he)
  rw [EvenTrial.log_ratios _ hi, EvenTrial.log_ratios_optimal _ hz]
  exact Real.log_le_log (div_pos ht (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) n))
    (div_le_div_of_nonneg_right (Δ_le_M hfeas) (by positivity))

theorem positions_continuous {θ q : ℝ → Fin n → ℝ} {v : ℝ → ZMod n → ℂ}
    (ht : ContinuousAt θ a) (hq : ContinuousAt q a) (hv : ContinuousAt v a) :
    ContinuousAt (fun t => positions (θ t) (q t) (v t) ∘ ZMod.finEquiv n) a := by
  apply continuousAt_pi.mpr
  intro i
  simp only [Function.comp_apply, positions, grid_apply]
  have ht' : ContinuousAt (fun t => θ t i) a := continuousAt_pi.mp ht i
  have hv' : ContinuousAt (fun t => v t (ZMod.finEquiv n i)) a :=
    continuousAt_pi.mp hv _
  have hq' : ContinuousAt (fun t => complete n (q t) (ZMod.finEquiv n i)) a :=
    continuousAt_pi.mp ((complete n).continuous.continuousAt.comp hq) _
  exact continuousAt_const.mul ((ht'.ofReal.mul continuousAt_const).cexp) |>.add (hq'.add hv')

variable {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool} {X : ZMod (2 * m) → ℂ}

theorem Contacts.positions_eq {θ q : Fin (2 * m) → ℝ} {v : ZMod (2 * m) → ℂ}
    (hc : Contacts s z) (hn : 3 ≤ 2 * m) (ht : θ = rephase (matchDirection z))
    (hs : Split (rotated (matchDirection z) (grid (center z))) X v m)
    (hq : q = radial (rotated (matchDirection z) (grid (center z)))) (i : Fin (2 * m)) :
    positions θ q v (ZMod.finEquiv _ i) =
      spin (mean (matchDirection z)) * z i - X 0 := by
  rw [hc.rephased_point, hs.restore rfl hn, positions, grid_apply, EvenTrial.w_fin, ht, hq, cis]
  ring

theorem localMax_delta {θ q : ℝ → Fin (2 * m) → ℝ} {v : ℝ → ZMod (2 * m) → ℂ}
    (hn : 3 ≤ 2 * m) (hz : Optimal z) (hc : Contacts s z)
    (ht : θ a = rephase (matchDirection z))
    (hs : Split (rotated (matchDirection z) (grid (center z))) X (v a) m)
    (hq : q a = radial (rotated (matchDirection z) (grid (center z))))
    (htc : ContinuousAt θ a) (hqc : ContinuousAt q a) (hvc : ContinuousAt v a)
    (ha : ∀ᶠ t in 𝓝 a, ∀ i j, Adj s i j →
      ‖(positions (θ t) (q t) (v t) ∘ ZMod.finEquiv _) i -
       (positions (θ t) (q t) (v t) ∘ ZMod.finEquiv _) j‖ = 2) :
    IsLocalMax (fun t => ∑ p, 2 * Real.log ‖1 + delta (θ t) (q t) (v t) p‖) a := by
  let f := fun t => positions (θ t) (q t) (v t)
  have hd : SameDistances z (f a ∘ ZMod.finEquiv _) := by
    intro i j
    simp only [f, Function.comp_apply, hc.positions_eq hn ht hs hq,
      sub_sub_sub_cancel_right, ← mul_sub, norm_mul, norm_spin, one_mul]
  have hf := positions_continuous htc hqc hvc
  have ho := hd.optimal hz
  simp_rw [one_add_delta]
  refine localMax_ratios hf ho (feasible_near hf ho.1 ?_)
  exact ha.mono fun t ht i j hij => (ht i j (((hd.contacts hc) i j).mp hij)).le

end Erdos1045.Word
