module

public import Diameter.Defs
public import Diameter.EvenContact
public import Diameter.EvenFixedSmooth
public import Diameter.TailDelta
import Diameter.BuildAfterBoxSupportPair

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Filter
open scoped Topology

variable {n m : ℕ} [NeZero n] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ q : X → Fin n → ℝ} {v : X → ZMod n → ℂ} {t : X}

theorem smooth_D (hθ : ContDiffAt ℝ 2 θ t) (i : Fin n) :
    ContDiffAt ℝ 2 (fun u => D (θ u) i) t := by
  have hi := contDiffAt_pi.mp hθ i
  have hj := contDiffAt_pi.mp hθ (i+1)
  unfold D Frozen.applied Tail.omegaField
  exact contDiffAt_const.mul (contDiffAt_const.add
    ((contDiffAt_const.mul (hj.sub hi)).div_const _)).cos

theorem smooth_h (hθ : ContDiffAt ℝ 2 θ t) (i : Fin n) :
    ContDiffAt ℝ 2 (fun u => h (θ u) i) t :=
  ((contDiffAt_pi.mp hθ i).add (contDiffAt_pi.mp hθ (i+1))).div_const 2

theorem smooth_p (hv : ContDiffAt ℝ 2 v t) (hq : ContDiffAt ℝ 2 q t) :
    ContDiffAt ℝ 2 (fun u => p (v u) (q u)) t := by
  have hJ : ContDiffAt ℝ 2 (fun u => Tail.J n (q u)) t :=
    (Tail.J n).contDiff.contDiffAt.comp t hq
  have hT : ContDiffAt ℝ 2 (fun u => Tail.transverseL n (v u)) t :=
    (Tail.transverseL n).contDiff.contDiffAt.comp t hv
  exact hJ.add hT

theorem smooth_r (s : Fin n → Bool) (hv : ContDiffAt ℝ 2 v t)
    (hq : ContDiffAt ℝ 2 q t) (i : Fin n) :
    ContDiffAt ℝ 2 (fun u => r s (v u) (q u) i) t :=
  contDiffAt_const.mul (contDiffAt_pi.mp (smooth_p hv hq) i)

namespace Data

variable (hd : Data m (θ t) (v t)) (s : Fin n → Bool)
  (hθ : ContDiffAt ℝ 2 θ t) (hv : ContDiffAt ℝ 2 v t)

include hd hθ hv

theorem smooth_rhs (hq : ContDiffAt ℝ 2 q t) (hb : ∀ i, |q t i| ≤ 1.8) :
    ContDiffAt ℝ 2 (fun u => rhs s (θ u) (v u) (q u)) t := by
  apply contDiffAt_pi.mpr
  intro i
  have hG := Box.Chart.Domain.smooth (D := fun u => D (θ u) i) (h := fun u => h (θ u) i)
    (r := fun u => r s (v u) (q u) i) (x := t) (hd.domain s hb i)
    (smooth_D hθ i) (smooth_h hθ i) (smooth_r s hv hq i)
  exact (contDiffAt_const.mul hG).div_const _

variable [CompleteSpace X]

theorem solution :
    ContDiffAt ℝ 2 (fun u => solve s (θ u) (v u)) t ∧
    ∀ᶠ u in 𝓝 t, solve s (θ u) (v u) = rhs s (θ u) (v u) (solve s (θ u) (v u)) := by
  apply Cube.parametric (F := fun z : X × (Fin n → ℝ) => rhs s (θ z.1) (v z.1) z.2)
    (t := t) (hd.cube s)
  intro x hx
  exact smooth_rhs (θ := fun z : X × (Fin n → ℝ) => θ z.1)
    (v := fun z => v z.1) (q := Prod.snd) (t := (t,x)) hd s
    (hθ.comp _ contDiffAt_fst) (hv.comp _ contDiffAt_fst) contDiffAt_snd ((box_iff x).mp hx)

theorem smooth : ContDiffAt ℝ 2 (fun u => solve s (θ u) (v u)) t :=
  (hd.solution s hθ hv).1

theorem eventually_eq :
    ∀ᶠ u in 𝓝 t, solve s (θ u) (v u) = rhs s (θ u) (v u) (solve s (θ u) (v u)) :=
  (hd.solution s hθ hv).2

theorem eventually_E :
    ∀ᶠ u in 𝓝 t, ∀ i,
      |Box.Chart.E (D (θ u) i) (h (θ u) i) (r s (v u) (solve s (θ u) (v u)) i)| ≤ 2 := by
  apply eventually_all.mpr
  intro i
  let f (u : X) := Box.Chart.E (D (θ u) i) (h (θ u) i) (r s (v u) (solve s (θ u) (v u)) i)
  have hf : ContDiffAt ℝ 2 f t := ((smooth_D hθ i).mul (smooth_h hθ i).sin).add
    (smooth_r s hv (hd.smooth s hθ hv) i)
  have hft : |f t| < 2 :=
    (hd.domain s (fun j => (hd.bound s j).le) i).E_bound.trans_lt (by norm_num)
  filter_upwards [hf.continuousAt.abs.eventually (gt_mem_nhds hft)] with u hu
  exact le_of_lt hu

end Data

end Erdos1045.EvenContact
