module

public import Diameter.FourierExtract
public import Diameter.FourierReplayAll
public import Diameter.RegularGrid
public import Diameter.SecantRectangle

/-!
# The complete family of scalar inequalities for the finite dual bounds

Every even order from 16 to 126 is covered, including both targets at each
stage. The initial zero entropy code selects the unrestricted radius cap.
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

open Cone Perimeter

variable {n j k : ℕ}

theorem grid_valid (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n) : GridValid n where
  s_holds _ hj := Ticks.two_holds (RegularGrid.S_spec he hn hu hj)
  c_holds _ hj := Ticks.two_holds (RegularGrid.C_spec he hn hu hj)
  s_pos _ hj := RegularGrid.S_pos he hn hu hj

theorem valid (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n) (hj : j < Plain.stages n)
    (isU : Bool) (hk : k ∈ layers n) :
    let w := (Plain.input n j isU).real
    Scalar (w.x n k) (w.i n k) (w.e n k) (w.t n k (RegularGrid.price n) isU)
      (Dual.capRadius n k (Plain.prev n j true)) (Dual.capHeight (Plain.angle n j k)) := by
  have hg := grid_valid hn hu he
  obtain ⟨hw,hb,hc⟩ := replay_get (replay_all hn hu he) hj isU hk
  exact Secant.Rectangle.sound (x_holds _ _ _) (i_holds _ _ _)
    (e_holds (by omega) hg hw _) (t_holds (by omega) hg hw _ isU)
    (radius_holds hg hk _) (height_holds hb) hc

end Erdos1045.Spectral.Prices
