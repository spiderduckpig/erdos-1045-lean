module

public import Diameter.PerimeterPrimitive
import Diameter.BuildAfterIntervalProofA

/-!
# Upper bounds for the three absolute integrals away from the origin

All nodes are fractions of a quarter turn. Adjacent intervals keep the same
signed primitive as long as the pointwise error stays below the tolerance.
The curvature estimates proved for patches justify this between the nodes.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2600000 in
theorem main_zero :
    area 0 (node 0.032) (π/2) ≤ A 0 (node 0.032) - (π/2 - 0/3) + 0.742 := by
  have h0 := patches_area (w := 0) (z := 1) (p := 0.032) (q := 0.0496489)
    (cs := []) (by norm_num) (by norm_num) (by decide +kernel)
  have a0 := A_low (w := 0) (p := 0.0496489) (v := 1.49862) (by decide +kernel)
  have h1 := patches_area (w := 0) (z := (-1)) (p := 0.0496489) (q := 0.4188874)
    (cs := [0.0727, 0.0958, 0.142, 0.2343, 0.3266]) (by norm_num) (by norm_num) (by decide +kernel)
  have e1 := area_add 0 (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.0496489) (by norm_num)) (node_mono (q := 0.4188874) (by norm_num))
    (node_le (by norm_num))
  have a1 := A_high (w := 0) (p := 0.4188874) (v := 1.763501) (by decide +kernel)
  have h2 := patches_area (w := 0) (z := 1) (p := 0.4188874) (q := 1)
    (cs := [0.4915, 0.5641, 0.7094, 0.8547, 0.9274]) (by norm_num) (by norm_num) (by decide +kernel)
  have e2 := area_add 0 (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.4188874) (by norm_num)) (node_mono (q := 1) (by norm_num))
    (node_le (by norm_num))
  have a2 := A_low (w := 0) (p := 1) (v := 1.359813) (by decide +kernel)
  simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofScientific, node_last] at *
  have hp := node_pos (p := 0.032) (by norm_num)
  linarith only [h0, a0, h1, e1, a1, h2, e2, a2, hp, Real.pi_lt_d4]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2600000 in
theorem main_plus :
    area 1 (node 0.032) (π/2) ≤ A 1 (node 0.032) - (π/2 - 1/3) + 1.5267 := by
  have h0 := patches_area (w := 1) (z := 1) (p := 0.032) (q := 0.0399133)
    (cs := []) (by norm_num) (by norm_num) (by decide +kernel)
  have a0 := A_low (w := 1) (p := 0.0399133) (v := 1.172532) (by decide +kernel)
  have h1 := patches_area (w := 1) (z := (-1)) (p := 0.0399133) (q := 0.5579364)
    (cs := [0.0561, 0.0723, 0.1047, 0.1694, 0.2989, 0.4284]) (by norm_num) (by norm_num) (by decide +kernel)
  have e1 := area_add 1 (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.0399133) (by norm_num)) (node_mono (q := 0.5579364) (by norm_num))
    (node_le (by norm_num))
  have a1 := A_high (w := 1) (p := 0.5579364) (v := 1.996987) (by decide +kernel)
  have h2 := patches_area (w := 1) (z := 1) (p := 0.5579364) (q := 1)
    (cs := [0.6685, 0.779]) (by norm_num) (by norm_num) (by decide +kernel)
  have e2 := area_add 1 (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.5579364) (by norm_num)) (node_mono (q := 1) (by norm_num))
    (node_le (by norm_num))
  have a2 := A_low (w := 1) (p := 1) (v := 1.359813) (by decide +kernel)
  simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_ofScientific, node_last] at *
  have hp := node_pos (p := 0.032) (by norm_num)
  linarith only [h0, a0, h1, e1, a1, h2, e2, a2, hp, Real.pi_lt_d4]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2600000 in
theorem main_minus :
    area (-1) (node 0.032) (π/2) ≤ A (-1) (node 0.032) - (π/2 - (-1)/3) + 0.8879 := by
  have h0 := patches_area (w := (-1)) (z := 1) (p := 0.032) (q := 0.0800184)
    (cs := [0.044, 0.056, 0.068]) (by norm_num) (by norm_num) (by decide +kernel)
  have a0 := A_low (w := (-1)) (p := 0.0800184) (v := 1.818289) (by decide +kernel)
  have h1 := patches_area (w := (-1)) (z := (-1)) (p := 0.0800184) (q := 0.1633167)
    (cs := [0.0905, 0.1009, 0.1217, 0.1425]) (by norm_num) (by norm_num) (by decide +kernel)
  have e1 := area_add (-1) (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.0800184) (by norm_num)) (node_mono (q := 0.1633167) (by norm_num))
    (node_le (by norm_num))
  have a1 := A_high (w := (-1)) (p := 0.1633167) (v := 1.824214) (by decide +kernel)
  have h2 := patches_area (w := (-1)) (z := 1) (p := 0.1633167) (q := 0.8021863)
    (cs := [0.2033, 0.2432, 0.3231, 0.4828, 0.6425]) (by norm_num) (by norm_num) (by decide +kernel)
  have e2 := area_add (-1) (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.1633167) (by norm_num)) (node_mono (q := 0.8021863) (by norm_num))
    (node_le (by norm_num))
  have a2 := A_low (w := (-1)) (p := 0.8021863) (v := 1.194011) (by decide +kernel)
  have h3 := patches_area (w := (-1)) (z := (-1)) (p := 0.8021863) (q := 1)
    (cs := [0.9011]) (by norm_num) (by norm_num) (by decide +kernel)
  have e3 := area_add (-1) (node_pos (p := 0.032) (by norm_num))
    (node_mono (q := 0.8021863) (by norm_num)) (node_mono (q := 1) (by norm_num))
    (node_le (by norm_num))
  have a3 := A_high (w := (-1)) (p := 1) (v := 1.359814) (by decide +kernel)
  simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_ofScientific, node_last] at *
  have hp := node_pos (p := 0.032) (by norm_num)
  linarith only [h0, a0, h1, e1, a1, h2, e2, a2, h3, e3, a3, hp, Real.pi_lt_d4]

end Erdos1045.Box.Green.Support
