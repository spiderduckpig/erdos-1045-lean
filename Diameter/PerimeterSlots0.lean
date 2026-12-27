module

public import Diameter.PerimeterSlotDefs

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

set_option maxHeartbeats 1500000 in
theorem slot1 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/256) :
    0 ≤ budget 1 - charge x - scale x * unitCost 1 x := by
  let p : List ℤ :=
    [363978451731982764547560017338499394961408000000, -338069136520757134394359287713164689408000000000, 50414801210690749008862726064996175419801600000, -1083801940022244976078058295910008776294400000, 8672820807831737223418799590357030941491200, 5986920958812783127667551053985873920000, -439258992802821845505917040669763829760, 1239709636318794171777199066329216000, 4935906832012786058889081837502287, -18579168840348863435432055312000]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 12178192874976553425960960000000000000000000000000 * (budget 1 - charge x - scale x * unitCost 1 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot2 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/128) :
    0 ≤ budget 2 - charge x - scale x * unitCost 2 x := by
  let p : List ℤ :=
    [108428280418442406023834261749460107264000000, -31832800712562726454374682463305728000000000, 6625282968179770910232840188105798451200000, -287894709733148788520168368843102617600000, 4652103594348640832722039044796815769600, 6328679748434399608935447102750720000, -939419022888711649896237642456760320, 5297904428712795605885466095424000, 42187237880451162896487878953011, -317592629749553221118496672000]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 128 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (128 * x) p = 406590306990403092480000000000000000000000000 * (budget 2 - charge x - scale x * unitCost 2 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot3 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 3/256) :
    0 ≤ budget 3 - charge x - scale x * unitCost 3 x := by
  let p : List ℤ :=
    [39894570913386709998463483496680870903808000000, -7098115775549053433315316499017105408000000000, 603778153859283984703585177076038736281600000, -13255326045596547333494571771386816102400000, 107886938107264789636195755899416621875200, 72578049784814774427874913754808320000, -5431725032425367863486471711972392960, 15305057238503631750335790942336000, 60937121382873901961593602932127, -229372454819121770807803152000]
  have hp : passes p 0 3 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 150348060184895721308160000000000000000000000000 * (budget 3 - charge x - scale x * unitCost 3 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot4 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/64) :
    0 ≤ budget 4 - charge x - scale x * unitCost 4 x := by
  let p : List ℤ :=
    [50295478635348003146677327290871840768000000, -39138517993791825638473122837430272000000000, 11799873737827671231635287283343137177600000, -1045750829322444915309932116889409945600000, 34231509949985715345444204304616862515200, 91383859729650398992142477064929280000, -27514393418048367860607639041860239360, 309927409079698542944299766582304000, 4935906832012786058889081837502287, -74316675361395453741728221248000]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 64 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (64 * x) p = 185824476241707663360000000000000000000000000 * (budget 4 - charge x - scale x * unitCost 4 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Erdos1045.Perimeter.Uniform
