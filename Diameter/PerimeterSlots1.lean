module

public import Diameter.PerimeterSlotDefs

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

set_option maxHeartbeats 1500000 in
theorem slot5 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 5/256) :
    0 ≤ budget 5 - charge x - scale x * unitCost 5 x := by
  let p : List ℤ :=
    [289905733857999844112336531998308156047360000000000, -29148008835424911342618051659830394880000000000000, 1021369388719040296752889473647797652684800000000, -11403287669878126126578210424182751730073600000, 46840496345988992506832153522500818855526400, 15545176077349247186559036369791877120000, -587248308054950832699071296893018439680, 826473090879196114518132710886144000, 1645302277337595352963027279167429, -3096528140058143905905342552000]
  have hp : passes p 0 10 [5] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 512 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (512 * x) p = 1039205791997999225682001920000000000000000000000000 * (budget 5 - charge x - scale x * unitCost 5 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot6 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 3/128) :
    0 ≤ budget 6 - charge x - scale x * unitCost 6 x := by
  let p : List ℤ :=
    [3925451387974981184592388606938000130048000000, -793748927785968062661959497493250048000000000, 53340926812938262398156466853573663129600000, -1198686502519010868878721465071330918400000, 9873632104582762127328574102257742643200, 6530252502686131721947639311237120000, -494493786561292165092096701088399360, 1391368839863966522757799176576000, 5539738307533991087417600266557, -20852041347192888255254832000]
  have hp : passes p 0 6 [3] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 13668005471354156482560000000000000000000000000 * (budget 6 - charge x - scale x * unitCost 6 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot7 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 7/256) :
    0 ≤ budget 7 - charge x - scale x * unitCost 7 x := by
  let p : List ℤ :=
    [2667737344659672232435916531929114514292736000000, -268327118352643577554611204370955501568000000000, 8819944366214693871053432586960410299596800000, -99594207836510181141975093803468036505600000, 410882677856914910397949497062823716454400, 135581782345607221395353247437291520000, -5139474287881134406750979553000161280, 7228627617019207998700869191424000, 14390398927150979763525019934409, -27083336501966273229492792000]
  have hp : passes p 0 14 [7] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 512 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (512 * x) p = 9089263486862966988472320000000000000000000000000 * (budget 7 - charge x - scale x * unitCost 7 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot8 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/32) :
    0 ≤ budget 8 - charge x - scale x * unitCost 8 x := by
  let p : List ℤ :=
    [13741054872254358135381603265420460032000000, -5490355721580289290609285465636864000000000, 715057333231120037637743535011240345600000, -32414652966069190055928072686587084800000, 535463118137599920993734054296472780800, 705927113769152143445584049602560000, -107091964835432409927290740687503360, 602385634751600666558405765952000, 4796799642383659921175006644803, -36111115335955030972657056000]
  have hp : passes p 0 4 [2, 3] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 128 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (128 * x) p = 46230384759841751040000000000000000000000000 * (budget 8 - charge x - scale x * unitCost 8 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Erdos1045.Perimeter.Uniform
