module

public import Diameter.PerimeterSlotDefs

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

set_option maxHeartbeats 1500000 in
theorem slot9 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 9/256) :
    0 ≤ budget 9 - charge x - scale x * unitCost 9 x := by
  let p : List ℤ :=
    [2859680972888253776957519664448135634092032000000, -142153605045759708250371819246408695808000000000, 2308570732879482917550149207892269885030400000, -13113116828653549630506952311485916774400000, 27092132506582987618689389347547696332800, 4462149274907525132512151071621120000, -84625795092720526294681869185187840, 59494877506330930030459828736000, 59219748671403208903395143763, -55727029839436776192372000]
  have hp : passes p 0 36 [18, 27] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 1024 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (1024 * x) p = 9575520381221891148349440000000000000000000000000 * (budget 9 - charge x - scale x * unitCost 9 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot10 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 5/128) :
    0 ≤ budget 10 - charge x - scale x * unitCost 10 x := by
  let p : List ℤ :=
    [25730195473017291663912674319281925652480000000000, -1276803257611145666773879853961707520000000000000, 20748864713687330512594669578082687385600000000, -118024938632337529084366444107660892569600000, 243904723707538091941525034690596254515200, 40163941159141354891781104289710080000, -761682586566582050988904822666690560, 535453897556978370274138458624000, 532977738042628880130556293867, -501543268554930985731348000]
  have hp : passes p 0 40 [20, 30, 35] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 1024 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (1024 * x) p = 86179683430997020335144960000000000000000000000000 * (budget 10 - charge x - scale x * unitCost 10 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot11 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 11/256) :
    0 ≤ budget 11 - charge x - scale x * unitCost 11 x := by
  let p : List ℤ :=
    [1646200397263479850359929238942508044517376000000, -40855189272961128411909923988068892672000000000, 332362264565145788602206265949045968076800000, -945904249536653194916676750887249510400000, 977464917889378923358932497965934182400, 80476962859783348434462289428480000, -763040578274643120509444350279680, 268196292289996679325889536000, 133478021047490328106826019, -62802813492979086618000]
  have hp : passes p 0 88 [22, 44, 66, 77] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 2048 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (2048 * x) p = 5525168784957484900024320000000000000000000000000 * (budget 11 - charge x - scale x * unitCost 11 x) := by
    simp only [p, horner, budget, unitCost, start, scale, charge, chord, terminal, base, hinge, F, G]
    norm_num [early, earlyPrice, mass]
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem slot12 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/4) :
    0 ≤ 0.999 - charge x - scale x * (1.013 * terminal x) := by
  let p : List ℤ :=
    [2510424973561689447124172800000000000000, -499147653983082066739200000000000000000, 32504009176532960030415965388800000000, -740187870061046367567159178035200000, 6119178232433327302525331282329600, 4030466447454919349617295360000, -305707866679656663127181230080, 859603500929476536300928000, 3422513360192059695046821, -12882628408816222896000]
  have hp : passes p 0 64 [4, 6, 8, 10, 11, 12, 14, 16, 24, 32, 40, 48, 56, 60, 62] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 8444249301319680000000000000000000000000 * (0.999 - charge x - scale x * (1.013 * terminal x)) := by
    simp only [p, horner, scale, charge, chord, terminal, base, hinge, F, G]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Erdos1045.Perimeter.Uniform
