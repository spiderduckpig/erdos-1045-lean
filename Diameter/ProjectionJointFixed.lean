module

public import Diameter.ProjectionJointSites
public import Diameter.ProjectionJointPrices

/-!
# Sparse evaluation of the shared sector matrix
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Fixed Enclosure

variable {m : ℕ} [NeZero m] {F : FrameData}

def siteFixed (F : FrameData) (B : Weights QI) (i : Fin m) : FTable (Index m) :=
  let A := jointFrame F m
  weighted B.t (A.T i) + weighted B.r (A.R i) +
    weighted B.dr (Direct.omega A.R i) +
    weighted B.p (A.P i + pRowFixed F i) + weighted B.q (A.Q i) +
    weighted B.dt (Direct.omega A.T i) +
    weighted B.f (fRowFixed F i) + weighted B.mix (A.Q i + fRowFixed F i)

theorem valid_site (hf : F.Good m 40) {B : Weights QI} {w : Weights ℝ}
    (hw : PricesHold B w) (i : Fin m) : Valid (siteFixed F B i) (site w i) := by
  have ha := valid_jointFrame hf
  have hp : RowValid ((jointFrame F m).P i + pRowFixed F i) ((jointRows m).P i + pRow i) :=
    fun p => (ha.P i p).add (valid_pRow hf i p)
  have hq : RowValid ((jointFrame F m).Q i + fRowFixed F i) ((jointRows m).Q i + fRow i) :=
    fun p => (ha.Q i p).add (valid_fRow hf i p)
  exact (((((((valid_weighted hw.t (ha.T i)).add (valid_weighted hw.r (ha.R i))).add
    (valid_weighted hw.dr (Direct.valid_omega ha.R i))).add
    (valid_weighted hw.p hp)).add (valid_weighted hw.q (ha.Q i))).add
    (valid_weighted hw.dt (Direct.valid_omega ha.T i))).add
    (valid_weighted hw.f (valid_fRow hf i))).add (valid_weighted hw.mix hq)

def sectorFixed (F : FrameData) (m : ℕ) [NeZero m] : FTable (Index m) :=
  let S := jointSites m
  let A := jointFrame F m
  let B := coeffBox F m
  Sparse.localSum S (siteFixed F (jointBoxes F m)) +
    (Direct.energy S.idx B.k.sq B.W A.T - Direct.energy S.idx (QI.point 1) B.W A.R) -
    Direct.gauge S.idx (yRowFixed (Direct.trans (2*m) false)) (yRowFixed (Direct.trans (2*m) true)) A.T

theorem valid_sector (hf : F.Good m 40) (hr : SectorReady m) :
    Valid (sectorFixed F m) (sector m) := by
  have ha := valid_jointFrame hf
  have hs := jointSupported m
  have hb := coeffBox_holds hf hr
  have hw := jointBoxes_holds hf hr
  have hR := Direct.valid_energy point_one hb.W ha.R hs.R
  rw [one_smul] at hR
  apply Valid.sub
  · apply Valid.add
    · exact Sparse.valid_localSum (valid_site hf hw) (site_zero _)
        (fun i p q h => (site_symm _ i p q).trans (site_zero _ i q p h))
    · exact (Direct.valid_energy hb.k.sq hb.W ha.T hs.T).sub hR
  · exact Direct.valid_gauge (valid_yRow (Direct.valid_trans false))
      (valid_yRow (Direct.valid_trans true)) ha.T hs.T

end Erdos1045.SecantMatrix.Joint
