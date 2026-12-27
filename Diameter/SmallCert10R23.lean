module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R22

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R23

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (31415926535898/100000000000000)
  | 2 => Box.exactRat (62831853071796/100000000000000)
  | 3 => Box.exactRat (94247779607694/100000000000000)
  | 4 => Box.exactRat (125663706143592/100000000000000)
  | 5 => Box.exactRat (157079632679490/100000000000000)
  | 6 => Box.exactRat (188495559215388/100000000000000)
  | 7 => Box.exactRat (219911485751286/100000000000000)
  | 8 => Box.exactRat (251327412287183/100000000000000)
  | 9 => Box.exactRat (282743338823081/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 9)
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | 6 => some 5
  | 7 => some 6
  | 8 => some 7
  | 9 => some 8
  | _ => none

def keys (i : Fin 40) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[0,1],true,false⟩
  | 2 => ⟨[1],true,false⟩
  | 3 => ⟨[1,4],false,false⟩
  | 4 => ⟨[4],true,false⟩
  | 5 => ⟨[2,3],true,false⟩
  | 6 => ⟨[4,5],true,false⟩
  | 7 => ⟨[5],true,false⟩
  | 8 => ⟨[5,8],false,false⟩
  | 9 => ⟨[8],true,false⟩
  | 10 => ⟨[6,7],true,false⟩
  | 11 => ⟨[2,5,8,9],false,false⟩
  | 12 => ⟨[2,8,9],false,false⟩
  | 13 => ⟨[2],true,false⟩
  | 14 => ⟨[8,9],true,false⟩
  | 15 => ⟨[9],true,false⟩
  | 16 => ⟨[2,9],false,false⟩
  | 17 => ⟨[2,3,6,9],false,false⟩
  | 18 => ⟨[2,3,9],false,false⟩
  | 19 => ⟨[6],true,false⟩
  | 20 => ⟨[3],true,false⟩
  | 21 => ⟨[3,6],false,false⟩
  | 22 => ⟨[7],true,false⟩
  | 23 => ⟨[0,7],false,false⟩
  | 24 => ⟨[0,1,4],false,false⟩
  | 25 => ⟨[1,4,5],false,false⟩
  | 26 => ⟨[1,4,5,8],false,false⟩
  | 27 => ⟨[4,5,8],false,false⟩
  | 28 => ⟨[5,8,9],false,false⟩
  | 29 => ⟨[2,3,6],false,false⟩
  | 30 => ⟨[3,6,7],false,false⟩
  | 31 => ⟨[0,3,6,7],false,false⟩
  | 32 => ⟨[0,6,7],false,false⟩
  | 33 => ⟨[0,1,7],false,false⟩
  | 34 => ⟨[0,1,4,7],false,false⟩
  | 35 => ⟨[0,1,4,5],false,false⟩
  | 36 => ⟨[4,5,8,9],false,false⟩
  | 37 => ⟨[2,3,8,9],false,false⟩
  | 38 => ⟨[2,3,6,7],false,false⟩
  | 39 => ⟨[0,1,6,7],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,0,100000000000000,100,.arc [0,1] [] 1 []⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 2 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,4] [1] 3 [⟨2,4,5,[(2,1),(4,1),(5,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 4 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,5] [] 6 []⟩,
  ⟨8,5,100000000000000,100,.arc [5] [] 7 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,8] [1] 8 [⟨7,9,10,[(7,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨5,3,9006366284514,100,.arc [5,8,9,12] [1,3] 11 [⟨7,12,10,[(7,1),(12,1),(10,1)],3,[]⟩,⟨7,13,1,[(7,1),(13,1),(1,1),(14,2),(10,2)],5,[]⟩,⟨14,13,1,[(14,1),(13,1),(1,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 9 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9] [] 14 []⟩,
  ⟨9,2,100000000000000,100,.arc [9] [] 15 []⟩,
  ⟨9,3,100000000000000,100,.arc [9,12] [1] 16 [⟨15,13,1,[(15,1),(13,1),(1,1)],3,[]⟩]⟩,
  ⟨9,7,10843889659689,100,.arc [9,12,13,16] [3,1] 17 [⟨18,19,6,[(18,1),(19,1),(6,1)],3,[]⟩,⟨15,5,1,[(15,1),(5,1),(1,1)],3,[]⟩,⟨15,19,1,[(15,1),(19,1),(1,1),(5,2),(6,2)],5,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 13 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,3] [] 5 []⟩,
  ⟨6,3,100000000000000,100,.arc [3] [] 20 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,6] [1] 21 [⟨20,19,6,[(20,1),(19,1),(6,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 19 []⟩,
  ⟨6,0,100000000000000,100,.arc [6,7] [] 10 []⟩,
  ⟨7,0,100000000000000,100,.arc [7] [] 22 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,10] [1] 23 [⟨22,0,14,[(22,1),(0,1),(14,1)],3,[]⟩]⟩,
  ⟨5,0,100000000000000,100,.cross 5 6 8 7 10⟩,
  ⟨8,1,100000000000000,100,.cross 8 10 11 14 0⟩,
  ⟨9,1,100000000000000,100,.cross 9 10 11 15 0⟩,
  ⟨9,4,100000000000000,100,.cross 9 10 12 15 1⟩,
  ⟨5,2,100000000000000,100,.cross 2 4 5 5 4⟩,
  ⟨5,3,90993633715486,100,.cross 3 4 5 20 4⟩,
  ⟨8,3,100000000000000,100,.cross 3 4 6 20 6⟩,
  ⟨9,6,100000000000000,100,.cross 6 8 9 10 9⟩,
  ⟨9,7,89156110340311,100,.cross 7 8 9 22 9⟩,
  ⟨7,2,100000000000000,100,.cross 7 8 10 22 14⟩,
  ⟨3,0,100000000000000,100,.cross 0 2 3 1 13⟩,
  ⟨3,1,100000000000000,100,.cross 1 2 3 2 13⟩,
  ⟨6,1,100000000000000,100,.cross 1 2 4 2 5⟩,
  ⟨7,4,100000000000000,100,.cross 4 6 7 6 19⟩,
  ⟨7,5,100000000000000,100,.cross 5 6 7 7 19⟩]

def extras : List (Bonus 40) := [
  ⟨17500000000,.transfer 24 3 0⟩,
  ⟨17500000000,.transfer 25 7 3⟩,
  ⟨10000000000,.transfer 26 8 3⟩,
  ⟨10000000000,.transfer 27 8 4⟩,
  ⟨10000000000,.transfer 28 15 8⟩,
  ⟨2367915039116,.transfer 12 16 9⟩,
  ⟨2848988522492,.transfer 18 5 15⟩,
  ⟨10000000000,.transfer 29 21 13⟩,
  ⟨17500000000,.transfer 30 22 21⟩,
  ⟨10000000000,.transfer 31 30 0⟩,
  ⟨10000000000,.transfer 32 23 19⟩,
  ⟨10000000000,.transfer 33 23 2⟩,
  ⟨10000000000,.transfer 34 22 24⟩,
  ⟨10000000000,.transfer 35 25 0⟩,
  ⟨10000000000,.transfer 36 14 6⟩,
  ⟨10000000000,.transfer 37 5 14⟩,
  ⟨10000000000,.transfer 38 10 5⟩,
  ⟨10000000000,.transfer 39 10 1⟩]

def pivots : List (Pivot) := []

def book : Plan 40 := ⟨[2,2,2,2,2],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 809890956
  | 1,1 => 18142859708
  | 2,0 => 10680727836
  | 2,1 => -9537077153
  | 2,2 => 13521669515
  | 3,1 => 118622957
  | 3,2 => -12657929943
  | 3,3 => 13055844192
  | 4,0 => -7057874201
  | 4,1 => 4171775719
  | 4,2 => 1122836324
  | 4,3 => -12372490456
  | 4,4 => 13163243200
  | 5,1 => -3828635003
  | 5,2 => 3194996449
  | 5,3 => 2981701530
  | 5,4 => -9569306387
  | 5,5 => 14309901864
  | 6,0 => 739152509
  | 6,1 => -595059
  | 6,2 => -512251107
  | 6,3 => 5624097387
  | 6,4 => -1939035539
  | 6,5 => -14363488141
  | 6,6 => 11886349547
  | 7,1 => -3829071966
  | 7,2 => -3051108399
  | 7,3 => -8244137403
  | 7,4 => -148219305
  | 7,5 => 1425832446
  | 7,6 => -8970093610
  | 7,7 => 12483611005
  | 8,0 => 5861900318
  | 8,1 => 4172214408
  | 8,2 => -1387927572
  | 8,3 => -1690024198
  | 8,4 => 351464720
  | 8,5 => 7590551055
  | 8,6 => 1151038856
  | 8,7 => -14284706293
  | 8,8 => 8716883669
  | 9,1 => 118622957
  | 9,2 => 5963488503
  | 9,3 => 523007796
  | 9,4 => -420576216
  | 9,5 => -6544482989
  | 9,6 => -1172042210
  | 9,7 => 1514652127
  | 9,8 => -10619291726
  | 9,9 => 11498545226
  | _,_ => 0

def Z (i : Option (Fin 9)) (j : Fin 10) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

set_option Elab.async false

theorem passed : f.verified book = true := by decide +kernel


theorem paid : (f.budget book).chargeOK = true := by decide +kernel

theorem row0 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number none = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 0) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 1) = true := by
  decide +kernel

theorem row3 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 2) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 3) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 4) = true := by
  decide +kernel

theorem row6 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 5) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 6) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 7) = true := by
  decide +kernel

theorem row9 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 8) = true := by
  decide +kernel

theorem negative : (f.budget book).losing_lower (boxLevel 10 (22469/100000)) Z 10000000000 100000000000000 = true := by
  refine BForm.losing_lower_of_rows paid ?_
  intro i
  cases i with
  | none => exact row0.1
  | some i =>
    fin_cases i
    · exact row0.2.1
    · exact row0.2.2
    · exact row3.1
    · exact row3.2.1
    · exact row3.2.2
    · exact row6.1
    · exact row6.2.1
    · exact row6.2.2
    · exact row9


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [2,2,2,2,2])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R23
