module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R2

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R20

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (49733195834991/100000000000000)
  | 2 => Box.exactRat (80434999434596/100000000000000)
  | 3 => Box.exactRat (99157375168485/100000000000000)
  | 4 => Box.exactRat (124513793805641/100000000000000)
  | 5 => Box.exactRat (167518843085086/100000000000000)
  | 6 => Box.exactRat (216575903834220/100000000000000)
  | 7 => Box.exactRat (245390763954307/100000000000000)
  | 8 => Box.exactRat (262374741254874/100000000000000)
  | 9 => Box.exactRat (290190601836121/100000000000000)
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
  | 1 => ⟨[0,3],false,false⟩
  | 2 => ⟨[3],true,false⟩
  | 3 => ⟨[1,2],true,false⟩
  | 4 => ⟨[3,4],true,false⟩
  | 5 => ⟨[3,4,7],false,false⟩
  | 6 => ⟨[7],true,false⟩
  | 7 => ⟨[5,6],true,false⟩
  | 8 => ⟨[4],true,false⟩
  | 9 => ⟨[4,7],false,false⟩
  | 10 => ⟨[4,7,8],false,false⟩
  | 11 => ⟨[7,8],true,false⟩
  | 12 => ⟨[7,8,9],true,false⟩
  | 13 => ⟨[8],true,false⟩
  | 14 => ⟨[8,9],true,false⟩
  | 15 => ⟨[1,8,9],false,false⟩
  | 16 => ⟨[1],true,false⟩
  | 17 => ⟨[9],true,false⟩
  | 18 => ⟨[1,9],false,false⟩
  | 19 => ⟨[1,2,9],false,false⟩
  | 20 => ⟨[1,2,5],false,false⟩
  | 21 => ⟨[5],true,false⟩
  | 22 => ⟨[2],true,false⟩
  | 23 => ⟨[2,5],false,false⟩
  | 24 => ⟨[2,5,6],false,false⟩
  | 25 => ⟨[6],true,false⟩
  | 26 => ⟨[0,6],false,false⟩
  | 27 => ⟨[0,3,6],false,false⟩
  | 28 => ⟨[0,3,4],false,false⟩
  | 29 => ⟨[3,4,7,8],false,false⟩
  | 30 => ⟨[4,7,8,9],false,false⟩
  | 31 => ⟨[1,4,7,8,9],false,false⟩
  | 32 => ⟨[1,7,8,9],false,false⟩
  | 33 => ⟨[1,2,8,9],false,false⟩
  | 34 => ⟨[1,2,5,8,9],false,false⟩
  | 35 => ⟨[1,2,5,9],false,false⟩
  | 36 => ⟨[3,4,7,8,9],false,false⟩
  | 37 => ⟨[1,2,7,8,9],false,false⟩
  | 38 => ⟨[1,2,5,6],false,false⟩
  | 39 => ⟨[0,5,6],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨3,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,0,100000000000000,100,.arc [0,3] [1] 1 [⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 2 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,4] [] 4 []⟩,
  ⟨8,3,100000000000000,100,.arc [3,4,7] [2] 5 [⟨4,6,7,[(4,1),(6,1),(7,1)],3,[]⟩]⟩,
  ⟨7,4,100000000000000,100,.arc [4] [] 8 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,7] [1] 9 [⟨8,6,7,[(8,1),(6,1),(7,1)],3,[]⟩]⟩,
  ⟨9,4,100000000000000,100,.arc [4,7,8] [1] 10 [⟨8,11,7,[(8,1),(11,1),(7,1)],3,[]⟩]⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 6 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 11 []⟩,
  ⟨7,1,55002044546367,100,.arc [7,8,9] [] 12 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 13 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 14 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9,11] [2] 15 [⟨14,16,0,[(14,1),(16,1),(0,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 17 []⟩,
  ⟨9,2,100000000000000,100,.arc [9,11] [1] 18 [⟨17,16,0,[(17,1),(16,1),(0,1)],3,[]⟩]⟩,
  ⟨9,5,60673060257971,100,.arc [9,11,12] [1] 19 [⟨17,3,0,[(17,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 16 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,2] [] 3 []⟩,
  ⟨6,1,100000000000000,100,.arc [1,2,5] [2] 20 [⟨3,21,4,[(3,1),(21,1),(4,1)],3,[]⟩]⟩,
  ⟨5,2,100000000000000,100,.arc [2] [] 22 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,5] [1] 23 [⟨22,21,4,[(22,1),(21,1),(4,1)],3,[]⟩]⟩,
  ⟨2,0,100000000000000,100,.arc [2,5,6] [1] 24 [⟨22,7,4,[(22,1),(7,1),(4,1)],3,[]⟩]⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 21 []⟩,
  ⟨5,0,100000000000000,100,.arc [5,6] [] 7 []⟩,
  ⟨6,0,100000000000000,100,.arc [6] [] 25 []⟩,
  ⟨6,3,100000000000000,100,.arc [6,10] [1] 26 [⟨25,0,12,[(25,1),(0,1),(12,1)],3,[]⟩]⟩,
  ⟨6,4,99034783781387,100,.arc [6,10,13] [1,2] 27 [⟨25,1,12,[(25,1),(1,1),(12,1)],3,[]⟩,⟨25,2,3,[(25,1),(2,1),(3,1),(0,2),(12,2)],5,[]⟩,⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨7,0,119306113593409,100,.arc [0,3,4] [1] 28 [⟨0,4,3,[(0,1),(4,1),(3,1)],3,[]⟩]⟩,
  ⟨9,3,100000000000000,100,.cross 9 10 11 17 0⟩,
  ⟨4,1,100000000000000,100,.cross 1 3 4 3 2⟩,
  ⟨4,2,100000000000000,100,.cross 2 3 4 22 2⟩,
  ⟨7,1,44997955453633,100,.cross 1 3 5 3 4⟩,
  ⟨7,2,100000000000000,100,.cross 2 3 5 22 4⟩,
  ⟨8,5,100000000000000,100,.cross 5 7 8 7 6⟩,
  ⟨8,6,100000000000000,100,.cross 6 7 8 25 6⟩,
  ⟨9,5,39326939742029,100,.cross 5 7 9 7 11⟩,
  ⟨9,6,100000000000000,100,.cross 6 7 9 25 11⟩,
  ⟨6,4,965216218613,100,.cross 4 5 6 8 21⟩]

def extras : List (Bonus 40) := [
  ⟨32508934524140,.transfer 4 8 2⟩,
  ⟨10000000000,.transfer 29 13 5⟩,
  ⟨10000000000,.transfer 30 17 10⟩,
  ⟨10000000000,.transfer 31 18 10⟩,
  ⟨10000000000,.transfer 32 18 11⟩,
  ⟨62870752237041,.transfer 14 17 13⟩,
  ⟨10000000000,.transfer 33 19 13⟩,
  ⟨10000000000,.transfer 34 23 15⟩,
  ⟨10000000000,.transfer 35 23 18⟩,
  ⟨14847638246872,.transfer 3 22 16⟩,
  ⟨98794350877198,.transfer 7 25 21⟩,
  ⟨10000000000,.transfer 36 14 5⟩,
  ⟨10000000000,.transfer 37 19 11⟩,
  ⟨10000000000,.transfer 38 24 16⟩,
  ⟨10000000000,.transfer 39 26 21⟩]

def pivots : List (Pivot) := [
  ⟨136908000398622,0,4⟩,
  ⟨41051376583962,1,1⟩]

def book : Plan 40 := ⟨[1,2,2,2,3],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 10876169148
  | 1,0 => 7743233067
  | 1,1 => 22900977485
  | 2,1 => -12336179073
  | 2,2 => 20734660315
  | 3,0 => -2312835135
  | 3,1 => -8547501399
  | 3,2 => -20031754076
  | 3,3 => 12139416104
  | 4,1 => 4155242007
  | 4,2 => 2515422825
  | 4,3 => -11101639921
  | 4,4 => 15760382281
  | 5,0 => -5805780124
  | 5,1 => 5987772962
  | 5,2 => 8813961577
  | 5,3 => -2544835208
  | 5,4 => -16590483466
  | 5,5 => 8039833837
  | 6,1 => -6637189561
  | 6,2 => -6980450619
  | 6,3 => -2940480423
  | 6,4 => -2337020438
  | 6,5 => -7300676639
  | 6,6 => 7134343867
  | 7,0 => 11710149865
  | 7,1 => 1689285927
  | 7,2 => -1016351842
  | 7,3 => 5135531978
  | 7,4 => 14926441164
  | 7,5 => 6355289300
  | 7,6 => -1419423892
  | 7,7 => 13812798008
  | 8,1 => 2162088524
  | 8,2 => -1079882664
  | 8,3 => -4313616593
  | 8,4 => -8157073714
  | 8,5 => -2695403243
  | 8,6 => -6123004597
  | 8,7 => -15343315194
  | 8,8 => 19183682913
  | 9,1 => 4895255812
  | 9,2 => -731290459
  | 9,3 => -496071051
  | 9,4 => -4993177767
  | 9,5 => -5616931908
  | 9,6 => -3320132115
  | 9,7 => -319156771
  | 9,8 => -13551076045
  | 9,9 => 14549409424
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,2,2,3])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R20
