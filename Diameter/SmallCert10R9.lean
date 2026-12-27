module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R8

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R9

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (55386840694542/100000000000000)
  | 2 => Box.exactRat (74505303296904/100000000000000)
  | 3 => Box.exactRat (127562413628113/100000000000000)
  | 4 => Box.exactRat (194406555118500/100000000000000)
  | 5 => Box.exactRat (220638479044646/100000000000000)
  | 6 => Box.exactRat (230536582321261/100000000000000)
  | 7 => Box.exactRat (250644559799627/100000000000000)
  | 8 => Box.exactRat (275243765887954/100000000000000)
  | 9 => Box.exactRat (298772251991133/100000000000000)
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
  | 1 => ⟨[2],true,false⟩
  | 2 => ⟨[2,5],false,false⟩
  | 3 => ⟨[5],true,false⟩
  | 4 => ⟨[3,4],true,false⟩
  | 5 => ⟨[2,5,6],false,false⟩
  | 6 => ⟨[5,6],true,false⟩
  | 7 => ⟨[2,5,6,7],false,false⟩
  | 8 => ⟨[5,6,7],true,false⟩
  | 9 => ⟨[5,6,7,8],true,false⟩
  | 10 => ⟨[6],true,false⟩
  | 11 => ⟨[6,7],true,false⟩
  | 12 => ⟨[6,7,8],true,false⟩
  | 13 => ⟨[6,7,8,9],true,false⟩
  | 14 => ⟨[7],true,false⟩
  | 15 => ⟨[7,8],true,false⟩
  | 16 => ⟨[7,8,9],true,false⟩
  | 17 => ⟨[8],true,false⟩
  | 18 => ⟨[8,9],true,false⟩
  | 19 => ⟨[1,8,9],false,false⟩
  | 20 => ⟨[1],true,false⟩
  | 21 => ⟨[9],true,false⟩
  | 22 => ⟨[1,9],false,false⟩
  | 23 => ⟨[1,3],false,false⟩
  | 24 => ⟨[3],true,false⟩
  | 25 => ⟨[4],true,false⟩
  | 26 => ⟨[0,4],false,false⟩
  | 27 => ⟨[5,6,7,8,9],true,false⟩
  | 28 => ⟨[0,2],false,false⟩
  | 29 => ⟨[1,3,4],false,false⟩
  | 30 => ⟨[2,5,6,7,8],false,false⟩
  | 31 => ⟨[1,6,7,8,9],false,false⟩
  | 32 => ⟨[1,3,6,7,8,9],false,false⟩
  | 33 => ⟨[1,7,8,9],false,false⟩
  | 34 => ⟨[1,3,7,8,9],false,false⟩
  | 35 => ⟨[1,3,8,9],false,false⟩
  | 36 => ⟨[1,3,9],false,false⟩
  | 37 => ⟨[2,5,6,7,8,9],false,false⟩
  | 38 => ⟨[1,5,6,7,8,9],false,false⟩
  | 39 => ⟨[0,3,4],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨5,2,100000000000000,100,.arc [2] [] 1 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,5] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨7,2,100000000000000,100,.arc [2,5,6] [1] 5 [⟨1,6,4,[(1,1),(6,1),(4,1)],3,[]⟩]⟩,
  ⟨8,2,3347149182524,100,.arc [2,5,6,7] [1] 7 [⟨1,8,4,[(1,1),(8,1),(4,1)],3,[]⟩]⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 3 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 6 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 8 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 9 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 10 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 11 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 12 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 13 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 14 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 15 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 16 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 17 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 18 []⟩,
  ⟨8,3,100000000000000,100,.arc [8,9,11] [2] 19 [⟨18,20,0,[(18,1),(20,1),(0,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 21 []⟩,
  ⟨9,3,100000000000000,100,.arc [9,11] [1] 22 [⟨21,20,0,[(21,1),(20,1),(0,1)],3,[]⟩]⟩,
  ⟨3,1,100000000000000,100,.arc [1] [] 20 []⟩,
  ⟨4,1,100000000000000,100,.arc [1,3] [1] 23 [⟨20,24,1,[(20,1),(24,1),(1,1)],3,[]⟩]⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 24 []⟩,
  ⟨3,0,100000000000000,100,.arc [3,4] [] 4 []⟩,
  ⟨4,0,100000000000000,100,.arc [4] [] 25 []⟩,
  ⟨4,2,100000000000000,100,.arc [4,10] [1] 26 [⟨25,0,27,[(25,1),(0,1),(27,1)],3,[]⟩]⟩,
  ⟨5,0,193364896070540,100,.arc [0,2] [1] 28 [⟨0,1,20,[(0,1),(1,1),(20,1)],3,[]⟩]⟩,
  ⟨1,0,254896061127030,100,.arc [1,3,4] [1] 29 [⟨20,4,1,[(20,1),(4,1),(1,1)],3,[]⟩]⟩,
  ⟨8,2,96652850817476,100,.cross 8 10 11 18 0⟩,
  ⟨9,2,100000000000000,100,.cross 9 10 11 21 0⟩,
  ⟨5,1,100000000000000,100,.cross 1 2 3 20 1⟩,
  ⟨6,3,100000000000000,100,.cross 3 5 6 4 3⟩,
  ⟨6,4,100000000000000,100,.cross 4 5 6 25 3⟩,
  ⟨7,3,100000000000000,100,.cross 3 5 7 4 6⟩,
  ⟨7,4,100000000000000,100,.cross 4 5 7 25 6⟩,
  ⟨8,4,100000000000000,100,.cross 4 5 8 25 8⟩,
  ⟨9,4,100000000000000,100,.cross 4 5 9 25 9⟩]

def extras : List (Bonus 40) := [
  ⟨4976744832869,.transfer 7 14 5⟩,
  ⟨54985192435666,.transfer 30 15 5⟩,
  ⟨113373864016437,.transfer 6 10 3⟩,
  ⟨27431327986054,.transfer 8 11 3⟩,
  ⟨114486705680674,.transfer 9 12 3⟩,
  ⟨68679755901253,.transfer 9 15 6⟩,
  ⟨342557766076793,.transfer 27 16 6⟩,
  ⟨53393356331660,.transfer 11 14 10⟩,
  ⟨244887940721282,.transfer 13 18 11⟩,
  ⟨10000000000,.transfer 31 22 12⟩,
  ⟨10000000000,.transfer 32 23 13⟩,
  ⟨83166653665563,.transfer 16 18 14⟩,
  ⟨49500268175362,.transfer 16 21 15⟩,
  ⟨10000000000,.transfer 33 22 15⟩,
  ⟨10000000000,.transfer 34 23 16⟩,
  ⟨165380839848514,.transfer 18 21 17⟩,
  ⟨10000000000,.transfer 35 23 18⟩,
  ⟨10000000000,.transfer 36 23 21⟩,
  ⟨64624694272632,.transfer 4 25 24⟩,
  ⟨10000000000,.transfer 37 16 5⟩,
  ⟨223703039149423,.transfer 38 19 8⟩,
  ⟨370170519604873,.transfer 38 22 9⟩,
  ⟨10000000000,.transfer 39 26 24⟩]

def pivots : List (Pivot) := [
  ⟨234957115520663,0,4⟩]

def book : Plan 40 := ⟨[1,1,1,2,5],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 20537775419
  | 1,0 => 14863984358
  | 1,1 => 20558050012
  | 2,0 => -11290645735
  | 2,1 => -16321369339
  | 2,2 => 11011742896
  | 3,0 => -325184183
  | 3,1 => 9980151882
  | 3,2 => -15561614717
  | 3,3 => 9798261508
  | 4,1 => -5184806969
  | 4,2 => -3515033886
  | 4,3 => -9022298402
  | 4,4 => 3783644006
  | 5,0 => 18534968919
  | 5,1 => -7208807740
  | 5,2 => 14445856210
  | 5,3 => 6718623149
  | 5,4 => 2853772113
  | 5,5 => 6922541639
  | 6,1 => 212703
  | 6,2 => -6181425889
  | 6,3 => -2606021380
  | 6,4 => -11834516087
  | 6,5 => -13677523098
  | 6,6 => 9383978766
  | 7,1 => 269269
  | 7,2 => -4256970888
  | 7,3 => -848308625
  | 7,4 => -5547823398
  | 7,5 => 4868610835
  | 7,6 => -3387958154
  | 7,7 => 8537809060
  | 8,1 => 538541570
  | 8,2 => 117854332
  | 8,3 => -41430426
  | 8,4 => 1683059522
  | 8,5 => -1277951358
  | 8,6 => -114136740
  | 8,7 => -10958377644
  | 8,8 => 9719643088
  | 9,1 => 318870535
  | 9,2 => -977106180
  | 9,3 => -697070763
  | 9,4 => -565942146
  | 9,5 => 1210957110
  | 9,6 => -230817560
  | 9,7 => -2195817833
  | 9,8 => -2661693077
  | 9,9 => 6125668409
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,1,2,5])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R9
