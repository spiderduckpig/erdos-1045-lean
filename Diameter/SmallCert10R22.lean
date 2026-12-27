module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R21

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R22

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (31883496328304/100000000000000)
  | 2 => Box.exactRat (63500130095882/100000000000000)
  | 3 => Box.exactRat (77211264125187/100000000000000)
  | 4 => Box.exactRat (95163699558656/100000000000000)
  | 5 => Box.exactRat (125345684397598/100000000000000)
  | 6 => Box.exactRat (159203158553805/100000000000000)
  | 7 => Box.exactRat (247846506244644/100000000000000)
  | 8 => Box.exactRat (266236854866164/100000000000000)
  | 9 => Box.exactRat (293214429656414/100000000000000)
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
  | 1 => ⟨[3],true,false⟩
  | 2 => ⟨[3,4],true,false⟩
  | 3 => ⟨[3,4,5],true,false⟩
  | 4 => ⟨[4],true,false⟩
  | 5 => ⟨[4,5],true,false⟩
  | 6 => ⟨[5],true,false⟩
  | 7 => ⟨[7],true,false⟩
  | 8 => ⟨[7,8],true,false⟩
  | 9 => ⟨[8],true,false⟩
  | 10 => ⟨[8,9],true,false⟩
  | 11 => ⟨[9],true,false⟩
  | 12 => ⟨[1],true,false⟩
  | 13 => ⟨[1,2],true,false⟩
  | 14 => ⟨[2],true,false⟩
  | 15 => ⟨[6],true,false⟩
  | 16 => ⟨[1,2,6],false,false⟩
  | 17 => ⟨[0,6],false,false⟩
  | 18 => ⟨[7,8,9],true,false⟩
  | 19 => ⟨[0,3,4],false,false⟩
  | 20 => ⟨[0,3],false,false⟩
  | 21 => ⟨[3,4,5,7],false,false⟩
  | 22 => ⟨[4,5,7],false,false⟩
  | 23 => ⟨[3,4,5,7,8],false,false⟩
  | 24 => ⟨[4,5,7,8],false,false⟩
  | 25 => ⟨[4,5,7,8,9],false,false⟩
  | 26 => ⟨[1,4,5,7,8,9],false,false⟩
  | 27 => ⟨[1,8,9],false,false⟩
  | 28 => ⟨[5,7,8],false,false⟩
  | 29 => ⟨[5,7],false,false⟩
  | 30 => ⟨[5,7,8,9],false,false⟩
  | 31 => ⟨[1,5,7,8,9],false,false⟩
  | 32 => ⟨[1,7,8,9],false,false⟩
  | 33 => ⟨[1,2,8,9],false,false⟩
  | 34 => ⟨[1,2,9],false,false⟩
  | 35 => ⟨[1,9],false,false⟩
  | 36 => ⟨[0,3,4,5],false,false⟩
  | 37 => ⟨[3,4,5,7,8,9],false,false⟩
  | 38 => ⟨[1,2,7,8,9],false,false⟩
  | 39 => ⟨[2,6],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨3,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 1 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 2 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,4,5] [] 3 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 4 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5] [] 5 []⟩,
  ⟨7,5,100000000000000,100,.arc [5] [] 6 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 7 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 8 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 9 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 10 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 11 []⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 12 []⟩,
  ⟨6,1,100000000000000,100,.arc [1,2] [] 13 []⟩,
  ⟨6,2,100000000000000,100,.arc [2] [] 14 []⟩,
  ⟨6,0,100000000000000,100,.arc [6] [] 15 []⟩,
  ⟨1,0,6485370171,100,.arc [1,2,6] [2] 16 [⟨13,15,3,[(13,1),(15,1),(3,1)],3,[]⟩]⟩,
  ⟨6,3,429700503560913,100,.arc [6,10] [1] 17 [⟨15,0,18,[(15,1),(0,1),(18,1)],3,[]⟩]⟩,
  ⟨4,0,100000000000000,30,.arc [0,3] [1] 20 [⟨0,1,13,[(0,1),(1,1),(13,1)],3,[]⟩]⟩,
  ⟨8,4,100000000000000,0,.arc [4,5,7] [2] 22 [⟨5,7,15,[(5,1),(7,1),(15,1)],3,[]⟩]⟩,
  ⟨8,5,100000000000000,0,.arc [5,7] [1] 29 [⟨6,7,15,[(6,1),(7,1),(15,1)],3,[]⟩]⟩,
  ⟨9,5,100000000000000,0,.arc [5,7,8] [1] 28 [⟨6,8,15,[(6,1),(8,1),(15,1)],3,[]⟩]⟩,
  ⟨8,2,100000000000000,30,.arc [8,9,11] [2] 27 [⟨10,12,0,[(10,1),(12,1),(0,1)],3,[]⟩]⟩,
  ⟨9,2,100000000000000,30,.arc [9,11] [1] 35 [⟨11,12,0,[(11,1),(12,1),(0,1)],3,[]⟩]⟩,
  ⟨9,6,87326889532774,30,.arc [9,11,12] [1] 34 [⟨11,13,0,[(11,1),(13,1),(0,1)],3,[]⟩]⟩,
  ⟨2,0,100000000000000,30,.arc [2,6] [1] 39 [⟨14,15,3,[(14,1),(15,1),(3,1)],3,[]⟩]⟩,
  ⟨5,0,100000000000000,0,.cross 5 6 7 6 15⟩,
  ⟨8,3,100000000000000,60,.cross 8 10 11 10 0⟩,
  ⟨9,3,100000000000000,60,.cross 9 10 11 11 0⟩,
  ⟨4,1,100000000000000,60,.cross 1 3 4 13 1⟩,
  ⟨4,2,100000000000000,130,.cross 2 3 4 14 1⟩,
  ⟨5,1,100000000000000,80,.cross 1 3 5 13 2⟩,
  ⟨5,2,100000000000000,130,.cross 2 3 5 14 2⟩,
  ⟨7,1,100000000000000,60,.cross 1 3 6 13 3⟩,
  ⟨7,2,100000000000000,130,.cross 2 3 6 14 3⟩,
  ⟨8,6,100000000000000,30,.cross 6 7 8 15 7⟩,
  ⟨9,6,12673110467226,0,.cross 6 7 9 15 8⟩,
  ⟨9,4,100000000000000,0,.trivial⟩]

def extras : List (Bonus 40) := [
  ⟨10000000000,.transfer 19 4 20⟩,
  ⟨245530634171002,.transfer 3 5 1⟩,
  ⟨112376207049261,.transfer 3 6 2⟩,
  ⟨121735924535463,.transfer 21 22 1⟩,
  ⟨10000000000,.transfer 23 24 1⟩,
  ⟨91786396701169,.transfer 5 6 4⟩,
  ⟨18590416056,.transfer 24 9 22⟩,
  ⟨10000000000,.transfer 25 10 22⟩,
  ⟨10000000000,.transfer 26 27 22⟩,
  ⟨49316795690431,.transfer 28 9 29⟩,
  ⟨10000000000,.transfer 30 10 29⟩,
  ⟨170160162183317,.transfer 31 27 29⟩,
  ⟨74660525299808,.transfer 8 9 7⟩,
  ⟨39267266637312,.transfer 18 10 7⟩,
  ⟨255280765405138,.transfer 18 11 8⟩,
  ⟨18771849757,.transfer 32 27 7⟩,
  ⟨10000000000,.transfer 33 14 27⟩,
  ⟨69600941010128,.transfer 34 14 35⟩,
  ⟨138830967450671,.transfer 13 14 12⟩,
  ⟨10000000000,.transfer 36 5 20⟩,
  ⟨179837793188292,.transfer 37 10 21⟩,
  ⟨10000000000,.transfer 38 14 32⟩]

def pivots : List (Pivot) := [
  ⟨118337121531949,3,7⟩,
  ⟨184877511416508,4,4⟩]

def book : Plan 40 := ⟨[1,2,3,1,3],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 13181493331
  | 1,0 => 5784957244
  | 1,1 => 24908131549
  | 2,0 => -544131304
  | 2,1 => -3037153397
  | 2,2 => 12925415560
  | 3,0 => 1352367192
  | 3,1 => -15551865672
  | 3,2 => -11902609656
  | 3,3 => 17902507749
  | 4,0 => -4040524885
  | 4,1 => 4036887701
  | 4,2 => 822046072
  | 4,3 => -3253441120
  | 4,4 => 14990099274
  | 5,0 => 4860861016
  | 5,1 => 510862029
  | 5,2 => -2291662732
  | 5,3 => -1601517862
  | 5,4 => -7679152259
  | 5,5 => 12169568363
  | 6,0 => -8611851513
  | 6,1 => -5721396063
  | 6,2 => 4032581664
  | 6,3 => -17695019513
  | 6,4 => -5391331192
  | 6,5 => -10928830442
  | 6,6 => 5555413013
  | 7,0 => 12700758968
  | 7,1 => 3143282751
  | 7,2 => -4193653946
  | 7,3 => 7888613589
  | 7,4 => 4797698056
  | 7,5 => 6566262751
  | 7,6 => -11098227523
  | 7,7 => 16544570309
  | 8,0 => -5490367150
  | 8,1 => 1540448199
  | 8,2 => -195325456
  | 8,3 => 1652791602
  | 8,4 => -1803539084
  | 8,5 => 828082608
  | 8,6 => -5322290
  | 8,7 => -10201023540
  | 8,8 => 13507982080
  | 9,0 => 2226406730
  | 9,1 => 4215845926
  | 9,2 => -1609556240
  | 9,3 => -2166042108
  | 9,4 => -917246253
  | 9,5 => -7464172954
  | 9,6 => -2052043050
  | 9,7 => -4129818025
  | 9,8 => -9679875796
  | 9,9 => 11297887544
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,3,1,3])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R22
