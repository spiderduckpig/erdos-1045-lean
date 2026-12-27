module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R18

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R19

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (66362851964106/100000000000000)
  | 2 => Box.exactRat (104827047975848/100000000000000)
  | 3 => Box.exactRat (120665098470174/100000000000000)
  | 4 => Box.exactRat (136503148964499/100000000000000)
  | 5 => Box.exactRat (174967344976239/100000000000000)
  | 6 => Box.exactRat (241330196940341/100000000000000)
  | 7 => Box.exactRat (255067285580413/100000000000000)
  | 8 => Box.exactRat (277744731149661/100000000000000)
  | 9 => Box.exactRat (300422176718908/100000000000000)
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
  | 3 => ⟨[4],true,false⟩
  | 4 => ⟨[6],true,false⟩
  | 5 => ⟨[6,7],true,false⟩
  | 6 => ⟨[6,7,8],true,false⟩
  | 7 => ⟨[7],true,false⟩
  | 8 => ⟨[7,8],true,false⟩
  | 9 => ⟨[7,8,9],true,false⟩
  | 10 => ⟨[8],true,false⟩
  | 11 => ⟨[8,9],true,false⟩
  | 12 => ⟨[9],true,false⟩
  | 13 => ⟨[1],true,false⟩
  | 14 => ⟨[1,2],true,false⟩
  | 15 => ⟨[2],true,false⟩
  | 16 => ⟨[5],true,false⟩
  | 17 => ⟨[0,3,4],false,false⟩
  | 18 => ⟨[1,2,5],false,false⟩
  | 19 => ⟨[0,5],false,false⟩
  | 20 => ⟨[6,7,8,9],true,false⟩
  | 21 => ⟨[3,4,6,7],false,false⟩
  | 22 => ⟨[4,6,7],false,false⟩
  | 23 => ⟨[3,4,6,7,8],false,false⟩
  | 24 => ⟨[4,6,7,8],false,false⟩
  | 25 => ⟨[4,6,7,8,9],false,false⟩
  | 26 => ⟨[1,4,6,7,8,9],false,false⟩
  | 27 => ⟨[1,8,9],false,false⟩
  | 28 => ⟨[1,6,7,8,9],false,false⟩
  | 29 => ⟨[1,7,8,9],false,false⟩
  | 30 => ⟨[1,2,7,8,9],false,false⟩
  | 31 => ⟨[1,2,8,9],false,false⟩
  | 32 => ⟨[1,2,9],false,false⟩
  | 33 => ⟨[1,9],false,false⟩
  | 34 => ⟨[3,4,6,7,8,9],false,false⟩
  | 35 => ⟨[1,2,6,7,8,9],false,false⟩
  | 36 => ⟨[0,3],false,false⟩
  | 37 => ⟨[3,4,6],false,false⟩
  | 38 => ⟨[4,6],false,false⟩
  | 39 => ⟨[2,5],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨3,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 1 []⟩,
  ⟨6,3,100000000000000,100,.arc [3,4] [] 2 []⟩,
  ⟨6,4,100000000000000,100,.arc [4] [] 3 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 4 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 5 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 6 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 7 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 8 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 9 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 10 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 11 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 12 []⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 13 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,2] [] 14 []⟩,
  ⟨5,2,100000000000000,100,.arc [2] [] 15 []⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 16 []⟩,
  ⟨6,0,74740614694905,100,.arc [0,3,4] [1] 17 [⟨0,2,14,[(0,1),(2,1),(14,1)],3,[]⟩]⟩,
  ⟨1,0,74740614694921,100,.arc [1,2,5] [2] 18 [⟨14,16,2,[(14,1),(16,1),(2,1)],3,[]⟩]⟩,
  ⟨5,3,192877332298086,100,.arc [5,10] [1] 19 [⟨16,0,20,[(16,1),(0,1),(20,1)],3,[]⟩]⟩,
  ⟨4,0,100000000000000,30,.arc [0,3] [1] 36 [⟨0,1,14,[(0,1),(1,1),(14,1)],3,[]⟩]⟩,
  ⟨7,3,10000000000,0,.arc [3,4,6] [2] 37 [⟨2,4,16,[(2,1),(4,1),(16,1)],3,[]⟩]⟩,
  ⟨7,4,100000000000000,0,.arc [4,6] [1] 38 [⟨3,4,16,[(3,1),(4,1),(16,1)],3,[]⟩]⟩,
  ⟨8,4,100000000000000,0,.arc [4,6,7] [1] 22 [⟨3,5,16,[(3,1),(5,1),(16,1)],3,[]⟩]⟩,
  ⟨8,2,100000000000000,0,.arc [8,9,11] [2] 27 [⟨11,13,0,[(11,1),(13,1),(0,1)],3,[]⟩]⟩,
  ⟨9,2,100000000000000,0,.arc [9,11] [1] 33 [⟨12,13,0,[(12,1),(13,1),(0,1)],3,[]⟩]⟩,
  ⟨2,0,100000000000000,30,.arc [2,5] [1] 39 [⟨15,16,2,[(15,1),(16,1),(2,1)],3,[]⟩]⟩,
  ⟨7,3,99990000000000,0,.cross 7 10 11 9 0⟩,
  ⟨8,3,100000000000000,30,.cross 8 10 11 11 0⟩,
  ⟨9,3,100000000000000,60,.cross 9 10 11 12 0⟩,
  ⟨4,1,100000000000000,130,.cross 1 3 4 14 1⟩,
  ⟨4,2,100000000000000,130,.cross 2 3 4 15 1⟩,
  ⟨6,1,100000000000000,60,.cross 1 3 5 14 2⟩,
  ⟨6,2,100000000000000,130,.cross 2 3 5 15 2⟩,
  ⟨7,5,100000000000000,60,.cross 5 6 7 16 4⟩,
  ⟨8,5,100000000000000,30,.cross 5 6 8 16 5⟩,
  ⟨9,5,100000000000000,0,.cross 5 6 9 16 6⟩,
  ⟨9,4,100000000000000,0,.trivial⟩,
  ⟨7,2,100000000000000,0,.trivial⟩]

def extras : List (Bonus 40) := [
  ⟨67320560787662,.transfer 2 3 1⟩,
  ⟨17135675484,.transfer 21 22 1⟩,
  ⟨10000000000,.transfer 23 24 1⟩,
  ⟨18603275404,.transfer 24 10 22⟩,
  ⟨10000000000,.transfer 25 11 22⟩,
  ⟨10000000000,.transfer 26 27 22⟩,
  ⟨160552994930609,.transfer 5 7 4⟩,
  ⟨10889609214753,.transfer 6 8 4⟩,
  ⟨123234634860230,.transfer 20 9 4⟩,
  ⟨500146020965112,.transfer 20 11 5⟩,
  ⟨136655747124961,.transfer 20 12 6⟩,
  ⟨10000000000,.transfer 28 27 5⟩,
  ⟨18603275404,.transfer 29 27 7⟩,
  ⟨10000000000,.transfer 30 15 29⟩,
  ⟨160552994930607,.transfer 11 12 10⟩,
  ⟨17135675468,.transfer 31 15 27⟩,
  ⟨10000000000,.transfer 32 15 33⟩,
  ⟨35640389913365,.transfer 14 15 13⟩,
  ⟨10000000000,.transfer 34 11 21⟩,
  ⟨9999999978,.transfer 35 31 5⟩]

def pivots : List (Pivot) := [
  ⟨118340482720009,0,4⟩,
  ⟨11453869461700,1,1⟩,
  ⟨89714498710906,5,4⟩]

def book : Plan 40 := ⟨[1,2,2,1,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 15815911490
  | 1,0 => 7164465474
  | 1,1 => 21993322747
  | 2,0 => 2170158060
  | 2,1 => -11802401315
  | 2,2 => 21936770406
  | 3,0 => -686396863
  | 3,1 => -7280006639
  | 3,2 => -21443689785
  | 3,3 => 18720735434
  | 4,0 => -2170158060
  | 4,1 => 2813321687
  | 4,2 => 1754494935
  | 4,3 => -15267538997
  | 4,4 => 17205223076
  | 5,0 => -5988828920
  | 5,1 => 751710917
  | 5,2 => 3108705948
  | 5,3 => -6986950948
  | 5,4 => -19435765760
  | 5,5 => 5389619513
  | 6,0 => 23326442120
  | 6,1 => -5353496704
  | 6,2 => -7186745931
  | 6,3 => -5045364228
  | 6,4 => 6875224365
  | 6,5 => -266191497
  | 6,6 => 8896169181
  | 7,0 => -1651469617
  | 7,1 => 538229224
  | 7,2 => 452816245
  | 7,3 => 667017033
  | 7,4 => -3823875022
  | 7,5 => -1870985349
  | 7,6 => -4848964529
  | 7,7 => 14288071520
  | 8,1 => 2240518440
  | 8,2 => -934284854
  | 8,3 => -199253152
  | 8,4 => -3176064398
  | 8,5 => -2342424315
  | 8,6 => -2818569434
  | 8,7 => -2452556163
  | 8,8 => 8226191088
  | 9,0 => 1651023043
  | 9,1 => 2702822850
  | 9,2 => -1903645275
  | 9,3 => -1069330572
  | 9,4 => -988656800
  | 9,5 => -2394841368
  | 9,6 => -4623124335
  | 9,7 => -10838070330
  | 9,8 => -7367489464
  | 9,9 => 5899518548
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,2,1,4])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R19
