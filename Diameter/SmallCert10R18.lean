module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R17

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R18

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (57769311578391/100000000000000)
  | 2 => Box.exactRat (78867478672824/100000000000000)
  | 3 => Box.exactRat (99965645767251/100000000000000)
  | 4 => Box.exactRat (157734957345652/100000000000000)
  | 5 => Box.exactRat (192236952852863/100000000000000)
  | 6 => Box.exactRat (221055948724666/100000000000000)
  | 7 => Box.exactRat (235947111352318/100000000000000)
  | 8 => Box.exactRat (250838273979970/100000000000000)
  | 9 => Box.exactRat (279657269851781/100000000000000)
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
  | 2 => ⟨[3,7],false,false⟩
  | 3 => ⟨[7],true,false⟩
  | 4 => ⟨[4,5,6],true,false⟩
  | 5 => ⟨[3,7,8],false,false⟩
  | 6 => ⟨[7,8],true,false⟩
  | 7 => ⟨[7,8,9],true,false⟩
  | 8 => ⟨[8],true,false⟩
  | 9 => ⟨[8,9],true,false⟩
  | 10 => ⟨[1,8,9],false,false⟩
  | 11 => ⟨[1],true,false⟩
  | 12 => ⟨[9],true,false⟩
  | 13 => ⟨[1,9],false,false⟩
  | 14 => ⟨[1,2],true,false⟩
  | 15 => ⟨[2],true,false⟩
  | 16 => ⟨[2,4],false,false⟩
  | 17 => ⟨[4],true,false⟩
  | 18 => ⟨[2,4,5],false,false⟩
  | 19 => ⟨[4,5],true,false⟩
  | 20 => ⟨[2,4,5,6],false,false⟩
  | 21 => ⟨[5],true,false⟩
  | 22 => ⟨[5,6],true,false⟩
  | 23 => ⟨[0,5,6],false,false⟩
  | 24 => ⟨[6],true,false⟩
  | 25 => ⟨[0,6],false,false⟩
  | 26 => ⟨[0,3],false,false⟩
  | 27 => ⟨[1,7,8,9],false,false⟩
  | 28 => ⟨[1,2,8,9],false,false⟩
  | 29 => ⟨[1,2,4,8,9],false,false⟩
  | 30 => ⟨[1,2,4,5,8,9],false,false⟩
  | 31 => ⟨[1,2,9],false,false⟩
  | 32 => ⟨[1,2,4,9],false,false⟩
  | 33 => ⟨[1,2,4,5,9],false,false⟩
  | 34 => ⟨[1,2,4],false,false⟩
  | 35 => ⟨[1,2,4,5],false,false⟩
  | 36 => ⟨[3,7,8,9],false,false⟩
  | 37 => ⟨[1,2,7,8,9],false,false⟩
  | 38 => ⟨[1,2,4,5,6],false,false⟩
  | 39 => ⟨[0,4,5,6],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨3,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨7,3,100000000000000,100,.arc [3] [] 1 []⟩,
  ⟨8,3,100000000000000,100,.arc [3,7] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨9,3,95468264343292,100,.arc [3,7,8] [1] 5 [⟨1,6,4,[(1,1),(6,1),(4,1)],3,[]⟩]⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 3 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 6 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 7 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 8 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 9 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9,11] [2] 10 [⟨9,11,0,[(9,1),(11,1),(0,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 12 []⟩,
  ⟨9,2,100000000000000,100,.arc [9,11] [1] 13 [⟨12,11,0,[(12,1),(11,1),(0,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 11 []⟩,
  ⟨4,1,100000000000000,100,.arc [1,2] [] 14 []⟩,
  ⟨4,2,100000000000000,100,.arc [2] [] 15 []⟩,
  ⟨5,2,100000000000000,100,.arc [2,4] [1] 16 [⟨15,17,1,[(15,1),(17,1),(1,1)],3,[]⟩]⟩,
  ⟨6,2,100000000000000,100,.arc [2,4,5] [1] 18 [⟨15,19,1,[(15,1),(19,1),(1,1)],3,[]⟩]⟩,
  ⟨2,0,10079885886829,100,.arc [2,4,5,6] [1] 20 [⟨15,4,1,[(15,1),(4,1),(1,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 17 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 19 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5,6] [] 4 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 21 []⟩,
  ⟨5,0,100000000000000,100,.arc [5,6] [] 22 []⟩,
  ⟨5,3,100000000000000,100,.arc [5,6,10] [2] 23 [⟨22,0,7,[(22,1),(0,1),(7,1)],3,[]⟩]⟩,
  ⟨6,0,100000000000000,100,.arc [6] [] 24 []⟩,
  ⟨6,3,100000000000000,100,.arc [6,10] [1] 25 [⟨24,0,7,[(24,1),(0,1),(7,1)],3,[]⟩]⟩,
  ⟨7,0,124347834524486,100,.arc [0,3] [1] 26 [⟨0,1,14,[(0,1),(1,1),(14,1)],3,[]⟩]⟩,
  ⟨9,3,4531735656708,100,.cross 9 10 11 12 0⟩,
  ⟨7,2,100000000000000,100,.cross 2 3 4 15 1⟩,
  ⟨8,4,100000000000000,100,.cross 4 7 8 4 3⟩,
  ⟨8,5,100000000000000,100,.cross 5 7 8 22 3⟩,
  ⟨8,6,100000000000000,100,.cross 6 7 8 24 3⟩,
  ⟨9,4,100000000000000,100,.cross 4 7 9 4 6⟩,
  ⟨9,5,100000000000000,100,.cross 5 7 9 22 6⟩,
  ⟨9,6,100000000000000,100,.cross 6 7 9 24 6⟩,
  ⟨5,1,100000000000000,100,.cross 5 7 10 22 7⟩,
  ⟨6,1,100000000000000,100,.cross 6 7 10 24 7⟩,
  ⟨2,0,89920114113171,100,.cross 0 1 2 0 11⟩]

def extras : List (Bonus 40) := [
  ⟨55074378923042,.transfer 6 8 3⟩,
  ⟨20577789467048,.transfer 7 9 3⟩,
  ⟨10000000000,.transfer 27 10 3⟩,
  ⟨18763279662,.transfer 28 15 10⟩,
  ⟨193978919336624,.transfer 29 16 10⟩,
  ⟨10000000000,.transfer 30 18 10⟩,
  ⟨10000000000,.transfer 31 15 13⟩,
  ⟨10000000000,.transfer 32 16 13⟩,
  ⟨194004647199627,.transfer 33 18 13⟩,
  ⟨10000000000,.transfer 34 16 11⟩,
  ⟨10000000000,.transfer 35 18 11⟩,
  ⟨76725106006092,.transfer 4 24 19⟩,
  ⟨151656177328401,.transfer 22 24 21⟩,
  ⟨10000000000,.transfer 36 12 5⟩,
  ⟨10000000000,.transfer 37 28 3⟩,
  ⟨10000000000,.transfer 38 20 11⟩,
  ⟨10000000000,.transfer 39 23 17⟩]

def pivots : List (Pivot) := [
  ⟨46156447548786,3,0⟩,
  ⟨97033456245826,5,2⟩]

def book : Plan 40 := ⟨[1,2,1,3,3],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 13953347203
  | 1,0 => 11493305283
  | 1,1 => 21229292690
  | 2,1 => -12451822671
  | 2,2 => 18917628850
  | 3,0 => -11600773982
  | 3,1 => -5024166171
  | 3,2 => -17064201612
  | 3,3 => 11965767005
  | 4,0 => 8504770441
  | 4,1 => 1755225855
  | 4,2 => 3335059010
  | 4,3 => -9156860962
  | 4,4 => 17423986692
  | 5,1 => -4015911425
  | 5,2 => -4177204822
  | 5,3 => -2048357967
  | 5,4 => -13494547706
  | 5,5 => 15063848613
  | 6,1 => -4511920045
  | 6,2 => -3204153926
  | 6,3 => -2922410138
  | 6,4 => -4413097353
  | 6,5 => -6720245907
  | 6,6 => 4578926641
  | 7,0 => -256586639
  | 7,1 => 5679337484
  | 7,2 => 3526097516
  | 7,3 => 17538807156
  | 7,4 => 897562148
  | 7,5 => -9765036575
  | 7,6 => -7685239298
  | 7,7 => 12294289738
  | 8,1 => 1995877754
  | 8,2 => 1079360928
  | 8,3 => -5627203371
  | 8,4 => 2319714363
  | 8,5 => -257594700
  | 8,6 => 1072590100
  | 8,7 => -15863954451
  | 8,8 => 15452907611
  | 9,1 => 3165680944
  | 9,2 => 550140425
  | 9,3 => -4830686802
  | 9,4 => 2712673093
  | 9,5 => 3125937194
  | 9,6 => -279355007
  | 9,7 => -494117008
  | 9,8 => -12933110043
  | 9,9 => 15445469056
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,1,3,3])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R18
