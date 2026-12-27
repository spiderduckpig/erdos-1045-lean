module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R19
import Diameter.BuildAfterMatrixRoot42

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R2

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / Box.exactRat 3
  | 2 => Box.exactRat (162785084015768/100000000000000)
  | 3 => Box.exactRat (194666542943918/100000000000000)
  | 4 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 5 => Box.exactRat (217624382663236/100000000000000)
  | 6 => Box.exactRat (235181168991965/100000000000000)
  | 7 => Box.exactRat (258627707141130/100000000000000)
  | 8 => Box.exactRat (283479781246157/100000000000000)
  | 9 => Box.exactRat (304040814393647/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 2 => some 0
  | 3 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 36) : Key :=
  match i.val with
  | 0 => ⟨[4],true,false⟩
  | 1 => ⟨[4,5],true,false⟩
  | 2 => ⟨[4,5,6],true,false⟩
  | 3 => ⟨[4,5,6,7],true,false⟩
  | 4 => ⟨[4,5,6,7,8],true,false⟩
  | 5 => ⟨[5],true,false⟩
  | 6 => ⟨[5,6],true,false⟩
  | 7 => ⟨[5,6,7],true,false⟩
  | 8 => ⟨[5,6,7,8],true,false⟩
  | 9 => ⟨[5,6,7,8,9],true,false⟩
  | 10 => ⟨[6],true,false⟩
  | 11 => ⟨[6,7],true,false⟩
  | 12 => ⟨[6,7,8],true,false⟩
  | 13 => ⟨[6,7,8,9],true,false⟩
  | 14 => ⟨[7],true,false⟩
  | 15 => ⟨[7,8],true,false⟩
  | 16 => ⟨[7,8,9],true,false⟩
  | 17 => ⟨[1,7,8,9],false,false⟩
  | 18 => ⟨[1],true,false⟩
  | 19 => ⟨[0],true,true⟩
  | 20 => ⟨[1,2,7,8,9],false,false⟩
  | 21 => ⟨[1,2],true,false⟩
  | 22 => ⟨[8],true,false⟩
  | 23 => ⟨[8,9],true,false⟩
  | 24 => ⟨[1,8,9],false,false⟩
  | 25 => ⟨[1,2,8,9],false,false⟩
  | 26 => ⟨[9],true,false⟩
  | 27 => ⟨[1,9],false,false⟩
  | 28 => ⟨[1,2,9],false,false⟩
  | 29 => ⟨[2],true,false⟩
  | 30 => ⟨[2,3],true,false⟩
  | 31 => ⟨[3],true,false⟩
  | 32 => ⟨[1,5,6,7,8,9],false,false⟩
  | 33 => ⟨[1,2,5,6,7,8,9],false,false⟩
  | 34 => ⟨[1,6,7,8,9],false,false⟩
  | 35 => ⟨[1,2,6,7,8,9],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 36 := ⟨ref,free,coord,keys⟩

def rows : List (Row 36) := [
  ⟨5,4,100000000000000,100,.arc [4] [] 0 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 1 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 2 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,5,6,7] [] 3 []⟩,
  ⟨9,4,100000000000000,100,.arc [4,5,6,7,8] [] 4 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 5 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 6 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 7 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 8 []⟩,
  ⟨5,1,100000000000000,100,.arc [5,6,7,8,9] [] 9 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 10 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 11 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 12 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 13 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 14 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 15 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 16 []⟩,
  ⟨7,2,71350314560006,100,.arc [7,8,9,11] [3] 17 [⟨16,18,19,[(16,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨7,3,62278488477730,100,.arc [7,8,9,11,12] [3] 20 [⟨16,21,19,[(16,1),(21,1),(19,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 22 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 23 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9,11] [2] 24 [⟨23,18,19,[(23,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨8,3,100000000000000,100,.arc [8,9,11,12] [2] 25 [⟨23,21,19,[(23,1),(21,1),(19,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 26 []⟩,
  ⟨9,2,100000000000000,100,.arc [9,11] [1] 27 [⟨26,18,19,[(26,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨9,3,100000000000000,100,.arc [9,11,12] [1] 28 [⟨26,21,19,[(26,1),(21,1),(19,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 18 []⟩,
  ⟨3,1,100000000000000,100,.arc [1,2] [] 21 []⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 29 []⟩,
  ⟨2,0,100000000000000,100,.arc [2,3] [] 30 []⟩,
  ⟨3,0,100000000000000,100,.arc [3] [] 31 []⟩,
  ⟨5,2,100000000000000,100,.cross 2 4 5 30 0⟩,
  ⟨5,3,100000000000000,100,.cross 3 4 5 31 0⟩,
  ⟨6,2,100000000000000,100,.cross 2 4 6 30 1⟩,
  ⟨6,3,100000000000000,100,.cross 3 4 6 31 1⟩,
  ⟨7,2,28649685439994,100,.cross 2 4 7 30 2⟩,
  ⟨7,3,37721511522270,100,.cross 3 4 7 31 2⟩]

def extras : List (Bonus 36) := [
  ⟨146604760716670,.transfer 1 5 0⟩,
  ⟨119946307112539,.transfer 2 6 0⟩,
  ⟨90103671823800,.transfer 2 10 1⟩,
  ⟨112417309093528,.transfer 3 7 0⟩,
  ⟨333399890433285,.transfer 3 11 1⟩,
  ⟨10000000000,.transfer 32 17 6⟩,
  ⟨10000000000,.transfer 33 28 8⟩,
  ⟨117496400504128,.transfer 11 14 10⟩,
  ⟨10000000000,.transfer 34 17 10⟩,
  ⟨10000000000,.transfer 35 28 12⟩,
  ⟨122268676206802,.transfer 16 26 15⟩,
  ⟨112564421469782,.transfer 23 26 22⟩,
  ⟨144032235554044,.transfer 25 28 22⟩]

def pivots : List (Pivot) := []

def book : Plan 36 := ⟨[1,3,6],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 20643037901
  | 1,1 => 18060102780
  | 2,1 => -11667016625
  | 2,2 => 22657341314
  | 3,1 => 39728116
  | 3,2 => 29432475
  | 3,3 => 12209177026
  | 4,1 => 154113042
  | 4,2 => 110232894
  | 4,3 => -345467980
  | 4,4 => 14074592772
  | 5,1 => -2055421217
  | 5,2 => -2249558486
  | 5,3 => -330406208
  | 5,4 => -266145942
  | 5,5 => 23478183990
  | 6,1 => -3442337824
  | 6,2 => -5157965057
  | 6,3 => -318323997
  | 6,4 => -218326465
  | 6,5 => -5668603013
  | 6,6 => 27523491347
  | 7,1 => -3553844792
  | 7,2 => -2025013739
  | 7,3 => -5154613889
  | 7,4 => -5988555469
  | 7,5 => -823617044
  | 7,6 => -1253366385
  | 7,7 => 13997250698
  | _,_ => 0

def Z (i : Option (Fin 7)) (j : Fin 8) : ℤ :=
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
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 6) = true := by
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
    · exact row6.2


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,3,6])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at ha
  change p.t 4 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R2
