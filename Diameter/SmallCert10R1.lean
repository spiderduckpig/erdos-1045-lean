module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R0
import Diameter.BuildAfterMatrixOrder20

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R1

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / Box.exactRat 3
  | 2 => Box.exactRat (187651125919880/100000000000000)
  | 3 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 4 => Box.exactRat (216102857585076/100000000000000)
  | 5 => Box.exactRat (230541346997045/100000000000000)
  | 6 => Box.exactRat (250174409245471/100000000000000)
  | 7 => Box.exactRat (271819222833067/100000000000000)
  | 8 => Box.exactRat (291976876982737/100000000000000)
  | 9 => Box.exactRat (307102223312681/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 2 => some 0
  | 4 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 36) : Key :=
  match i.val with
  | 0 => ⟨[3],true,false⟩
  | 1 => ⟨[3,4],true,false⟩
  | 2 => ⟨[3,4,5],true,false⟩
  | 3 => ⟨[3,4,5,6],true,false⟩
  | 4 => ⟨[3,4,5,6,7],true,false⟩
  | 5 => ⟨[3,4,5,6,7,8],true,false⟩
  | 6 => ⟨[4],true,false⟩
  | 7 => ⟨[4,5],true,false⟩
  | 8 => ⟨[4,5,6],true,false⟩
  | 9 => ⟨[4,5,6,7],true,false⟩
  | 10 => ⟨[4,5,6,7,8],true,false⟩
  | 11 => ⟨[4,5,6,7,8,9],true,false⟩
  | 12 => ⟨[5],true,false⟩
  | 13 => ⟨[5,6],true,false⟩
  | 14 => ⟨[5,6,7],true,false⟩
  | 15 => ⟨[5,6,7,8],true,false⟩
  | 16 => ⟨[5,6,7,8,9],true,false⟩
  | 17 => ⟨[1,5,6,7,8,9],false,false⟩
  | 18 => ⟨[1],true,false⟩
  | 19 => ⟨[0],true,true⟩
  | 20 => ⟨[6],true,false⟩
  | 21 => ⟨[6,7],true,false⟩
  | 22 => ⟨[6,7,8],true,false⟩
  | 23 => ⟨[6,7,8,9],true,false⟩
  | 24 => ⟨[1,6,7,8,9],false,false⟩
  | 25 => ⟨[7],true,false⟩
  | 26 => ⟨[7,8],true,false⟩
  | 27 => ⟨[7,8,9],true,false⟩
  | 28 => ⟨[1,7,8,9],false,false⟩
  | 29 => ⟨[8],true,false⟩
  | 30 => ⟨[8,9],true,false⟩
  | 31 => ⟨[1,8,9],false,false⟩
  | 32 => ⟨[9],true,false⟩
  | 33 => ⟨[1,9],false,false⟩
  | 34 => ⟨[2],true,false⟩
  | 35 => ⟨[1,4,5,6,7,8,9],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 36 := ⟨ref,free,coord,keys⟩

def rows : List (Row 36) := [
  ⟨4,3,100000000000000,100,.arc [3] [] 0 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 1 []⟩,
  ⟨6,3,100000000000000,100,.arc [3,4,5] [] 2 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,4,5,6] [] 3 []⟩,
  ⟨8,3,100000000000000,100,.arc [3,4,5,6,7] [] 4 []⟩,
  ⟨9,3,100000000000000,100,.arc [3,4,5,6,7,8] [] 5 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 6 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 7 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 8 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,5,6,7] [] 9 []⟩,
  ⟨9,4,100000000000000,100,.arc [4,5,6,7,8] [] 10 []⟩,
  ⟨4,1,100000000000000,100,.arc [4,5,6,7,8,9] [] 11 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 12 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 13 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 14 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 15 []⟩,
  ⟨5,1,100000000000000,100,.arc [5,6,7,8,9] [] 16 []⟩,
  ⟨5,2,14024850431425,100,.arc [5,6,7,8,9,11] [5] 17 [⟨16,18,19,[(16,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 20 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 21 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 22 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 23 []⟩,
  ⟨6,2,100000000000000,100,.arc [6,7,8,9,11] [4] 24 [⟨23,18,19,[(23,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 25 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 26 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 27 []⟩,
  ⟨7,2,5502863593,100,.arc [7,8,9,11] [3] 28 [⟨27,18,19,[(27,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 29 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 30 []⟩,
  ⟨8,2,6928042393,100,.arc [8,9,11] [2] 31 [⟨30,18,19,[(30,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 32 []⟩,
  ⟨9,2,100000000000000,100,.arc [9,11] [1] 33 [⟨32,18,19,[(32,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 18 []⟩,
  ⟨2,0,100000000000000,100,.arc [2] [] 34 []⟩,
  ⟨4,2,100000000000000,100,.cross 2 3 4 34 0⟩,
  ⟨5,2,85975149568575,100,.cross 2 3 5 34 1⟩,
  ⟨7,2,99994497136407,100,.cross 2 3 7 34 3⟩,
  ⟨8,2,99993071957607,100,.cross 2 3 8 34 4⟩]

def extras : List (Bonus 36) := [
  ⟨146135277535050,.transfer 1 6 0⟩,
  ⟨85192065099516,.transfer 2 7 0⟩,
  ⟨10000000000,.transfer 35 33 10⟩,
  ⟨110790518266462,.transfer 27 32 26⟩,
  ⟨146642395179373,.transfer 30 32 29⟩]

def pivots : List (Pivot) := []

def book : Plan 36 := ⟨[1,2,7],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 28042365736
  | 1,1 => 10746299346
  | 2,1 => 23081282
  | 2,2 => 26120214318
  | 3,1 => -509355497
  | 3,2 => -161075282
  | 3,3 => 37745279783
  | 4,1 => -4276788865
  | 4,2 => -2252642829
  | 4,3 => -9912508301
  | 4,4 => 33155662312
  | 5,1 => 306774923
  | 5,2 => -4126004104
  | 5,3 => -4115024191
  | 5,4 => -11482057003
  | 5,5 => 32193091070
  | 6,1 => 453216157
  | 6,2 => -2833024682
  | 6,3 => -2541281388
  | 6,4 => -5492819691
  | 6,5 => -13848068526
  | 6,6 => 33599357105
  | 7,1 => -4042085598
  | 7,2 => -2266132644
  | 7,3 => -2003001899
  | 7,4 => -4440664835
  | 7,5 => -2656594486
  | 7,6 => -2234420623
  | 7,7 => 21627222439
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,7])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at ha
  change p.t 3 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R1
