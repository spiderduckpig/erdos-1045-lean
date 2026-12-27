module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert8R9

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert8R10

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (48854813719626/100000000000000)
  | 2 => Box.exactRat (83480956019740/100000000000000)
  | 3 => Box.exactRat (125981701396333/100000000000000)
  | 4 => Box.exactRat (168482446772924/100000000000000)
  | 5 => Box.exactRat (203108589073041/100000000000000)
  | 6 => Box.exactRat (251963402792673/100000000000000)
  | 7 => Box.exactRat (283061334075824/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | 6 => some 5
  | 7 => some 6
  | _ => none

def keys (i : Fin 27) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[0,2],false,false⟩
  | 2 => ⟨[2],true,false⟩
  | 3 => ⟨[1],true,false⟩
  | 4 => ⟨[2,4],false,false⟩
  | 5 => ⟨[4],true,false⟩
  | 6 => ⟨[3],true,false⟩
  | 7 => ⟨[2,4,6],false,false⟩
  | 8 => ⟨[6],true,false⟩
  | 9 => ⟨[5],true,false⟩
  | 10 => ⟨[4,6],false,false⟩
  | 11 => ⟨[6,7],true,false⟩
  | 12 => ⟨[7],true,false⟩
  | 13 => ⟨[1,7],false,false⟩
  | 14 => ⟨[1,3],false,false⟩
  | 15 => ⟨[3,5],false,false⟩
  | 16 => ⟨[0,5],false,false⟩
  | 17 => ⟨[0,2,4],false,false⟩
  | 18 => ⟨[1,4,6,7],false,false⟩
  | 19 => ⟨[4,6,7],false,false⟩
  | 20 => ⟨[1,3,5],false,false⟩
  | 21 => ⟨[1,6,7],false,false⟩
  | 22 => ⟨[1,3,7],false,false⟩
  | 23 => ⟨[2,4,6,7],false,false⟩
  | 24 => ⟨[1,3,6,7],false,false⟩
  | 25 => ⟨[0,3,5],false,false⟩
  | 26 => ⟨[0,2,5],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 7 27 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 27) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,0,93015831020061,100,.arc [0,2] [1] 1 [⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨4,2,100000000000000,100,.arc [2] [] 2 []⟩,
  ⟨6,2,61340448728262,100,.arc [2,4] [1] 4 [⟨2,5,6,[(2,1),(5,1),(6,1)],3,[]⟩]⟩,
  ⟨7,2,682167525,100,.arc [2,4,6] [2,1] 7 [⟨4,8,9,[(4,1),(8,1),(9,1)],3,[]⟩,⟨2,5,6,[(2,1),(5,1),(6,1)],3,[]⟩,⟨2,8,6,[(2,1),(8,1),(6,1),(5,2),(9,2)],5,[]⟩]⟩,
  ⟨6,4,100000000000000,100,.arc [4] [] 5 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,6] [1] 10 [⟨5,8,9,[(5,1),(8,1),(9,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 8 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7] [] 11 []⟩,
  ⟨7,1,100000000000000,100,.arc [7] [] 12 []⟩,
  ⟨7,3,100000000000000,100,.arc [7,9] [1] 13 [⟨12,3,0,[(12,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨3,1,100000000000000,100,.arc [1] [] 3 []⟩,
  ⟨5,1,73920338039419,100,.arc [1,3] [1] 14 [⟨3,6,2,[(3,1),(6,1),(2,1)],3,[]⟩]⟩,
  ⟨5,3,100000000000000,100,.arc [3] [] 6 []⟩,
  ⟨3,0,85910860837912,100,.arc [3,5] [1] 15 [⟨6,9,5,[(6,1),(9,1),(5,1)],3,[]⟩]⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 9 []⟩,
  ⟨5,2,92156959010219,100,.arc [5,8] [1] 16 [⟨9,0,11,[(9,1),(0,1),(11,1)],3,[]⟩]⟩,
  ⟨6,0,720451879,100,.arc [0,2,4] [2,1] 17 [⟨1,5,6,[(1,1),(5,1),(6,1)],3,[]⟩,⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩,⟨0,5,3,[(0,1),(5,1),(3,1),(2,2),(6,2)],5,[]⟩]⟩,
  ⟨4,3,669808091,100,.arc [4,6,7,9] [3,1] 18 [⟨19,3,0,[(19,1),(3,1),(0,1)],3,[]⟩,⟨5,11,9,[(5,1),(11,1),(9,1)],3,[]⟩,⟨5,3,9,[(5,1),(3,1),(9,1),(11,2),(0,2)],5,[]⟩]⟩,
  ⟨1,0,720451879,100,.arc [1,3,5] [2,1] 20 [⟨14,9,5,[(14,1),(9,1),(5,1)],3,[]⟩,⟨3,6,2,[(3,1),(6,1),(2,1)],3,[]⟩,⟨3,9,2,[(3,1),(9,1),(2,1),(6,2),(5,2)],5,[]⟩]⟩,
  ⟨4,0,6984168979939,100,.cross 4 5 6 5 9⟩,
  ⟨6,2,38659551271738,100,.cross 6 8 9 11 0⟩,
  ⟨7,2,99999317832475,100,.cross 7 8 9 12 0⟩,
  ⟨4,1,100000000000000,100,.cross 1 2 3 3 2⟩,
  ⟨6,3,100000000000000,100,.cross 3 4 5 6 5⟩,
  ⟨7,5,100000000000000,100,.cross 5 6 7 9 8⟩,
  ⟨5,1,26079661960581,100,.cross 5 6 8 9 11⟩,
  ⟨3,0,14089139162088,100,.cross 0 1 2 0 3⟩,
  ⟨5,2,7843040989781,100,.cross 2 3 4 2 6⟩]

def extras : List (Bonus 27) := [
  ⟨22441359361765,.transfer 4 5 2⟩,
  ⟨50785261031481,.transfer 10 8 5⟩,
  ⟨19421639094664,.transfer 19 12 10⟩,
  ⟨1000000000,.transfer 21 3 11⟩,
  ⟨118676126465250,.transfer 22 14 12⟩,
  ⟨385437462742,.transfer 14 6 3⟩,
  ⟨27945294086828,.transfer 23 19 2⟩,
  ⟨1000000000,.transfer 24 22 8⟩,
  ⟨1000000000,.transfer 25 16 6⟩,
  ⟨1000000000,.transfer 26 16 2⟩]

def pivots : List (Pivot) := [
  ⟨79339699601000,1,2⟩,
  ⟨128372565546006,5,5⟩,
  ⟨63981772511022,7,2⟩]

def book : Plan 27 := ⟨[1,1,1,1,1,1,2],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 2783373054
  | 1,0 => 2268333479
  | 1,1 => 16860701953
  | 2,0 => -539312048
  | 2,1 => -12805857779
  | 2,2 => 8925826799
  | 3,0 => -1648198376
  | 3,1 => 4236854512
  | 3,2 => -14140036142
  | 3,3 => 10726098910
  | 4,0 => 3542447037
  | 4,1 => 104721423
  | 4,2 => 10287226281
  | 4,3 => -5126001465
  | 4,4 => 9039986750
  | 5,0 => -4631938234
  | 5,1 => -6727479202
  | 5,2 => -8156198833
  | 5,3 => -3391074269
  | 5,4 => -9243451649
  | 5,5 => 3337792510
  | 6,0 => 5216576448
  | 6,1 => 4734484976
  | 6,2 => 8438704947
  | 6,3 => 6371954252
  | 6,4 => 6443659046
  | 6,5 => -3788989138
  | 6,6 => 8949202822
  | 7,1 => 5833070795
  | 7,2 => -2176128887
  | 7,3 => -2202737845
  | 7,4 => -11316878660
  | 7,5 => -1624906640
  | 7,6 => -12622274177
  | 7,7 => 2225452916
  | _,_ => 0

def Z (i : Option (Fin 7)) (j : Fin 8) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

set_option Elab.async false

theorem passed : f.verified book = true := by decide +kernel


theorem paid : (f.budget book).chargeOK = true := by decide +kernel

theorem row0 : lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number none = true ∧
    lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 0) = true := by
  decide +kernel

theorem row2 : lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 1) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 2) = true := by
  decide +kernel

theorem row4 : lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 3) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 4) = true := by
  decide +kernel

theorem row6 : lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 5) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 8 (22350/100000))) Z 10000000000 100000000000000 BForm.number (some 6) = true := by
  decide +kernel

theorem negative : (f.budget book).losing_lower (boxLevel 8 (22350/100000)) Z 10000000000 100000000000000 = true := by
  refine BForm.losing_lower_of_rows paid ?_
  intro i
  cases i with
  | none => exact row0.1
  | some i =>
    fin_cases i
    · exact row0.2
    · exact row2.1
    · exact row2.2
    · exact row4.1
    · exact row4.2
    · exact row6.1
    · exact row6.2


theorem exclude {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,1,1,1,1,2])
    (hi : Function.Injective z) : F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert8R10
