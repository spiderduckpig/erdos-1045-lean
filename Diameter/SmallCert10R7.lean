module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R6

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R7

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (27856291487513/100000000000000)
  | 2 => Box.exactRat (67587437000850/100000000000000)
  | 3 => Box.pi / Box.exactRat 3
  | 4 => Box.exactRat (141852073238470/100000000000000)
  | 5 => Box.exactRat (181583218751806/100000000000000)
  | 6 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 7 => Box.exactRat (228750030523676/100000000000000)
  | 8 => Box.exactRat (261799387799149/100000000000000)
  | 9 => Box.exactRat (294848745074623/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 1 => some 0
  | 2 => some 1
  | 4 => some 2
  | 5 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 38) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[0,1],true,false⟩
  | 2 => ⟨[1],true,false⟩
  | 3 => ⟨[1,2],true,false⟩
  | 4 => ⟨[1,2,6],false,false⟩
  | 5 => ⟨[6],true,false⟩
  | 6 => ⟨[3,4,5],true,true⟩
  | 7 => ⟨[2],true,false⟩
  | 8 => ⟨[2,6],false,false⟩
  | 9 => ⟨[2,6,7],false,false⟩
  | 10 => ⟨[6,7],true,false⟩
  | 11 => ⟨[6,7,8],true,false⟩
  | 12 => ⟨[7],true,false⟩
  | 13 => ⟨[7,8],true,false⟩
  | 14 => ⟨[7,8,9],true,false⟩
  | 15 => ⟨[8],true,false⟩
  | 16 => ⟨[8,9],true,false⟩
  | 17 => ⟨[3,8,9],false,false⟩
  | 18 => ⟨[3],true,false⟩
  | 19 => ⟨[0,1,2],true,true⟩
  | 20 => ⟨[9],true,false⟩
  | 21 => ⟨[3,9],false,false⟩
  | 22 => ⟨[3,4],true,false⟩
  | 23 => ⟨[4],true,false⟩
  | 24 => ⟨[4,5],true,false⟩
  | 25 => ⟨[0,4,5],false,false⟩
  | 26 => ⟨[6,7,8,9],true,true⟩
  | 27 => ⟨[5],true,false⟩
  | 28 => ⟨[0,5],false,false⟩
  | 29 => ⟨[0,1,5],false,false⟩
  | 30 => ⟨[1,2,6,7],false,false⟩
  | 31 => ⟨[1,2,6,7,8],false,false⟩
  | 32 => ⟨[2,6,7,8],false,false⟩
  | 33 => ⟨[3,7,8,9],false,false⟩
  | 34 => ⟨[3,4,7,8,9],false,false⟩
  | 35 => ⟨[3,4,8,9],false,false⟩
  | 36 => ⟨[3,4,9],false,false⟩
  | 37 => ⟨[0,1,4,5],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 38 := ⟨ref,free,coord,keys⟩

def rows : List (Row 38) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨2,0,100000000000000,100,.arc [0,1] [] 1 []⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 2 []⟩,
  ⟨6,1,100000000000000,100,.arc [1,2] [] 3 []⟩,
  ⟨7,1,7148813826,100,.arc [1,2,6] [2] 4 [⟨3,5,6,[(3,1),(5,1),(6,1)],3,[]⟩]⟩,
  ⟨6,2,100000000000000,100,.arc [2] [] 7 []⟩,
  ⟨7,2,100000000000000,100,.arc [2,6] [1] 8 [⟨7,5,6,[(7,1),(5,1),(6,1)],3,[]⟩]⟩,
  ⟨8,2,14261007758167,100,.arc [2,6,7] [1] 9 [⟨7,10,6,[(7,1),(10,1),(6,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 5 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 10 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 11 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 12 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 13 []⟩,
  ⟨7,3,100000000000000,100,.arc [7,8,9] [] 14 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 15 []⟩,
  ⟨8,3,100000000000000,100,.arc [8,9] [] 16 []⟩,
  ⟨8,4,5786627770,100,.arc [8,9,13] [2] 17 [⟨16,18,19,[(16,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨9,3,100000000000000,100,.arc [9] [] 20 []⟩,
  ⟨9,4,95532008608491,100,.arc [9,13] [1] 21 [⟨20,18,19,[(20,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 18 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 22 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 23 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5] [] 24 []⟩,
  ⟨4,1,28261765425118,100,.arc [4,5,10] [2] 25 [⟨24,0,26,[(24,1),(0,1),(26,1)],3,[]⟩]⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 27 []⟩,
  ⟨5,1,57936570024222,100,.arc [5,10] [1] 28 [⟨27,0,26,[(27,1),(0,1),(26,1)],3,[]⟩]⟩,
  ⟨5,2,74226374879678,100,.arc [5,10,11] [1] 29 [⟨27,1,26,[(27,1),(1,1),(26,1)],3,[]⟩]⟩,
  ⟨7,1,99992851186174,100,.cross 7 10 11 14 0⟩,
  ⟨8,1,100000000000000,100,.cross 8 10 11 16 0⟩,
  ⟨9,1,100000000000000,100,.cross 9 10 11 20 0⟩,
  ⟨8,2,85738992241833,100,.cross 8 10 12 16 1⟩,
  ⟨9,2,100000000000000,100,.cross 9 10 12 20 1⟩,
  ⟨7,4,100000000000000,100,.cross 4 6 7 24 5⟩,
  ⟨7,5,100000000000000,100,.cross 5 6 7 27 5⟩,
  ⟨8,4,99994213372230,100,.cross 4 6 8 24 10⟩,
  ⟨8,5,100000000000000,100,.cross 5 6 8 27 10⟩,
  ⟨9,4,4467991391509,100,.cross 4 6 9 24 11⟩,
  ⟨9,5,100000000000000,100,.cross 5 6 9 27 11⟩,
  ⟨4,1,71738234574882,100,.cross 1 3 4 3 18⟩,
  ⟨4,2,100000000000000,100,.cross 2 3 4 7 18⟩,
  ⟨5,1,42063429975778,100,.cross 1 3 5 3 22⟩,
  ⟨5,2,25773625120322,100,.cross 2 3 5 7 22⟩]

def extras : List (Bonus 38) := [
  ⟨20069894599901,.transfer 3 7 2⟩,
  ⟨17963344568,.transfer 30 9 2⟩,
  ⟨10000000000,.transfer 31 15 30⟩,
  ⟨10000000000,.transfer 32 15 9⟩,
  ⟨17551581635,.transfer 33 21 13⟩,
  ⟨10000000000,.transfer 34 23 33⟩,
  ⟨10000000000,.transfer 35 36 15⟩,
  ⟨17442462254,.transfer 36 23 21⟩,
  ⟨10000000000,.transfer 37 29 23⟩]

def pivots : List (Pivot) := []

def book : Plan 38 := ⟨[3,3,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 8842239464
  | 1,1 => 13508785375
  | 2,1 => -10784231420
  | 2,2 => 12977409808
  | 3,1 => -608726509
  | 3,2 => -247952842
  | 3,3 => 15703359839
  | 4,1 => -2363268898
  | 4,2 => -4920513617
  | 4,3 => -10488890781
  | 4,4 => 7249583208
  | 5,1 => 552363220
  | 5,2 => -6838523708
  | 5,3 => 112606286
  | 5,4 => -4155670725
  | 5,5 => 22757286414
  | 6,1 => 268241043
  | 6,2 => 566649975
  | 6,3 => 1035001195
  | 6,4 => 2469343909
  | 6,5 => -8262313629
  | 6,6 => 17704046932
  | 7,1 => 76666439
  | 7,2 => 304717053
  | 7,3 => -5589685102
  | 7,4 => -6826095842
  | 7,5 => -4975417583
  | 7,6 => -12457373242
  | 7,7 => 17798096664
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [3,3,4])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 3 = Real.pi/3 at ha
  change p.t 6 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R7
