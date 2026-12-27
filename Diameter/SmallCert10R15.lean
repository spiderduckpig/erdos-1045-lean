module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R14

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R15

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (15434936721257/100000000000000)
  | 2 => Box.exactRat (28498738599950/100000000000000)
  | 3 => Box.exactRat (51532729350136/100000000000000)
  | 4 => Box.exactRat (84072401957675/100000000000000)
  | 5 => Box.exactRat (118917453219019/100000000000000)
  | 6 => Box.exactRat (221320706678137/100000000000000)
  | 7 => Box.exactRat (238768524768471/100000000000000)
  | 8 => Box.exactRat (267216495286902/100000000000000)
  | 9 => Box.exactRat (294582028252029/100000000000000)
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
  | 2 => ⟨[2,3],true,false⟩
  | 3 => ⟨[2,3,4],true,false⟩
  | 4 => ⟨[3],true,false⟩
  | 5 => ⟨[3,4],true,false⟩
  | 6 => ⟨[4],true,false⟩
  | 7 => ⟨[6],true,false⟩
  | 8 => ⟨[6,7],true,false⟩
  | 9 => ⟨[6,7,8],true,false⟩
  | 10 => ⟨[6,7,8,9],true,false⟩
  | 11 => ⟨[7],true,false⟩
  | 12 => ⟨[7,8],true,false⟩
  | 13 => ⟨[7,8,9],true,false⟩
  | 14 => ⟨[8],true,false⟩
  | 15 => ⟨[8,9],true,false⟩
  | 16 => ⟨[9],true,false⟩
  | 17 => ⟨[1],true,false⟩
  | 18 => ⟨[5],true,false⟩
  | 19 => ⟨[0,2,3,4],false,false⟩
  | 20 => ⟨[1,5],false,false⟩
  | 21 => ⟨[0,5],false,false⟩
  | 22 => ⟨[2,3,4,6,7],false,false⟩
  | 23 => ⟨[2,3,4,6],false,false⟩
  | 24 => ⟨[2,3,4,6,7,8],false,false⟩
  | 25 => ⟨[4,6,7,8],false,false⟩
  | 26 => ⟨[3,4,6,7],false,false⟩
  | 27 => ⟨[3,4,6],false,false⟩
  | 28 => ⟨[3,4,6,7,8],false,false⟩
  | 29 => ⟨[3,4,6,7,8,9],false,false⟩
  | 30 => ⟨[4,6,7,8,9],false,false⟩
  | 31 => ⟨[1,7,8,9],false,false⟩
  | 32 => ⟨[1,8,9],false,false⟩
  | 33 => ⟨[2,3,4,6,7,8,9],false,false⟩
  | 34 => ⟨[1,6,7,8,9],false,false⟩
  | 35 => ⟨[0,2],false,false⟩
  | 36 => ⟨[0,2,3],false,false⟩
  | 37 => ⟨[4,6],false,false⟩
  | 38 => ⟨[4,6,7],false,false⟩
  | 39 => ⟨[1,9],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 1 []⟩,
  ⟨4,2,100000000000000,100,.arc [2,3] [] 2 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,3,4] [] 3 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 4 []⟩,
  ⟨6,3,100000000000000,100,.arc [3,4] [] 5 []⟩,
  ⟨6,4,100000000000000,100,.arc [4] [] 6 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 7 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 8 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 9 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 10 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 11 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 12 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 13 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 14 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 15 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 16 []⟩,
  ⟨5,1,100000000000000,100,.arc [1] [] 17 []⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 18 []⟩,
  ⟨6,0,9806772040,100,.arc [0,2,3,4] [1] 19 [⟨0,3,17,[(0,1),(3,1),(17,1)],3,[]⟩]⟩,
  ⟨1,0,429079261036993,100,.arc [1,5] [1] 20 [⟨17,18,3,[(17,1),(18,1),(3,1)],3,[]⟩]⟩,
  ⟨5,2,186346827427169,100,.arc [5,10] [1] 21 [⟨18,0,10,[(18,1),(0,1),(10,1)],3,[]⟩]⟩,
  ⟨3,0,100000000000000,0,.arc [0,2] [1] 35 [⟨0,1,17,[(0,1),(1,1),(17,1)],3,[]⟩]⟩,
  ⟨4,0,100000000000000,0,.arc [0,2,3] [1] 36 [⟨0,2,17,[(0,1),(2,1),(17,1)],3,[]⟩]⟩,
  ⟨7,2,100000000000000,0,.arc [2,3,4,6] [3] 23 [⟨3,7,18,[(3,1),(7,1),(18,1)],3,[]⟩]⟩,
  ⟨7,3,100000000000000,0,.arc [3,4,6] [2] 27 [⟨5,7,18,[(5,1),(7,1),(18,1)],3,[]⟩]⟩,
  ⟨7,4,100000000000000,0,.arc [4,6] [1] 37 [⟨6,7,18,[(6,1),(7,1),(18,1)],3,[]⟩]⟩,
  ⟨8,4,100000000000000,0,.arc [4,6,7] [1] 38 [⟨6,8,18,[(6,1),(8,1),(18,1)],3,[]⟩]⟩,
  ⟨9,4,100000000000000,0,.arc [4,6,7,8] [1] 25 [⟨6,9,18,[(6,1),(9,1),(18,1)],3,[]⟩]⟩,
  ⟨8,5,100000000000000,0,.arc [8,9,11] [2] 32 [⟨15,17,0,[(15,1),(17,1),(0,1)],3,[]⟩]⟩,
  ⟨9,5,100000000000000,0,.arc [9,11] [1] 39 [⟨16,17,0,[(16,1),(17,1),(0,1)],3,[]⟩]⟩,
  ⟨8,2,100000000000000,30,.cross 8 10 11 15 0⟩,
  ⟨9,2,100000000000000,30,.cross 9 10 11 16 0⟩,
  ⟨3,1,100000000000000,30,.cross 1 2 3 17 1⟩,
  ⟨4,1,100000000000000,30,.cross 1 2 4 17 2⟩,
  ⟨7,5,100000000000000,30,.cross 5 6 7 18 7⟩,
  ⟨8,3,100000000000000,0,.trivial⟩,
  ⟨9,3,100000000000000,0,.trivial⟩]

def extras : List (Bonus 40) := [
  ⟨24142341160213,.transfer 2 4 1⟩,
  ⟨10000000000,.transfer 22 11 23⟩,
  ⟨10000000000,.transfer 24 25 2⟩,
  ⟨177781810610428,.transfer 5 6 4⟩,
  ⟨10000000000,.transfer 26 11 27⟩,
  ⟨18778127823,.transfer 28 25 4⟩,
  ⟨10000000000,.transfer 29 16 28⟩,
  ⟨118072575802043,.transfer 30 16 25⟩,
  ⟨126709801066510,.transfer 10 16 9⟩,
  ⟨229462632199015,.transfer 13 15 11⟩,
  ⟨58204844650716,.transfer 13 16 12⟩,
  ⟨10000000000,.transfer 31 32 11⟩,
  ⟨71972068284434,.transfer 15 16 14⟩,
  ⟨169862182185550,.transfer 33 13 23⟩,
  ⟨176454982485408,.transfer 34 32 8⟩]

def pivots : List (Pivot) := [
  ⟨213763431119157,3,6⟩,
  ⟨527884307648123,5,5⟩]

def book : Plan 40 := ⟨[1,1,3,1,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 14782377971
  | 1,0 => 2431816191
  | 1,1 => 37334458637
  | 2,0 => -2810585688
  | 2,1 => -20760461260
  | 2,2 => 22792550339
  | 3,0 => -4292513999
  | 3,1 => 2921701959
  | 3,2 => -14270529866
  | 3,3 => 20235235821
  | 4,0 => 2037053773
  | 4,1 => 1212959090
  | 4,2 => -6559868305
  | 4,3 => -4576148089
  | 4,4 => 16373625738
  | 5,0 => 1471430537
  | 5,1 => -2325363996
  | 5,2 => -5453351670
  | 5,3 => -16581433627
  | 5,4 => -16732932423
  | 5,5 => 8816215669
  | 6,0 => 9016722195
  | 6,1 => -2534479514
  | 6,2 => 6863496980
  | 6,3 => 9142573767
  | 6,4 => 13105928754
  | 6,5 => -10735904666
  | 6,6 => 22225605543
  | 7,0 => -9172889424
  | 7,1 => 597577613
  | 7,2 => -769903761
  | 7,3 => -4598345700
  | 7,4 => -4768478178
  | 7,5 => -3273232405
  | 7,6 => -16050492039
  | 7,7 => 20848037693
  | 8,0 => 1658648966
  | 8,1 => 15659134
  | 8,2 => 35652631
  | 8,3 => 374607481
  | 8,4 => -2728186376
  | 8,5 => 178812032
  | 8,6 => -2671832500
  | 8,7 => -3563088312
  | 8,8 => 16305066993
  | 9,0 => 1920701761
  | 9,1 => 3045455760
  | 9,2 => -2175561264
  | 9,3 => -1566651019
  | 9,4 => -2028665567
  | 9,5 => -7186585087
  | 9,6 => -1766357840
  | 9,7 => -5641919143
  | 9,8 => -11031330607
  | 9,9 => 11580541307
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,3,1,4])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R15
