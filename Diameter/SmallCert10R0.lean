module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert8R8
import Diameter.BuildAfterMatrixRoot90Gram

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R0

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / Box.exactRat 3
  | 2 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 3 => Box.exactRat (214814291281311/100000000000000)
  | 4 => Box.exactRat (226608116958616/100000000000000)
  | 5 => Box.exactRat (243012517156096/100000000000000)
  | 6 => Box.exactRat (261799387799286/100000000000000)
  | 7 => Box.exactRat (280586258442046/100000000000000)
  | 8 => Box.exactRat (296990658639676/100000000000000)
  | 9 => Box.exactRat (308784484316960/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 3 => some 0
  | 4 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 35) : Key :=
  match i.val with
  | 0 => ⟨[2],true,false⟩
  | 1 => ⟨[2,3],true,false⟩
  | 2 => ⟨[2,3,4],true,false⟩
  | 3 => ⟨[2,3,4,5],true,false⟩
  | 4 => ⟨[2,3,4,5,6],true,false⟩
  | 5 => ⟨[2,3,4,5,6,7],true,false⟩
  | 6 => ⟨[2,3,4,5,6,7,8],true,false⟩
  | 7 => ⟨[3],true,false⟩
  | 8 => ⟨[3,4],true,false⟩
  | 9 => ⟨[3,4,5],true,false⟩
  | 10 => ⟨[3,4,5,6],true,false⟩
  | 11 => ⟨[3,4,5,6,7],true,false⟩
  | 12 => ⟨[3,4,5,6,7,8],true,false⟩
  | 13 => ⟨[3,4,5,6,7,8,9],true,false⟩
  | 14 => ⟨[4],true,false⟩
  | 15 => ⟨[4,5],true,false⟩
  | 16 => ⟨[4,5,6],true,false⟩
  | 17 => ⟨[4,5,6,7],true,false⟩
  | 18 => ⟨[4,5,6,7,8],true,false⟩
  | 19 => ⟨[4,5,6,7,8,9],true,false⟩
  | 20 => ⟨[5],true,false⟩
  | 21 => ⟨[5,6],true,false⟩
  | 22 => ⟨[5,6,7],true,false⟩
  | 23 => ⟨[5,6,7,8],true,false⟩
  | 24 => ⟨[5,6,7,8,9],true,false⟩
  | 25 => ⟨[6],true,false⟩
  | 26 => ⟨[6,7],true,false⟩
  | 27 => ⟨[6,7,8],true,false⟩
  | 28 => ⟨[6,7,8,9],true,false⟩
  | 29 => ⟨[7],true,false⟩
  | 30 => ⟨[7,8],true,false⟩
  | 31 => ⟨[7,8,9],true,false⟩
  | 32 => ⟨[8],true,false⟩
  | 33 => ⟨[8,9],true,false⟩
  | 34 => ⟨[9],true,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 35 := ⟨ref,free,coord,keys⟩

def rows : List (Row 35) := [
  ⟨3,2,100000000000000,100,.arc [2] [] 0 []⟩,
  ⟨4,2,100000000000000,100,.arc [2,3] [] 1 []⟩,
  ⟨5,2,100000000000000,100,.arc [2,3,4] [] 2 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,3,4,5] [] 3 []⟩,
  ⟨7,2,100000000000000,100,.arc [2,3,4,5,6] [] 4 []⟩,
  ⟨8,2,100000000000000,100,.arc [2,3,4,5,6,7] [] 5 []⟩,
  ⟨9,2,100000000000000,100,.arc [2,3,4,5,6,7,8] [] 6 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 7 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 8 []⟩,
  ⟨6,3,100000000000000,100,.arc [3,4,5] [] 9 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,4,5,6] [] 10 []⟩,
  ⟨8,3,100000000000000,100,.arc [3,4,5,6,7] [] 11 []⟩,
  ⟨9,3,100000000000000,100,.arc [3,4,5,6,7,8] [] 12 []⟩,
  ⟨3,1,100000000000000,100,.arc [3,4,5,6,7,8,9] [] 13 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 14 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 15 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 16 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,5,6,7] [] 17 []⟩,
  ⟨9,4,100000000000000,100,.arc [4,5,6,7,8] [] 18 []⟩,
  ⟨4,1,100000000000000,100,.arc [4,5,6,7,8,9] [] 19 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 20 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 21 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 22 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 23 []⟩,
  ⟨5,1,100000000000000,100,.arc [5,6,7,8,9] [] 24 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 25 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 26 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 27 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 28 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 29 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 30 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 31 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 32 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 33 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 34 []⟩]

def extras : List (Bonus 35) := [
  ⟨8665253623128,.transfer 1 7 0⟩,
  ⟨2677305512632,.transfer 2 8 0⟩,
  ⟨74527158877456,.transfer 28 33 26⟩,
  ⟨111428187770654,.transfer 28 34 27⟩,
  ⟨107715166063916,.transfer 31 33 29⟩,
  ⟨119048800322241,.transfer 31 34 30⟩,
  ⟨145558280479723,.transfer 33 34 32⟩]

def pivots : List (Pivot) := []

def book : Plan 35 := ⟨[1,1,8],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 35340372659
  | 1,1 => 49450656167
  | 2,1 => -12629083797
  | 2,2 => 39499886505
  | 3,1 => -4817439350
  | 3,2 => -13104712349
  | 3,3 => 34722780438
  | 4,1 => -2678719008
  | 4,2 => -5599880821
  | 4,3 => -13745027545
  | 4,4 => 32749611047
  | 5,1 => -1780946292
  | 5,2 => -3404622286
  | 5,3 => -6522218727
  | 5,4 => -15403553616
  | 5,5 => 32685328410
  | 6,1 => -1357490870
  | 6,2 => -2486892898
  | 6,3 => -4352189486
  | 6,4 => -5282033234
  | 6,5 => -10377797473
  | 6,6 => 29209514337
  | 7,1 => -1153003695
  | 7,2 => -2068112133
  | 7,3 => -3476838583
  | 7,4 => -2034787308
  | 7,5 => -2059176080
  | 7,6 => -1992172123
  | 7,7 => 16922784264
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,8])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at ha
  change p.t 2 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R0
