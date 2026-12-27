module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R16

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R17

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (87866259084920/100000000000000)
  | 2 => Box.exactRat (119949960964092/100000000000000)
  | 3 => Box.exactRat (144002262790775/100000000000000)
  | 4 => Box.exactRat (172049380468155/100000000000000)
  | 5 => Box.exactRat (210251166335236/100000000000000)
  | 6 => Box.exactRat (226706444508045/100000000000000)
  | 7 => Box.exactRat (241843028412068/100000000000000)
  | 8 => Box.exactRat (267389351008613/100000000000000)
  | 9 => Box.exactRat (295251575518460/100000000000000)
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
  | 2 => ⟨[6],true,false⟩
  | 3 => ⟨[6,7],true,false⟩
  | 4 => ⟨[6,7,8],true,false⟩
  | 5 => ⟨[7],true,false⟩
  | 6 => ⟨[7,8],true,false⟩
  | 7 => ⟨[7,8,9],true,false⟩
  | 8 => ⟨[8],true,false⟩
  | 9 => ⟨[8,9],true,false⟩
  | 10 => ⟨[9],true,false⟩
  | 11 => ⟨[1],true,false⟩
  | 12 => ⟨[1,2],true,false⟩
  | 13 => ⟨[2],true,false⟩
  | 14 => ⟨[4],true,false⟩
  | 15 => ⟨[4,5],true,false⟩
  | 16 => ⟨[5],true,false⟩
  | 17 => ⟨[0,3],false,false⟩
  | 18 => ⟨[1,2,4,5],false,false⟩
  | 19 => ⟨[0,4,5],false,false⟩
  | 20 => ⟨[6,7,8,9],true,false⟩
  | 21 => ⟨[3,6,7],false,false⟩
  | 22 => ⟨[3,6],false,false⟩
  | 23 => ⟨[3,6,7,8],false,false⟩
  | 24 => ⟨[1,6,7,8,9],false,false⟩
  | 25 => ⟨[1,8,9],false,false⟩
  | 26 => ⟨[1,7,8,9],false,false⟩
  | 27 => ⟨[1,2,7,8,9],false,false⟩
  | 28 => ⟨[1,2,4,7,8,9],false,false⟩
  | 29 => ⟨[1,2,4,9],false,false⟩
  | 30 => ⟨[1,2,8,9],false,false⟩
  | 31 => ⟨[1,2,4,8,9],false,false⟩
  | 32 => ⟨[2,4],false,false⟩
  | 33 => ⟨[1,2,9],false,false⟩
  | 34 => ⟨[1,9],false,false⟩
  | 35 => ⟨[3,6,7,8,9],false,false⟩
  | 36 => ⟨[1,2,6,7,8,9],false,false⟩
  | 37 => ⟨[1,2,4],false,false⟩
  | 38 => ⟨[2,4,5],false,false⟩
  | 39 => ⟨[0,5],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨3,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨6,3,100000000000000,100,.arc [3] [] 1 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 2 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 3 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 4 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 5 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 6 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 7 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 8 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 9 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 10 []⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 11 []⟩,
  ⟨4,1,100000000000000,100,.arc [1,2] [] 12 []⟩,
  ⟨4,2,100000000000000,100,.arc [2] [] 13 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 14 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5] [] 15 []⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 16 []⟩,
  ⟨6,0,144642554752166,100,.arc [0,3] [1] 17 [⟨0,1,12,[(0,1),(1,1),(12,1)],3,[]⟩]⟩,
  ⟨1,0,9033653024,100,.arc [1,2,4,5] [2] 18 [⟨12,15,1,[(12,1),(15,1),(1,1)],3,[]⟩]⟩,
  ⟨4,3,126027240645420,100,.arc [4,5,10] [2] 19 [⟨15,0,20,[(15,1),(0,1),(20,1)],3,[]⟩]⟩,
  ⟨7,3,100000000000000,0,.arc [3,6] [1] 22 [⟨1,2,15,[(1,1),(2,1),(15,1)],3,[]⟩]⟩,
  ⟨8,2,100000000000000,0,.arc [8,9,11] [2] 25 [⟨9,11,0,[(9,1),(11,1),(0,1)],3,[]⟩]⟩,
  ⟨9,2,100000000000000,0,.arc [9,11] [1] 34 [⟨10,11,0,[(10,1),(11,1),(0,1)],3,[]⟩]⟩,
  ⟨9,4,100000000000000,0,.arc [9,11,12] [1] 33 [⟨10,12,0,[(10,1),(12,1),(0,1)],3,[]⟩]⟩,
  ⟨5,1,100000000000000,0,.arc [1,2,4] [2] 37 [⟨12,14,1,[(12,1),(14,1),(1,1)],3,[]⟩]⟩,
  ⟨5,2,100000000000000,30,.arc [2,4] [1] 32 [⟨13,14,1,[(13,1),(14,1),(1,1)],3,[]⟩]⟩,
  ⟨2,0,100000000000000,30,.arc [2,4,5] [1] 38 [⟨13,15,1,[(13,1),(15,1),(1,1)],3,[]⟩]⟩,
  ⟨5,3,100000000000000,60,.arc [5,10] [1] 39 [⟨16,0,20,[(16,1),(0,1),(20,1)],3,[]⟩]⟩,
  ⟨8,3,100000000000000,0,.cross 8 10 11 9 0⟩,
  ⟨9,3,100000000000000,30,.cross 9 10 11 10 0⟩,
  ⟨6,1,100000000000000,30,.cross 1 3 4 12 1⟩,
  ⟨6,2,100000000000000,30,.cross 2 3 4 13 1⟩,
  ⟨7,4,100000000000000,80,.cross 4 6 7 15 2⟩,
  ⟨7,5,100000000000000,130,.cross 5 6 7 16 2⟩,
  ⟨8,4,100000000000000,60,.cross 4 6 8 15 3⟩,
  ⟨8,5,100000000000000,130,.cross 5 6 8 16 3⟩,
  ⟨9,5,100000000000000,130,.cross 5 6 9 16 4⟩,
  ⟨7,2,100000000000000,0,.trivial⟩]

def extras : List (Bonus 40) := [
  ⟨10000000000,.transfer 21 5 22⟩,
  ⟨10000000000,.transfer 23 6 22⟩,
  ⟨107652123079553,.transfer 3 5 2⟩,
  ⟨44800590313618,.transfer 4 6 2⟩,
  ⟨72349113385116,.transfer 20 7 2⟩,
  ⟨10000000000,.transfer 24 25 3⟩,
  ⟨132357630576561,.transfer 26 25 5⟩,
  ⟨10000000000,.transfer 27 13 26⟩,
  ⟨10000000000,.transfer 28 29 6⟩,
  ⟨10000000000,.transfer 30 13 25⟩,
  ⟨10000000000,.transfer 31 32 25⟩,
  ⟨40593460204732,.transfer 33 13 34⟩,
  ⟨16795244122,.transfer 29 32 34⟩,
  ⟨88445369275445,.transfer 12 13 11⟩,
  ⟨141137329696799,.transfer 15 16 14⟩,
  ⟨64146812701238,.transfer 35 7 22⟩,
  ⟨268992807376269,.transfer 36 33 4⟩]

def pivots : List (Pivot) := [
  ⟨127083637297160,1,1⟩,
  ⟨332197055769920,5,3⟩]

def book : Plan 40 := ⟨[1,2,1,2,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 12242111213
  | 1,0 => 11130883724
  | 1,1 => 21700582535
  | 2,0 => 2249872547
  | 2,1 => -10375536950
  | 2,2 => 17811941902
  | 3,0 => -10300988175
  | 3,1 => -7028838190
  | 3,2 => -16076460541
  | 3,3 => 15781722409
  | 4,0 => 5441595616
  | 4,1 => -4012457075
  | 4,2 => 2838341649
  | 4,3 => -24119435308
  | 4,4 => 11004046340
  | 5,0 => -982931571
  | 5,1 => -2886528646
  | 5,2 => -4849483276
  | 5,3 => -836683975
  | 5,4 => -10174931344
  | 5,5 => 9052477828
  | 6,0 => 4150957315
  | 6,1 => 7596991516
  | 6,2 => 1358279874
  | 6,3 => 16166229514
  | 6,4 => 3869598309
  | 6,5 => -5143646681
  | 6,6 => 19901845660
  | 7,0 => -4685824227
  | 7,1 => 4116821380
  | 7,2 => 902786604
  | 7,3 => -4538647645
  | 7,4 => -164217756
  | 7,5 => 746480242
  | 7,6 => -7005730659
  | 7,7 => 14382938847
  | 8,0 => 4806231862
  | 8,1 => -2272849055
  | 8,2 => -2165183585
  | 8,3 => -81393229
  | 8,4 => -2453330489
  | 8,5 => -3934496202
  | 8,6 => -14413576390
  | 8,7 => -4809430468
  | 8,8 => 19207167153
  | 9,0 => 6425713672
  | 9,1 => -596647493
  | 9,2 => -4148166015
  | 9,3 => -552906424
  | 9,4 => -3536557123
  | 9,5 => -5369132244
  | 9,6 => -1252715709
  | 9,7 => -3256202733
  | 9,8 => -18319055569
  | 9,9 => 17022220664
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,1,2,4])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R17
