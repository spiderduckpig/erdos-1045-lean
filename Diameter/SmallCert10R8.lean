module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R7

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R8

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (78788853530522/100000000000000)
  | 2 => Box.exactRat (110327227934411/100000000000000)
  | 3 => Box.exactRat (141865602338233/100000000000000)
  | 4 => Box.exactRat (220654455868679/100000000000000)
  | 5 => Box.exactRat (229434214452769/100000000000000)
  | 6 => Box.exactRat (246601175353070/100000000000000)
  | 7 => Box.exactRat (267406860613756/100000000000000)
  | 8 => Box.exactRat (288212545874575/100000000000000)
  | 9 => Box.exactRat (305379506774896/100000000000000)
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
  | 2 => ⟨[4],true,false⟩
  | 3 => ⟨[4,5],true,false⟩
  | 4 => ⟨[4,5,6],true,false⟩
  | 5 => ⟨[4,5,6,7],true,false⟩
  | 6 => ⟨[5],true,false⟩
  | 7 => ⟨[5,6],true,false⟩
  | 8 => ⟨[5,6,7],true,false⟩
  | 9 => ⟨[5,6,7,8],true,false⟩
  | 10 => ⟨[6],true,false⟩
  | 11 => ⟨[6,7],true,false⟩
  | 12 => ⟨[6,7,8],true,false⟩
  | 13 => ⟨[6,7,8,9],true,false⟩
  | 14 => ⟨[7],true,false⟩
  | 15 => ⟨[7,8],true,false⟩
  | 16 => ⟨[7,8,9],true,false⟩
  | 17 => ⟨[8],true,false⟩
  | 18 => ⟨[8,9],true,false⟩
  | 19 => ⟨[9],true,false⟩
  | 20 => ⟨[1],true,false⟩
  | 21 => ⟨[3],true,false⟩
  | 22 => ⟨[0,2],false,false⟩
  | 23 => ⟨[1,3],false,false⟩
  | 24 => ⟨[0,3],false,false⟩
  | 25 => ⟨[4,5,6,7,8,9],true,false⟩
  | 26 => ⟨[2,4,5,6],false,false⟩
  | 27 => ⟨[2,4],false,false⟩
  | 28 => ⟨[2,4,5,6,7],false,false⟩
  | 29 => ⟨[2,4,5,6,7,8],false,false⟩
  | 30 => ⟨[4,5,6,7,8],true,false⟩
  | 31 => ⟨[5,6,7,8,9],true,false⟩
  | 32 => ⟨[1,5,6,7,8,9],false,false⟩
  | 33 => ⟨[1,9],false,false⟩
  | 34 => ⟨[1,6,7,8,9],false,false⟩
  | 35 => ⟨[2,4,5,6,7,8,9],false,false⟩
  | 36 => ⟨[2,4,5],false,false⟩
  | 37 => ⟨[1,4,5,6,7,8,9],false,false⟩
  | 38 => ⟨[1,7,8,9],false,false⟩
  | 39 => ⟨[1,8,9],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,2,100000000000000,100,.arc [2] [] 1 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 2 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 3 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 4 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,5,6,7] [] 5 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 6 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 7 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 8 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 9 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 10 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 11 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 12 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 13 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 14 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 15 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 16 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 17 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 18 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 19 []⟩,
  ⟨3,1,100000000000000,100,.arc [1] [] 20 []⟩,
  ⟨3,0,100000000000000,100,.arc [3] [] 21 []⟩,
  ⟨4,0,488689133200200,100,.arc [0,2] [1] 22 [⟨0,1,20,[(0,1),(1,1),(20,1)],3,[]⟩]⟩,
  ⟨1,0,669179621979178,100,.arc [1,3] [1] 23 [⟨20,21,1,[(20,1),(21,1),(1,1)],3,[]⟩]⟩,
  ⟨3,2,55192647066244,100,.arc [3,10] [1] 24 [⟨21,0,25,[(21,1),(0,1),(25,1)],3,[]⟩]⟩,
  ⟨5,2,100000000000000,0,.arc [2,4] [1] 27 [⟨1,2,21,[(1,1),(2,1),(21,1)],3,[]⟩]⟩,
  ⟨6,2,100000000000000,0,.arc [2,4,5] [1] 36 [⟨1,3,21,[(1,1),(3,1),(21,1)],3,[]⟩]⟩,
  ⟨7,3,100000000000000,0,.arc [7,8,9,11] [3] 38 [⟨16,20,0,[(16,1),(20,1),(0,1)],3,[]⟩]⟩,
  ⟨8,3,100000000000000,0,.arc [8,9,11] [2] 39 [⟨18,20,0,[(18,1),(20,1),(0,1)],3,[]⟩]⟩,
  ⟨9,3,100000000000000,0,.arc [9,11] [1] 33 [⟨19,20,0,[(19,1),(20,1),(0,1)],3,[]⟩]⟩,
  ⟨7,2,100000000000000,0,.cross 7 10 11 16 0⟩,
  ⟨8,2,100000000000000,0,.cross 8 10 11 18 0⟩,
  ⟨9,2,100000000000000,30,.cross 9 10 11 19 0⟩,
  ⟨4,1,100000000000000,0,.cross 1 2 3 20 1⟩,
  ⟨5,3,100000000000000,60,.cross 3 4 5 21 2⟩,
  ⟨6,3,100000000000000,30,.cross 3 4 6 21 3⟩,
  ⟨9,4,100000000000000,0,.trivial⟩,
  ⟨5,1,100000000000000,0,.trivial⟩]

def extras : List (Bonus 40) := [
  ⟨10000000000,.transfer 26 7 27⟩,
  ⟨10000000000,.transfer 28 8 27⟩,
  ⟨10000000000,.transfer 29 9 27⟩,
  ⟨283005381046942,.transfer 4 7 2⟩,
  ⟨22658446482857,.transfer 4 10 3⟩,
  ⟨17521044390331,.transfer 5 11 3⟩,
  ⟨111534904976545,.transfer 30 9 2⟩,
  ⟨237780579237734,.transfer 30 12 3⟩,
  ⟨121241980761354,.transfer 30 15 4⟩,
  ⟨558081015055767,.transfer 25 16 4⟩,
  ⟨129873897131606,.transfer 7 10 6⟩,
  ⟨45776138029015,.transfer 8 11 6⟩,
  ⟨210103632169207,.transfer 31 18 8⟩,
  ⟨10000000000,.transfer 32 33 9⟩,
  ⟨64977126994394,.transfer 12 17 11⟩,
  ⟨17521044390518,.transfer 13 18 11⟩,
  ⟨10000000000,.transfer 34 33 12⟩,
  ⟨179196707102354,.transfer 15 17 14⟩,
  ⟨4058021674299,.transfer 16 18 14⟩,
  ⟨276835293340250,.transfer 16 19 15⟩,
  ⟨310070945975585,.transfer 35 31 27⟩,
  ⟨217501044390518,.transfer 35 13 36⟩,
  ⟨159700389924165,.transfer 37 38 4⟩,
  ⟨217501044390331,.transfer 37 39 5⟩,
  ⟨310086917611447,.transfer 37 33 30⟩]

def pivots : List (Pivot) := [
  ⟨204614221718466,5,4⟩]

def book : Plan 40 := ⟨[1,1,1,1,6],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 27393344453
  | 1,0 => 11916033223
  | 1,1 => 23603730997
  | 2,0 => -5361270505
  | 2,1 => -23701163686
  | 2,2 => 12280710248
  | 3,0 => -3883437780
  | 3,1 => 16144677464
  | 3,2 => -17938235367
  | 3,3 => 6275408724
  | 4,0 => 24256814382
  | 4,1 => -14536249413
  | 4,2 => 1282149588
  | 4,3 => -4969254185
  | 4,4 => 19563740878
  | 5,0 => -3735804575
  | 5,1 => 1886075683
  | 5,2 => 1668916638
  | 5,3 => -1589983802
  | 5,4 => -9501310692
  | 5,5 => 17535726309
  | 6,0 => -1502061583
  | 6,1 => 758423097
  | 6,2 => 467970322
  | 6,3 => -595749336
  | 6,4 => 1833060739
  | 6,5 => -6581710169
  | 6,6 => 12360198215
  | 7,0 => 2211067975
  | 7,1 => -939531070
  | 7,2 => -1187926834
  | 7,3 => 390361525
  | 7,4 => -3461260241
  | 7,5 => -1387314874
  | 7,6 => -5382533827
  | 7,7 => 12870028646
  | 8,0 => 2010869211
  | 8,1 => -838386092
  | 8,2 => -1080186366
  | 8,3 => 314070422
  | 8,4 => -3177926226
  | 8,5 => -1307070629
  | 8,6 => -211170371
  | 8,7 => -1926197825
  | 8,8 => 8349482701
  | 9,0 => 4160104202
  | 9,1 => -1904903359
  | 9,2 => -2200445232
  | 9,3 => 1185564738
  | 9,4 => -14140424268
  | 9,5 => -6491586723
  | 9,6 => -928346999
  | 9,7 => -6297343976
  | 9,8 => -9901150366
  | 9,9 => 13651856589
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,1,1,6])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R8
