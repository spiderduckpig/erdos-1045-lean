module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R1

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R10

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (57013316336636/100000000000000)
  | 2 => Box.exactRat (79492662905832/100000000000000)
  | 3 => Box.exactRat (131748101375413/100000000000000)
  | 4 => Box.exactRat (171950208653549/100000000000000)
  | 5 => Box.exactRat (205269349976943/100000000000000)
  | 6 => Box.exactRat (222420086490157/100000000000000)
  | 7 => Box.exactRat (235466700561781/100000000000000)
  | 8 => Box.exactRat (261025774879195/100000000000000)
  | 9 => Box.exactRat (290770107569346/100000000000000)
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
  | 2 => ⟨[2,6],false,false⟩
  | 3 => ⟨[6],true,false⟩
  | 4 => ⟨[3,4,5],true,false⟩
  | 5 => ⟨[2,6,7],false,false⟩
  | 6 => ⟨[6,7],true,false⟩
  | 7 => ⟨[6,7,8],true,false⟩
  | 8 => ⟨[6,7,8,9],true,false⟩
  | 9 => ⟨[7],true,false⟩
  | 10 => ⟨[7,8],true,false⟩
  | 11 => ⟨[7,8,9],true,false⟩
  | 12 => ⟨[8],true,false⟩
  | 13 => ⟨[8,9],true,false⟩
  | 14 => ⟨[9],true,false⟩
  | 15 => ⟨[1,9],false,false⟩
  | 16 => ⟨[1],true,false⟩
  | 17 => ⟨[1,3],false,false⟩
  | 18 => ⟨[3],true,false⟩
  | 19 => ⟨[1,3,4],false,false⟩
  | 20 => ⟨[3,4],true,false⟩
  | 21 => ⟨[4],true,false⟩
  | 22 => ⟨[4,5],true,false⟩
  | 23 => ⟨[0,4,5],false,false⟩
  | 24 => ⟨[5],true,false⟩
  | 25 => ⟨[0,5],false,false⟩
  | 26 => ⟨[0,2],false,false⟩
  | 27 => ⟨[2,6,7,8],false,false⟩
  | 28 => ⟨[1,7,8,9],false,false⟩
  | 29 => ⟨[1,3,7,8,9],false,false⟩
  | 30 => ⟨[1,3,4,7,8,9],false,false⟩
  | 31 => ⟨[1,8,9],false,false⟩
  | 32 => ⟨[1,3,8,9],false,false⟩
  | 33 => ⟨[1,3,4,8,9],false,false⟩
  | 34 => ⟨[1,3,9],false,false⟩
  | 35 => ⟨[1,3,4,9],false,false⟩
  | 36 => ⟨[2,6,7,8,9],false,false⟩
  | 37 => ⟨[1,6,7,8,9],false,false⟩
  | 38 => ⟨[1,3,4,5],false,false⟩
  | 39 => ⟨[0,3,4,5],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨6,2,100000000000000,100,.arc [2] [] 1 []⟩,
  ⟨7,2,100000000000000,100,.arc [2,6] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨8,2,100000000000000,100,.arc [2,6,7] [1] 5 [⟨1,6,4,[(1,1),(6,1),(4,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 3 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 6 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 7 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 8 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 9 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 10 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 11 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 12 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 13 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 14 []⟩,
  ⟨9,3,100000000000000,100,.arc [9,11] [1] 15 [⟨14,16,0,[(14,1),(16,1),(0,1)],3,[]⟩]⟩,
  ⟨3,1,100000000000000,100,.arc [1] [] 16 []⟩,
  ⟨4,1,100000000000000,100,.arc [1,3] [1] 17 [⟨16,18,1,[(16,1),(18,1),(1,1)],3,[]⟩]⟩,
  ⟨5,1,78070432101177,100,.arc [1,3,4] [1] 19 [⟨16,20,1,[(16,1),(20,1),(1,1)],3,[]⟩]⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 18 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 20 []⟩,
  ⟨3,0,100000000000000,100,.arc [3,4,5] [] 4 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 21 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5] [] 22 []⟩,
  ⟨4,2,70224207664287,100,.arc [4,5,10] [2] 23 [⟨22,0,8,[(22,1),(0,1),(8,1)],3,[]⟩]⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 24 []⟩,
  ⟨5,2,100000000000000,100,.arc [5,10] [1] 25 [⟨24,0,8,[(24,1),(0,1),(8,1)],3,[]⟩]⟩,
  ⟨6,0,355659694202867,100,.arc [0,2] [1] 26 [⟨0,1,16,[(0,1),(1,1),(16,1)],3,[]⟩]⟩,
  ⟨9,2,100000000000000,100,.cross 9 10 11 14 0⟩,
  ⟨7,3,100000000000000,100,.cross 3 6 7 4 3⟩,
  ⟨7,4,100000000000000,100,.cross 4 6 7 22 3⟩,
  ⟨7,5,100000000000000,100,.cross 5 6 7 24 3⟩,
  ⟨8,3,100000000000000,100,.cross 3 6 8 4 6⟩,
  ⟨8,4,100000000000000,100,.cross 4 6 8 22 6⟩,
  ⟨8,5,100000000000000,100,.cross 5 6 8 24 6⟩,
  ⟨9,4,100000000000000,100,.cross 4 6 9 22 7⟩,
  ⟨9,5,100000000000000,100,.cross 5 6 9 24 7⟩,
  ⟨5,1,21929567898823,100,.cross 5 6 10 24 8⟩,
  ⟨4,2,29775792335713,100,.cross 2 3 4 1 18⟩]

def extras : List (Bonus 40) := [
  ⟨10000000000,.transfer 27 12 5⟩,
  ⟨39205231592800,.transfer 6 9 3⟩,
  ⟨123571862152538,.transfer 7 10 3⟩,
  ⟨25203161313826,.transfer 7 12 6⟩,
  ⟨50569290565023,.transfer 8 11 3⟩,
  ⟨10000000000,.transfer 28 15 10⟩,
  ⟨10000000000,.transfer 29 17 11⟩,
  ⟨10000000000,.transfer 30 19 11⟩,
  ⟨115469001348368,.transfer 13 14 12⟩,
  ⟨10000000000,.transfer 31 15 12⟩,
  ⟨10000000000,.transfer 32 17 13⟩,
  ⟨10000000000,.transfer 33 19 13⟩,
  ⟨10000000000,.transfer 34 17 14⟩,
  ⟨10000000000,.transfer 35 19 14⟩,
  ⟨51186210420054,.transfer 20 21 18⟩,
  ⟨31555446325851,.transfer 4 22 18⟩,
  ⟨42480356573230,.transfer 22 24 21⟩,
  ⟨167342469019568,.transfer 36 13 5⟩,
  ⟨289548100062963,.transfer 37 15 7⟩,
  ⟨10000000000,.transfer 38 24 19⟩,
  ⟨10000000000,.transfer 39 23 18⟩]

def pivots : List (Pivot) := [
  ⟨47505943742143,0,4⟩]

def book : Plan 40 := ⟨[1,1,1,3,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 13149587181
  | 1,0 => 5932940275
  | 1,1 => 23284199850
  | 2,0 => -3420020147
  | 2,1 => -19665992983
  | 2,2 => 12718414312
  | 3,0 => -2855606156
  | 3,1 => 10080427342
  | 3,2 => -12038717427
  | 3,3 => 15447183231
  | 4,1 => -4345763745
  | 4,2 => -1393524927
  | 4,3 => -6671190092
  | 4,4 => 12706183403
  | 5,1 => -4012637605
  | 5,2 => -3673685397
  | 5,3 => -9276746776
  | 5,4 => -14487113455
  | 5,5 => 11710854062
  | 6,0 => 11060566250
  | 6,1 => 4569850612
  | 6,2 => 13989756025
  | 6,3 => 2045333024
  | 6,4 => 1322852779
  | 6,5 => -11590561146
  | 6,6 => 11839868661
  | 7,1 => 269709
  | 7,2 => -5327261586
  | 7,3 => 457574607
  | 7,4 => -239202556
  | 7,5 => -1571150613
  | 7,6 => -11515204526
  | 7,7 => 16098087287
  | 8,1 => 362424
  | 8,2 => -1704467011
  | 8,3 => 1138694232
  | 8,4 => 846174188
  | 8,5 => 1527507274
  | 8,6 => 1326439090
  | 8,7 => -12129382416
  | 8,8 => 16277567962
  | 9,1 => 346623186
  | 9,2 => 185672144
  | 9,3 => -80957821
  | 9,4 => 1284779827
  | 9,5 => 1934435077
  | 9,6 => 1341482983
  | 9,7 => 971731156
  | 9,8 => -3228828451
  | 9,9 => 9365440114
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,1,3,4])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R10
