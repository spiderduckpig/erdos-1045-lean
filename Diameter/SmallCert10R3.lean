module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R29
import Diameter.BuildAfterMatrixRoot70Part0

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R3

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / Box.exactRat 3
  | 2 => Box.exactRat (139871526378290/100000000000000)
  | 3 => Box.exactRat (173045896578333/100000000000000)
  | 4 => Box.exactRat (197808340716312/100000000000000)
  | 5 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 6 => Box.exactRat (219298155557719/100000000000000)
  | 7 => Box.exactRat (240318356700698/100000000000000)
  | 8 => Box.exactRat (268189533503625/100000000000000)
  | 9 => Box.exactRat (296866349697452/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 2 => some 0
  | 3 => some 1
  | 4 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 36) : Key :=
  match i.val with
  | 0 => ⟨[5],true,false⟩
  | 1 => ⟨[5,6],true,false⟩
  | 2 => ⟨[5,6,7],true,false⟩
  | 3 => ⟨[5,6,7,8],true,false⟩
  | 4 => ⟨[6],true,false⟩
  | 5 => ⟨[6,7],true,false⟩
  | 6 => ⟨[6,7,8],true,false⟩
  | 7 => ⟨[6,7,8,9],true,false⟩
  | 8 => ⟨[1,2,6,7,8,9],false,false⟩
  | 9 => ⟨[1,2],true,false⟩
  | 10 => ⟨[0],true,true⟩
  | 11 => ⟨[1,2,3,6,7,8,9],false,false⟩
  | 12 => ⟨[1,2,3],true,false⟩
  | 13 => ⟨[7],true,false⟩
  | 14 => ⟨[7,8],true,false⟩
  | 15 => ⟨[7,8,9],true,false⟩
  | 16 => ⟨[1,7,8,9],false,false⟩
  | 17 => ⟨[1],true,false⟩
  | 18 => ⟨[1,2,7,8,9],false,false⟩
  | 19 => ⟨[1,2,3,7,8,9],false,false⟩
  | 20 => ⟨[8],true,false⟩
  | 21 => ⟨[8,9],true,false⟩
  | 22 => ⟨[1,2,8,9],false,false⟩
  | 23 => ⟨[1,2,3,8,9],false,false⟩
  | 24 => ⟨[9],true,false⟩
  | 25 => ⟨[1,9],false,false⟩
  | 26 => ⟨[1,2,9],false,false⟩
  | 27 => ⟨[1,2,3,9],false,false⟩
  | 28 => ⟨[2],true,false⟩
  | 29 => ⟨[2,3],true,false⟩
  | 30 => ⟨[2,3,4],true,false⟩
  | 31 => ⟨[3],true,false⟩
  | 32 => ⟨[3,4],true,false⟩
  | 33 => ⟨[4],true,false⟩
  | 34 => ⟨[1,6,7,8,9],false,false⟩
  | 35 => ⟨[1,8,9],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 36 := ⟨ref,free,coord,keys⟩

def rows : List (Row 36) := [
  ⟨6,5,100000000000000,100,.arc [5] [] 0 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 1 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 2 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 3 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 4 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 5 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 6 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 7 []⟩,
  ⟨6,3,4385162301,100,.arc [6,7,8,9,11,12] [4] 8 [⟨7,9,10,[(7,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨6,4,3747526945,100,.arc [6,7,8,9,11,12,13] [4] 11 [⟨7,12,10,[(7,1),(12,1),(10,1)],3,[]⟩]⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 13 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 14 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 15 []⟩,
  ⟨7,2,100000000000000,100,.arc [7,8,9,11] [3] 16 [⟨15,17,10,[(15,1),(17,1),(10,1)],3,[]⟩]⟩,
  ⟨7,3,4638350841,100,.arc [7,8,9,11,12] [3] 18 [⟨15,9,10,[(15,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨7,4,4234133312,100,.arc [7,8,9,11,12,13] [3] 19 [⟨15,12,10,[(15,1),(12,1),(10,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 20 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 21 []⟩,
  ⟨8,3,100000000000000,100,.arc [8,9,11,12] [2] 22 [⟨21,9,10,[(21,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨8,4,5321997527,100,.arc [8,9,11,12,13] [2] 23 [⟨21,12,10,[(21,1),(12,1),(10,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 24 []⟩,
  ⟨9,2,96927940848576,100,.arc [9,11] [1] 25 [⟨24,17,10,[(24,1),(17,1),(10,1)],3,[]⟩]⟩,
  ⟨9,3,58580197595355,100,.arc [9,11,12] [1] 26 [⟨24,9,10,[(24,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨9,4,7519057621,100,.arc [9,11,12,13] [1] 27 [⟨24,12,10,[(24,1),(12,1),(10,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 17 []⟩,
  ⟨3,1,100000000000000,100,.arc [1,2] [] 9 []⟩,
  ⟨4,1,100000000000000,100,.arc [1,2,3] [] 12 []⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 28 []⟩,
  ⟨4,2,100000000000000,100,.arc [2,3] [] 29 []⟩,
  ⟨2,0,100000000000000,100,.arc [2,3,4] [] 30 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 31 []⟩,
  ⟨3,0,100000000000000,100,.arc [3,4] [] 32 []⟩,
  ⟨4,0,100000000000000,100,.arc [4] [] 33 []⟩,
  ⟨6,2,100000000000000,100,.cross 2 5 6 30 0⟩,
  ⟨6,3,99995614837699,100,.cross 3 5 6 32 0⟩,
  ⟨6,4,99996252473055,100,.cross 4 5 6 33 0⟩,
  ⟨7,3,99995361649159,100,.cross 3 5 7 32 1⟩,
  ⟨7,4,99995765866688,100,.cross 4 5 7 33 1⟩,
  ⟨8,2,100000000000000,100,.cross 2 5 8 30 2⟩,
  ⟨8,4,99994678002473,100,.cross 4 5 8 33 2⟩,
  ⟨9,2,3072059151424,100,.cross 2 5 9 30 3⟩,
  ⟨9,3,41419802404645,100,.cross 3 5 9 32 3⟩,
  ⟨9,4,99992480942379,100,.cross 4 5 9 33 3⟩]

def extras : List (Bonus 36) := [
  ⟨10000000000,.transfer 34 16 4⟩,
  ⟨10000000000,.transfer 35 25 20⟩]

def pivots : List (Pivot) := []

def book : Plan 36 := ⟨[1,4,5],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 16401421863
  | 1,1 => 18737197431
  | 2,1 => -10727131815
  | 2,2 => 21144626144
  | 3,1 => -5484764210
  | 3,2 => -16202010452
  | 3,3 => 23083864992
  | 4,1 => 75683733
  | 4,2 => 69712944
  | 4,3 => 75218166
  | 4,4 => 34260260612
  | 5,1 => -2724911603
  | 5,2 => -1262065566
  | 5,3 => -1504699535
  | 5,4 => -10010948630
  | 5,5 => 26818133821
  | 6,1 => 1175633444
  | 6,2 => -1904039141
  | 6,3 => -996466840
  | 6,4 => -3681589363
  | 6,5 => -10609797652
  | 6,6 => 21106579377
  | 7,1 => -5110038807
  | 7,2 => -3865218253
  | 7,3 => -3827774945
  | 7,4 => -2074663718
  | 7,5 => -5637050927
  | 7,6 => -14755084284
  | 7,7 => 20024530192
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,4,5])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at ha
  change p.t 5 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R3
