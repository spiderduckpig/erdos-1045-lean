module

public import Diameter.SmallBound
import Diameter.SmallCert8R3

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert8R4

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (52359877559830/100000000000000)
  | 2 => Box.pi / Box.exactRat 3
  | 3 => Box.exactRat (139908269771433/100000000000000)
  | 4 => Box.exactRat (183585935855143/100000000000000)
  | 5 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 6 => Box.exactRat (235293084623496/100000000000000)
  | 7 => Box.exactRat (278970750707206/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 5)
  | 1 => some 0
  | 3 => some 1
  | 4 => some 2
  | 6 => some 3
  | 7 => some 4
  | _ => none

def keys (i : Fin 23) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[1],true,false⟩
  | 2 => ⟨[1,5],false,false⟩
  | 3 => ⟨[5],true,false⟩
  | 4 => ⟨[2,3,4],true,true⟩
  | 5 => ⟨[5,6],true,false⟩
  | 6 => ⟨[6],true,false⟩
  | 7 => ⟨[6,7],true,false⟩
  | 8 => ⟨[2,3,6,7],false,false⟩
  | 9 => ⟨[2,3],true,false⟩
  | 10 => ⟨[0,1],true,true⟩
  | 11 => ⟨[7],true,false⟩
  | 12 => ⟨[2,7],false,false⟩
  | 13 => ⟨[2],true,false⟩
  | 14 => ⟨[2,3,7],false,false⟩
  | 15 => ⟨[3],true,false⟩
  | 16 => ⟨[3,4],true,false⟩
  | 17 => ⟨[0,3,4],false,false⟩
  | 18 => ⟨[5,6,7],true,true⟩
  | 19 => ⟨[4],true,false⟩
  | 20 => ⟨[0,4],false,false⟩
  | 21 => ⟨[1,5,6],false,false⟩
  | 22 => ⟨[2,6,7],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 7
  | _ => 0

def f : Frame 5 23 := ⟨ref,free,coord,keys⟩

def rows : List (Row 23) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨5,1,100000000000000,100,.arc [1] [] 1 []⟩,
  ⟨6,1,79239834417931,100,.arc [1,5] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 3 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 5 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 6 []⟩,
  ⟨6,2,100000000000000,100,.arc [6,7] [] 7 []⟩,
  ⟨6,4,432914093,100,.arc [6,7,10,11] [2] 8 [⟨7,9,10,[(7,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨7,2,100000000000000,100,.arc [7] [] 11 []⟩,
  ⟨7,3,37767546192363,100,.arc [7,10] [1] 12 [⟨11,13,10,[(11,1),(13,1),(10,1)],3,[]⟩]⟩,
  ⟨7,4,590029456,100,.arc [7,10,11] [1] 14 [⟨11,9,10,[(11,1),(9,1),(10,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 13 []⟩,
  ⟨4,2,100000000000000,100,.arc [2,3] [] 9 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 15 []⟩,
  ⟨3,0,100000000000000,100,.arc [3,4] [] 16 []⟩,
  ⟨3,1,512526999,100,.arc [3,4,8] [2] 17 [⟨16,0,18,[(16,1),(0,1),(18,1)],3,[]⟩]⟩,
  ⟨4,0,100000000000000,100,.arc [4] [] 19 []⟩,
  ⟨4,1,45554852707587,100,.arc [4,8] [1] 20 [⟨19,0,18,[(19,1),(0,1),(18,1)],3,[]⟩]⟩,
  ⟨6,1,20760165582069,100,.cross 6 8 9 7 0⟩,
  ⟨7,1,100000000000000,100,.cross 7 8 9 11 0⟩,
  ⟨6,3,100000000000000,100,.cross 3 5 6 16 3⟩,
  ⟨6,4,99999567085907,100,.cross 4 5 6 19 3⟩,
  ⟨7,3,62232453807637,100,.cross 3 5 7 16 5⟩,
  ⟨7,4,99999409970544,100,.cross 4 5 7 19 5⟩,
  ⟨3,1,99999487473001,100,.cross 1 2 3 1 13⟩,
  ⟨4,1,54445147292413,100,.cross 1 2 4 1 9⟩]

def extras : List (Bonus 23) := [
  ⟨1000000000,.transfer 21 6 2⟩,
  ⟨1000000000,.transfer 22 13 7⟩]

def pivots : List (Pivot) := []

def book : Plan 23 := ⟨[2,3,3],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 4797701096
  | 1,1 => 8522559221
  | 2,1 => 595943852
  | 2,2 => 14942001412
  | 3,1 => -2257516511
  | 3,2 => -9590524488
  | 3,3 => 14577851064
  | 4,1 => -5853029640
  | 4,2 => 560459666
  | 4,3 => -446046470
  | 4,4 => 17208036661
  | 5,1 => 595950704
  | 5,2 => -668121603
  | 5,3 => -12074434
  | 5,4 => -8181601208
  | 5,5 => 12485112106
  | _,_ => 0

def Z (i : Option (Fin 5)) (j : Fin 6) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

theorem passed : f.verified book = true := by decide +kernel

theorem negative : (f.budget book).losing (boxLevel 8 (22350/100000)) Z 10000000000 = true := by
  decide +kernel

theorem exclude {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [2,3,3])
    (hi : Function.Injective z) : F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ) := by
  refine f.exclude book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 2 = Real.pi/3 at ha
  change p.t 5 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert8R4
