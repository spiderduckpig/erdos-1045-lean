module

public import Diameter.SmallRow
import Diameter.BuildGroup0402

@[expose] public section

noncomputable section

namespace Erdos1045.Small.EightFirst

open Sine Box

def t : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / exactRat 3
  | 2 => exactRat 2 * Box.pi / exactRat 3
  | 3 => exactRat (218529562539291 / 100000000000000)
  | 4 => exactRat (237529297663001 / 100000000000000)
  | 5 => exactRat (261799387799144 / 100000000000000)
  | 6 => exactRat (286069477935287 / 100000000000000)
  | 7 => exactRat (305069213058994 / 100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 5)
  | 3 => some 0
  | 4 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | _ => none

def keys (i : Fin 20) : Key :=
  match i.val with
  | 0 => ⟨[2],true,false⟩
  | 1 => ⟨[2,3],true,false⟩
  | 2 => ⟨[2,3,4],true,false⟩
  | 3 => ⟨[2,3,4,5],true,false⟩
  | 4 => ⟨[2,3,4,5,6],true,false⟩
  | 5 => ⟨[3],true,false⟩
  | 6 => ⟨[3,4],true,false⟩
  | 7 => ⟨[3,4,5],true,false⟩
  | 8 => ⟨[3,4,5,6],true,false⟩
  | 9 => ⟨[3,4,5,6,7],true,false⟩
  | 10 => ⟨[4],true,false⟩
  | 11 => ⟨[4,5],true,false⟩
  | 12 => ⟨[4,5,6],true,false⟩
  | 13 => ⟨[4,5,6,7],true,false⟩
  | 14 => ⟨[5],true,false⟩
  | 15 => ⟨[5,6],true,false⟩
  | 16 => ⟨[5,6,7],true,false⟩
  | 17 => ⟨[6],true,false⟩
  | 18 => ⟨[6,7],true,false⟩
  | 19 => ⟨[7],true,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 5 20 := ⟨t,fun i => i.val+3,coord,keys⟩
def R : List (Row 20) := [
  ⟨3,2,1,100,.arc [2] [] 0 []⟩,
  ⟨4,2,1,100,.arc [2,3] [] 1 []⟩,
  ⟨5,2,1,100,.arc [2,3,4] [] 2 []⟩,
  ⟨6,2,1,100,.arc [2,3,4,5] [] 3 []⟩,
  ⟨7,2,1,100,.arc [2,3,4,5,6] [] 4 []⟩,
  ⟨4,3,1,100,.arc [3] [] 5 []⟩,
  ⟨5,3,1,100,.arc [3,4] [] 6 []⟩,
  ⟨6,3,1,100,.arc [3,4,5] [] 7 []⟩,
  ⟨7,3,1,100,.arc [3,4,5,6] [] 8 []⟩,
  ⟨3,1,1,100,.arc [3,4,5,6,7] [] 9 []⟩,
  ⟨5,4,1,100,.arc [4] [] 10 []⟩,
  ⟨6,4,1,100,.arc [4,5] [] 11 []⟩,
  ⟨7,4,1,100,.arc [4,5,6] [] 12 []⟩,
  ⟨4,1,1,100,.arc [4,5,6,7] [] 13 []⟩,
  ⟨6,5,1,100,.arc [5] [] 14 []⟩,
  ⟨7,5,1,100,.arc [5,6] [] 15 []⟩,
  ⟨5,1,1,100,.arc [5,6,7] [] 16 []⟩,
  ⟨7,6,1,100,.arc [6] [] 17 []⟩,
  ⟨6,1,1,100,.arc [6,7] [] 18 []⟩,
  ⟨7,1,1,100,.arc [7] [] 19 []⟩]

def Z (_i : Option (Fin 5)) (_j : Fin 1) : ℤ := 0

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem test_key : f.frameOK [1,1,6] = true := by decide +kernel
theorem test_rows : f.rowsOK [1,1,6] R 1 = true := by decide +kernel
theorem test_ok : (f.bound R 1).losing (exactRat (-11)) Z 1000000 = true := by decide +kernel

end Erdos1045.Small.EightFirst
