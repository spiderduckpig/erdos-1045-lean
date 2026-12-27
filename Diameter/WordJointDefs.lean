module

public import Diameter.Defs
import Diameter.BuildAfterWordFilter

/-!
# Integer evaluation of a negacyclic quadratic form
-/

@[expose] public section

namespace Erdos1045.Word.Joint

/-- The first row is U. A wrap past the last independent sign negates it. -/
def entry {m : ℕ} (U : ℕ → ℤ) (i j : Fin m) : ℤ :=
  if i.val ≤ j.val then U (j.val - i.val) else -U (m + j.val - i.val)

/-- A four-bit digit per byte, giving its number of set bits. -/
def byteCounts : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byteCount (x : ℕ) : ℕ := (byteCounts >>> (4 * (x % 256))) % 16

def bytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, x => byteCount x + bytes b (x >>> 8)

def count (m x : ℕ) : ℕ := bytes ((m+7)/8) (x % 2^m)

def correlate (m x y : ℕ) : ℤ := (m : ℤ) - 2 * (count m (x ^^^ y) : ℤ)

end Erdos1045.Word.Joint
