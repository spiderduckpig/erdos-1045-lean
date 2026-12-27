module

public import Diameter.WordFiltered
public import Diameter.FiltersCanonical
import Diameter.BuildGroup0408

/-!
# Balanced words after the finite spectral comparisons

The first comparison restricts an arbitrary optimum to an orbit of
a retained representative. The second comparison removes every
representative but the first.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m]

theorem selects_of_gridRegion (hl : 17 ≤ m) (hu : m ≤ 63)
    (hr : GridRegion m) : Selects m :=
  selects_of_retained hl hu hr (fun _ hx _ h => h.canonical hl hu hx)

end Erdos1045.Word
