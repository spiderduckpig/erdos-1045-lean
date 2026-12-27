module

public import Diameter.DecodeShort
public import Diameter.AlgebraBarrier

/-!
# Finite exact recovery of the value and a maximizing configuration

Each additional coordinate needs a univariate root list, one extra
univariate polynomial on the new tuple and finitely many root tests.
At most d² extensions are tested at any step, where d is the common
degree bound. The last check is just feasibility and comparison.
-/

@[expose] public section
noncomputable section
namespace Erdos1045.Decode
open Finset
section
variable {ι : Type} [DecidableEq ι]

def unpack : List ι → List ℝ → ι → ℝ
  | i::is, x::xs => fun j => if j = i then x else unpack is xs j
  | _, _ => fun _ => 0

theorem unpack_map (x : ι → ℝ) {is : List ι} {i : ι} (hi : i ∈ is) :
    unpack is (is.map x) i = x i := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    simp only [List.map_cons, unpack]
    split
    · subst i
      rfl
    next h => exact ih ((List.mem_cons.mp hi).resolve_left h)
end

open Penalty

def positions (n : ℕ) : List (Index n) :=
  none :: ((List.finRange n).flatMap fun i => [some (i,false), some (i,true)])

theorem all_positions (n : ℕ) (i : Index n) : i ∈ positions n := by
  rcases i with _ | ⟨j,b⟩
  · simp [positions]
  cases b <;> simp [positions]

theorem positions_length (n : ℕ) : (positions n).length = 2*n+1 := by
  have h (l : List (Fin n)) :
      (l.flatMap fun i => [some (i,false), some (i,true)]).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]; omega
  simp [positions,h]

def reader (n : ℕ) : Reader (Index n) := ⟨Barrier.readout, Barrier.readout_ne_zero⟩

def degreeBound (n : ℕ) := (2 * (n * (n - 1)) + 1) ^ (2*n+2)

theorem reader_bound (n : ℕ) : (reader n).Bounded (degreeBound n) :=
  ⟨by unfold degreeBound; positivity, Barrier.readout_degree⟩

def proposals (n : ℕ) : Finset (Index n → ℝ) := by
  classical
  exact ((reader n).partials (positions n)).image (unpack (positions n))

def accepted (n : ℕ) : Finset (Index n → ℝ) :=
  (proposals n).filter fun x => loss x = 0

theorem accepted_card (n : ℕ) : (accepted n).card ≤ degreeBound n := by
  classical
  exact (card_filter_le _ _).trans
    (card_image_le.trans ((reader n).card_partials (reader_bound n) _))

theorem mem_accepted {n : ℕ} {x : Index n → ℝ} (h : (reader n).Readable x)
    (hx : loss x = 0) : x ∈ accepted n := by
  classical
  refine mem_filter.mpr ⟨?_,hx⟩
  refine mem_image.mpr ⟨_,(reader n).mem_partials h (positions n),?_⟩
  funext i
  exact unpack_map x (all_positions n i)

theorem accepted_max (n : ℕ) : ∃ x ∈ accepted n, x none = M n := by
  obtain ⟨x,hx,hm,hr⟩ := Barrier.exists_recovery n
  exact ⟨x,mem_accepted hr hx,hm⟩

theorem accepted_nonempty (n : ℕ) : (accepted n).Nonempty := by
  obtain ⟨x,hx,_⟩ := accepted_max n
  exact ⟨x,hx⟩

def answer (n : ℕ) : ℝ :=
  if h : (accepted n).Nonempty then (accepted n).sup' h (fun x => x none) else 0

theorem value (n : ℕ) : M n = answer n := by
  obtain ⟨x,hx,he⟩ := accepted_max n
  rw [answer, dite_eq_left (accepted_nonempty n)]
  apply le_antisymm
  · exact he.ge.trans (le_sup' (fun y => y none) hx)
  · exact sup'_le _ _ fun y hy => value_le_M (mem_filter.mp hy).2

def winners (n : ℕ) : Finset (Index n → ℝ) :=
  (accepted n).filter fun x => x none = answer n

theorem winners_nonempty (n : ℕ) : (winners n).Nonempty := by
  obtain ⟨x,hx,he⟩ := accepted_max n
  exact ⟨x,mem_filter.mpr ⟨hx,he.trans (value n)⟩⟩

theorem winner_optimal {n : ℕ} {x : Index n → ℝ} (h : x ∈ winners n) :
    Optimal (points x) := by
  obtain ⟨ha,hm⟩ := mem_filter.mp h
  exact optimal_of_recovery (mem_filter.mp ha).2 (hm.trans (value n).symm)

end Erdos1045.Decode
