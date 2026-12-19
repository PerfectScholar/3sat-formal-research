
import ActualRelayForest
import K33RelayHall

namespace CanonicalResidual.Coverage.K33.Relay

open Cslib.Logic.PL Finset
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit
open HallForest HallSplit

private def laneTree (c : Nat) : List (Nat × Nat) :=
  [(port 0 c,gate c 0), (port 1 c,gate c 0), (gate c 0,gate c 1),
   (port 2 c,gate c 1), (gate c 1,gate c 2), (port 3 c,gate c 2),
   (gate c 2,gate c 3), (port 4 c,gate c 3), (port 5 c,gate c 3)]

def trees : List (Color × Color) :=
  ((List.range 3).flatMap laneTree).map fun p => (Sum.inl p.1,Sum.inl p.2)

private theorem arity : trees.length = network.length := by decide +kernel

private def freshTest : List (Color × Color) → Bool
  | [] => true
  | e::rest => (e.1 != e.2) && (rest.all fun f => e.1 != f.1 && e.1 != f.2) && freshTest rest

private theorem fresh_iff (xs : List (Color × Color)) : freshTest xs = true ↔ Fresh xs := by
  induction xs with
  | nil => simp [freshTest,Fresh]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp [freshTest,Fresh,ih,List.all_eq_true, and_assoc]

private theorem fresh : Fresh trees := (fresh_iff trees).mp (by decide +kernel)

set_option maxRecDepth 2200
set_option maxHeartbeats 350000

private theorem tail_matches : ∀ i : Fin trees.length,
    HallProbe.colors (labeled (rows ++ network)) (appendSlots rows network trees arity (Sum.inr i)) =
      {trees[i.val].1,trees[i.val].2} := by decide +native

def extension :
    Extension (contracted (retained rows network trees arity) trees) (HallProbe.colors input) :=
  actualExtension rows network trees arity fresh tail_matches

def roots : Finset Color := {Sum.inl (gate 0 3),Sum.inl (gate 1 3),Sum.inl (gate 2 3)}

private theorem roots_count : roots.card = 3 := by decide +kernel

private theorem old_count : (Finset.univ : Finset (Fin rows.length)).card = 6 := by decide +kernel

theorem contracted_roots (i : Fin rows.length) :
    contracted (retained rows network trees arity) trees i = roots := by
  have check : ∀ i : Fin rows.length, contracted (retained rows network trees arity) trees i = roots := by
    decide +native
  exact check i

private theorem contracted_gap (s : Finset (Fin rows.length)) :
    gap (contracted (retained rows network trees arity) trees) s =
      if s.Nonempty then (s.card : Int) - 3 else 0 := by
  by_cases h : s.Nonempty
  · have eq : neighbors (contracted (retained rows network trees arity) trees) s = roots := by
      ext c
      simp only [neighbors,mem_biUnion,contracted_roots]
      exact ⟨fun ⟨_,_,hit⟩ => hit,fun hit => ⟨h.choose,h.choose_spec,hit⟩⟩
    simp [gap,eq,roots_count,h]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [empty,gap,neighbors]

theorem contracted_max : Maximum (contracted (retained rows network trees arity) trees) 3 := by
  constructor
  · intro s
    rw [contracted_gap s]
    have upper := card_le_card (subset_univ s)
    rw [old_count] at upper
    split <;> omega
  · refine ⟨univ,?_⟩
    rw [contracted_gap,old_count,ite_eq_left]
    · decide
    · exact ⟨⟨0,by decide +kernel⟩,mem_univ _⟩

theorem contracted_least {s : Finset (Fin rows.length)}
    (hit : gap (contracted (retained rows network trees arity) trees) s = 3) :
    s = univ := by
  rw [contracted_gap] at hit
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [old_count]
  split at hit <;> omega

theorem cap_from_original (cap : Nat) : within input cap = true ↔ 3 ≤ cap := by
  rw [HallProbe.within_hall,extension.within_iff]
  obtain ⟨upper,s,hit⟩ := contracted_max
  constructor
  · intro h
    have h := h s
    omega
  · intro h s
    exact (upper s).trans (by exact_mod_cast h)


private theorem relay_lift_full : extension.lift (Finset.univ : Finset (Fin rows.length)) = Finset.univ := by
  decide +native

theorem core_every_row (i : At input) : i.val ∈ HallProbe.core input 3 := by
  obtain ⟨s,hit⟩ := contracted_max.2
  have full := contracted_least hit
  subst s
  have here := actual_core fresh tail_matches contracted_max hit
    (fun s h => (contracted_least h).symm ▸ Finset.Subset.rfl) i
  exact here.mpr (relay_lift_full.symm ▸ Finset.mem_univ _)

end CanonicalResidual.Coverage.K33.Relay

#print axioms CanonicalResidual.Coverage.K33.Relay.cap_from_original

