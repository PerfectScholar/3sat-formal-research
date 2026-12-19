import ResidualPhaseChoiceTernaryDenialDiscover

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Controls

open BinaryAffine (Lit)
open Ternary (Entry)

set_option maxHeartbeats 8500000
set_option maxRecDepth 16000

private def closed : Lit := (0,true)
private def opened : Lit := (1,true)
private def guard (i : Nat) : Domain := ([closed,opened],i)
private def row (i : Nat) : Domain := ([0,1,2,3,4].map (·,true),i)
private def ds : List Domain := [0,1,2].map guard ++ [3,4,5,6,7].map row

private def directed (a b : Choice) : Bool :=
  if 3 ≤ a.1 && 3 ≤ b.1 && a.1 != b.1 then a.2 != b.2
  else if a.1 < 3 && 3 ≤ b.1 && a.1 == (b.1-3)%3 && a.2 == closed then b.2.1 != 4
  else true

def exampleState : State :=
  let pool := options ds
  (ds,pool.flatMap fun a => (pool.filter fun b => directed a b && directed b a).map (a,·))

private def allClosed : Entry := (offer (guard 0) closed,offer (guard 1) closed,offer (guard 2) closed)

theorem three_rows_pass_individual_extension :
    TripleExtension.keeps exampleState true allClosed = true := by decide +kernel

theorem simultaneous_extension_refuted : deny (exampleState,[]) allClosed = true := by decide +kernel

theorem ternary_denial_discovered : allClosed ∈ discover (exampleState,[]) := by
  have p : guard 0 ∈ exampleState.1 := by decide +kernel
  have q : guard 1 ∈ exampleState.1 := by decide +kernel
  have r : guard 2 ∈ exampleState.1 := by decide +kernel
  have scope : (guard 0,guard 1,guard 2) ∈ TripleExtension.scopes exampleState.1 :=
    TripleExtension.scopes_exact.mpr ⟨p,q,r,by decide,by decide⟩
  have found : allClosed ∈ Ternary.entries (guard 0,guard 1,guard 2) :=
    Ternary.entries_iff.mpr ⟨closed,by decide,closed,by decide,closed,by decide,rfl⟩
  have candidate : allClosed ∈ candidates exampleState := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨_,scope,found⟩,by decide +kernel⟩
  exact List.mem_filter.mpr ⟨candidate,simultaneous_extension_refuted⟩

private def assignment (i k : Nat) : Lit :=
  if k < 3 then (if k == i then opened else closed)
  else (let j := k-3; if j == i then 4 else if j == 4 then i else j,true)

private def check (w : Nat → Lit) : Bool :=
  exampleState.1.all fun d => d.1.contains (w d.2) &&
    exampleState.1.all fun e => d.2 == e.2 || allowed exampleState.2 (offer d (w d.2)) (offer e (w e.2))

private theorem check_exact {w : Nat → Lit} (hit : check w = true) : Fits exampleState w := by
  refine ⟨?_,?_⟩
  · intro d hd
    exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp hit _ hd)).1)
  · intro d hd e he apart
    have rest := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hit _ hd)).2
    have good := List.all_eq_true.mp rest _ he
    change (d.2 == e.2 || allowed exampleState.2 (offer d (w d.2)) (offer e (w e.2))) = true at good
    simpa [beq_eq_false_iff_ne.mpr apart] using good

private theorem world0 : Fits exampleState (assignment 0) := check_exact (by decide +kernel)
private theorem world1 : Fits exampleState (assignment 1) := check_exact (by decide +kernel)
private theorem world2 : Fits exampleState (assignment 2) := check_exact (by decide +kernel)

theorem all_three_zero_pairs_extend :
    (∃ w, Fits exampleState w ∧ w 0 = closed ∧ w 1 = closed) ∧
    (∃ w, Fits exampleState w ∧ w 0 = closed ∧ w 2 = closed) ∧
    (∃ w, Fits exampleState w ∧ w 1 = closed ∧ w 2 = closed) :=
  ⟨⟨assignment 2,world2,rfl,rfl⟩,⟨assignment 1,world1,rfl,rfl⟩,⟨assignment 0,world0,rfl,rfl⟩⟩

private theorem offered_allClosed : ∀ t ∈ [allClosed], Offered exampleState t := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact candidates_offered (List.mem_filter.mp ternary_denial_discovered).1

theorem one_three_choice_row :
    (compile exampleState [allClosed]).1.drop exampleState.1.length = [(selector,8)] := by
  decide +kernel

theorem compiled_projection_excludes_only_zero_triple :
    Model (compile exampleState [allClosed]) ↔
      ∃ w, Fits exampleState w ∧ (w 0 ≠ closed ∨ w 1 ≠ closed ∨ w 2 ≠ closed) := by
  simpa only [List.mem_singleton,forall_eq,Avoids,allClosed,offer,guard] using
    (compile_exact offered_allClosed)

theorem compiled_fixture_satisfiable : Model (compile exampleState [allClosed]) := by
  apply compiled_projection_excludes_only_zero_triple.mpr
  refine ⟨assignment 0,world0,Or.inl ?_⟩
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Controls
