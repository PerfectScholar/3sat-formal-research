import ResidualPhaseRelayUnion
import ResidualPhaseSharedRelayNative
import Mathlib.Data.List.Perm.Subperm

namespace CanonicalResidual.ProjectionWidth.RelayUnion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open SharedRelay (Branch edge relay mate firstRelay touches touches_iff)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev B := encPair L L
private abbrev A := encPair B R
private abbrev Q := encList A
private abbrev Ns := encList encNat
private abbrev Query := CNF Nat × Plan
private abbrev Enc := encPair C Q

set_option maxHeartbeats 1500000

theorem names_poly : ComputableInPolyTime names Q Ns := by
  have row : ComputableInPolyTime (fun e : Arm => [e.1.1,e.1.2]) A R := by
    let b := fst B R
    exact cons' b.fst' (cons' b.snd' (const []))
  have ls := flatMapWithInput (f := fun (_ : Plan) (e : Arm) => [e.1.1,e.1.2])
    (id' (encIn := Q)) (row.comp (snd Q A))
  exact (map (fst encNat encBool)).comp ls

theorem boundary_poly : ComputableInPolyTime boundary Q R := by
  have all := flatMapWithInput (f := fun (_ : Plan) (e : Arm) => e.2)
    (id' (encIn := Q)) (snd Q A).snd'
  exact (AutarkyProfile.dedup_poly L).comp all

theorem block_poly : ComputableInPolyTime block Q C := by
  let branch := fst B R
  have root := map branch.fst'
  have edges := map (SharedRelay.edge_poly.comp branch)
  have relays := map (SharedRelay.relay_poly.comp ((snd B R).prod branch))
  exact cons' root (listAppend' edges relays)

theorem taut_poly : ComputableInPolyTime taut R encBool := by
  let lit := snd R L
  have flip : ComputableInPolyTime Unate.flip L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  exact anyWithInput id' (contains (fst R L) (flip.comp lit))

theorem queryTouches_poly :
    ComputableInPolyTime (fun p : Query × Clause Nat => touches (names p.1.2) p.2)
      (encPair Enc R) encBool :=
  SharedRelay.touches_poly.comp ((names_poly.comp (fst Enc R).snd').prod (snd Enc R))

theorem frame_poly : ComputableInPolyTime (fun p : Query => frame p.1 p.2) Enc C :=
  filterWithInput (fst C Q) (bool_not.comp queryTouches_poly)

theorem output_poly : ComputableInPolyTime (fun p : Query => output p.1 p.2) Enc C := by
  have row := boundary_poly.comp (snd C Q)
  exact (taut_poly.comp row).ite frame_poly (cons' row frame_poly)

theorem admissible_poly :
    ComputableInPolyTime (fun p : Query => admissible p.1 p.2) Enc encBool := by
  let plan := snd C Q
  let original := fst C Q
  let ns := names_poly.comp plan
  let row := boundary_poly.comp plan
  have nonempty := bool_not.comp ((listIsEmpty' A).comp plan)
  let nameCount := length_list encNat
  have distinct := beq (nameCount.comp ((AutarkyProfile.dedup_poly encNat).comp ns)) (nameCount.comp ns)
  have separated := bool_not.comp (SharedRelay.touches_poly.comp (ns.prod row))
  have shape := bool_or' (taut_poly.comp row) (unary_le' ((length_list L).comp row) (const 3))
  let originalAt := (fst Enc R).fst'
  let planAt := (fst Enc R).snd'
  let entry := snd Enc R
  have listed := allWithInput (test := fun (q : Query) r => q.1.contains r)
    (block_poly.comp plan) (contains originalAt entry)
  have covered := allWithInput (test := fun (q : Query) r => !touches (names q.2) r || (block q.2).contains r)
    original (bool_or' (bool_not.comp queryTouches_poly) (contains (block_poly.comp planAt) entry))
  let size := length_list R
  have smaller := unary_lt' (size.comp output_poly) (size.comp original)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' nonempty distinct)
    separated) shape) listed) covered) smaller

private theorem branchAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × Lit => branchAt p.1 p.2) (encPair C L) A := by
  let formula := fst C L
  let source := snd C L
  let target := SharedRelay.mate_poly
  have endRow := (listTail L).comp (SharedRelay.firstRelay_poly.comp (formula.prod target))
  exact (source.prod target).prod endRow

section
attribute [local irreducible] branchAt ComputableInPolyTime encList encPair

private theorem branch_input_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Lit => (p.1.1,p.2))
      (encPair (encPair C R) L) (encPair C L) := by
  let q := encPair C R
  exact (fst q L).fst'.prod (snd q L)

set_option maxHeartbeats 900000 in
private theorem branchAt_row_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Lit => branchAt p.1.1 p.2)
      (encPair (encPair C R) L) A :=
  branchAt_poly.comp branch_input_poly

theorem candidate_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => candidate p.1 p.2) (encPair C R) Q :=
  mapWithInput (f := fun (p : CNF Nat × Clause Nat) x => branchAt p.1 x) (snd C R) branchAt_row_poly

end

theorem pick_poly : ComputableInPolyTime pick C (encOption R) :=
  findWithInput id' (admissible_poly.comp ((fst C R).prod candidate_poly))

theorem advance_poly : ComputableInPolyTime advance C C :=
  (optionElimWithInput (body := fun f r => output f (candidate f r)) pick_poly id'
    (output_poly.comp ((fst C R).prod candidate_poly))).of_enc_eq (fun f => by
      cases h : pick f <;> simp [advance,h])

theorem perm_bits {α : Type} (enc : α ↪ List Bool) {a b : List α} (perm : a.Perm b) :
    (encList enc a).length = (encList enc b).length :=
  (perm.flatMap_right (Turing.MultiTapeTM.frame ∘ enc)).length_eq

theorem flatten_budget (f : CNF Nat) : (C f).length = 2*(R f.flatten).length+f.length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have rowAppend : (R (r ++ rs.flatten)).length = (R r).length + (R rs.flatten).length := by
      change (encList L (r ++ rs.flatten)).length = _
      rw [encList_append,List.length_append]
    have formulaCons : (C (r :: rs)).length = (2*(R r).length+1) + (C rs).length := by
      change (encList R (r :: rs)).length = _
      rw [encList_cons,List.length_append,length_frame]
    rw [formulaCons,ih,List.flatten_cons,rowAppend,List.length_cons]
    omega

theorem output_bits {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    (C (output f p)).length ≤ (C f).length := by
  by_cases hit : taut (boundary p) = true
  · rw [output,ite_eq_left hit]
    exact length_encList_sublist R List.filter_sublist
  obtain ⟨live,_,_,_,old,_,_⟩ := admissible_spec pass
  let removed := f.filter (touches (names p))
  have relayRemoved {e : Arm} (he : e ∈ p) : relay e.2 e.1 ∈ removed := by
    have found := old (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Arm => relay t.2 t.1) he)))
    have nm : e.1.2.1 ∈ names p := List.mem_map_of_mem (f := Prod.fst)
      (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    exact List.mem_filter.mpr ⟨found,touches_iff.mpr ⟨Unate.flip e.1.2,List.mem_cons_self,nm⟩⟩
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil p live
  have nonempty : 1 ≤ removed.length := List.length_pos_of_mem (relayRemoved he)
  have subset : boundary p ⊆ removed.flatten := by
    intro l hl
    obtain ⟨arm,ha,inRow⟩ := boundary_mem.mp hl
    exact List.mem_flatten.mpr ⟨relay arm.2 arm.1,relayRemoved ha,List.mem_cons_of_mem _ inRow⟩
  have subperm : (boundary p).Subperm removed.flatten :=
    (List.nodup_dedup _).subperm subset
  obtain ⟨ordered,perm,sub⟩ := List.subperm_iff.mp subperm
  have small : (R (boundary p)).length ≤ (R removed.flatten).length :=
    (length_encList_sublist L sub).trans_eq (perm_bits L perm)
  have pay : 2*(R (boundary p)).length+1 ≤ (C removed).length := by
    rw [flatten_budget]
    omega
  have parts : (C f).length = (C removed).length+(C (frame f p)).length := by
    have eq : (C (removed ++ frame f p)).length = (C f).length :=
      perm_bits R (List.filter_append_perm (touches (names p)) f)
    change (encList R (removed ++ frame f p)).length = _ at eq
    rw [encList_append,List.length_append] at eq
    exact eq.symm
  rw [output,ite_eq_right hit]
  change (encList R (boundary p :: frame f p)).length ≤ _
  rw [encList_cons,List.length_append,length_frame,parts]
  exact Nat.add_le_add_right pay (C (frame f p)).length

theorem advance_bits (f : CNF Nat) : (C (advance f)).length ≤ (C f).length := by
  cases hit : pick f with
  | none => simp [advance,hit]
  | some r => simpa only [advance,hit,Option.elim_some] using output_bits (picked_admissible hit)

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  (iterate_spec (length_list R) id' advance_poly (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (advance_bits g).trans bound)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  SharedRelay.refute_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.RelayUnion

#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.admissible_poly
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.output_bits
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.refute_poly
