import ResidualColourNeighbourhoodBoundaryNAEPrefixPairChoicesPadding

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices

open Cslib.Logic.PL
open JointFixed (atSite)

set_option maxRecDepth 21000
set_option maxHeartbeats 4500000

theorem template_slots (choice : Choice) : ∀ k : Fin 9, k.val ∈ (orient choice template).distinctVars := by
  cases choice <;> decide +kernel

theorem template_pairs_connected (choice : Choice) :
    ((List.range 9).all (seedScope (pairRows (orient choice template)) 0).contains) = true := by
  cases choice <;> decide +kernel

theorem template_pairs_inconsistent (choice : Choice) :
    accepts (pairRows (orient choice template)) (List.range 9) = false := by
  cases choice <;> decide +kernel

theorem template_mask_empty (choice : Choice) : mask (orient choice template) = [] := by
  cases choice <;> decide +kernel

private def preimage (f : Formula) (name : Nat → Nat) (h : List Nat) : List Nat :=
  f.distinctVars.filter (fun x => h.contains (name x))

private theorem mem_preimage {f : Formula} {name : Nat → Nat} {h : List Nat} {x : Nat} :
    x ∈ preimage f name h ↔ x ∈ f.distinctVars ∧ name x ∈ h := by
  simp [preimage]

theorem pull_witness {f g : Formula} {h : List Nat} {b : Nat → Bool} {name : Nat → Nat}
    (included : f.relabel name ⊆ g) (witness : PrefixWitness g h b) :
    PrefixWitness f (preimage f name h) (b ∘ name) := by
  intro r used
  obtain ⟨listed,hit,inRow,inScope⟩ := TwoTerminal.mem_local.mp used
  have renamed : r.relabel name ∈ g := included (List.mem_map_of_mem listed)
  have imageHit : Prod.map name id hit ∈ r.relabel name := List.mem_map_of_mem inRow
  have present := (mem_preimage.mp inScope).2
  obtain ⟨u,v,t,form,first,second,mix⟩ := witness _
    (TwoTerminal.mem_local.mpr ⟨renamed,Prod.map name id hit,imageHit,present⟩)
  rcases r with _ | ⟨l,_ | ⟨k,tail⟩⟩
  · contradiction
  · change [Prod.map name id l] = u :: v :: t at form
    have impossible : ([] : Row) = v :: t := (List.cons.inj form).2
    cases impossible
  · change Prod.map name id l :: Prod.map name id k :: List.map (Prod.map name id) tail = u :: v :: t at form
    have left := (List.cons.inj form).1
    have right := (List.cons.inj (List.cons.inj form).2).1
    subst u
    subst v
    have firstLive : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨l :: k :: tail,listed,l.2,by simp⟩)
    have secondLive : k.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨l :: k :: tail,listed,k.2,by simp⟩)
    refine ⟨l,k,tail,rfl,mem_preimage.mpr ⟨firstLive,first⟩,mem_preimage.mpr ⟨secondLive,second⟩,?_⟩
    change Mix b (Clause.relabel name [l,k]) at mix
    simpa only [Mix,Clause.eval_relabel,Function.comp_def] using mix

private theorem oriented_patch_inside {f : Formula} {x : Nat} (live : x ∈ f.distinctVars) (choice : Choice) :
    (orient choice template).relabel (atSite x) ⊆ orient choice (padded f) := by
  intro r source
  rw [← orient_relabel] at source
  obtain ⟨raw,used,rfl⟩ := List.mem_map.mp source
  apply List.mem_map_of_mem
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,live,used⟩)

theorem padded_no_live_witness {f : Formula} {choice : Choice} {h : List Nat} {b : Nat → Bool}
    (witness : PrefixWitness (orient choice (padded f)) h b) {v : Nat}
    (used : v ∈ (orient choice (padded f)).vars) : v ∉ h := by
  intro inside
  obtain ⟨x,live,k,rfl⟩ := of_padded_var (vars_orient.mp used)
  have localWitness := pull_witness (oriented_patch_inside live choice) witness
  have slot := template_slots choice k
  have localHit := mem_preimage.mpr ⟨slot,inside⟩
  have inMask := mask_covers_witness localWitness slot localHit
  rw [template_mask_empty] at inMask
  exact List.not_mem_nil inMask

theorem padded_view_fixed (f : Formula) (choice : Choice) :
    reduce (orient choice (padded f)) = orient choice (padded f) := by
  obtain ⟨b,witness⟩ := mask_witness (orient choice (padded f))
  apply List.filter_eq_self.mpr
  intro r used
  by_cases hit : TwoTerminal.touches (mask (orient choice (padded f))) r = true
  · obtain ⟨l,inRow,inside⟩ := touches_iff.mp hit
    have live := CNF.mem_vars.mpr ⟨r,used,l.2,inRow⟩
    exact (padded_no_live_witness witness live inside).elim
  · simpa using hit

theorem padded_fixed (f : Formula) (choice : Choice) : reduceWith choice (padded f) = padded f := by
  rw [reduceWith,padded_view_fixed,orient_involutive]

theorem padded_any_schedule (f : Formula) (choices : List Choice) : sweep choices (padded f) = padded f :=
  schedule_fixed (padded_fixed f) choices

#print axioms template_pairs_connected
#print axioms template_pairs_inconsistent
#print axioms template_mask_empty
#print axioms padded_no_live_witness
#print axioms padded_any_schedule

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices
