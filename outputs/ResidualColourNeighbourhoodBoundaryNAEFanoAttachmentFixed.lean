import ResidualColourNeighbourhoodBoundaryNAEFanoAttachmentGeometry

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.JointFixed (atSite home patch padded)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
open CanonicalResidual.LiteralSelector.NAEMotif (sameRow neg)

set_option maxRecDepth 19700
set_option maxHeartbeats 4900000

def SameNames (r q : Row) : Prop := ∀ x, x ∈ r.map Prod.fst ↔ x ∈ q.map Prod.fst

private theorem equal_names {r q : Row} (same : sameRow q r = true) : SameNames r q := by
  have ⟨fromR,fromQ⟩ := Bool.and_eq_true_iff.mp same
  intro x
  constructor
  · intro used
    obtain ⟨l,lit,rfl⟩ := List.mem_map.mp used
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp fromR l lit))
  · intro used
    obtain ⟨l,lit,rfl⟩ := List.mem_map.mp used
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp fromQ l lit))

theorem named_match {f : Formula} {r : Row} (hit : Quotient.hasMatch f r = true) :
    ∃ q ∈ f, SameNames r q := by
  obtain ⟨q,listed,yes⟩ := List.any_eq_true.mp hit
  have choices : sameRow q r = true ∨ sameRow q (r.map neg) = true := by simpa using yes
  refine ⟨q,listed,?_⟩
  rcases choices with direct | flipped
  · exact equal_names direct
  · intro x
    simpa [List.map_map,Function.comp_def,neg] using equal_names flipped x

def privateAt (s : FanoBoundary.Site) (i : Fin 4) : Nat := FanoBoundary.privateName s i.val

theorem private_at_injective {s : FanoBoundary.Site} (safe : FanoBoundary.scopeSafe s = true) :
    Function.Injective (privateAt s) := by
  have size : (FanoContract.privateNames s).dedup.length = (FanoContract.privateNames s).length := by
    simpa [FanoContract.privateNames] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp safe).1
  have unique : (FanoContract.privateNames s).Nodup :=
    (List.dedup_sublist _ |>.eq_of_length size) ▸ List.nodup_dedup _
  simp only [FanoContract.privateNames,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at unique
  obtain ⟨⟨h01,h02,h03⟩,⟨h12,h13⟩,h23,_⟩ := unique
  intro i j eq
  fin_cases i <;> fin_cases j <;>
    simp_all [privateAt,FanoBoundary.privateName,FanoContract.privateNames,Fin.ext_iff]

private theorem key_shape : ∀ e ∈ FanoBoundary.keys,
    e.2.1 < 4 ∧ e.2.2 < 4 ∧ e.2.1 ≠ e.2.2 := by
  unfold FanoBoundary.keys FanoSigns.edges
  decide +kernel

private theorem pair_key : ∀ i j : Fin 4, i ≠ j →
    ∃ e ∈ FanoBoundary.keys,
      (e.2.1 = i.val ∧ e.2.2 = j.val) ∨ (e.2.1 = j.val ∧ e.2.2 = i.val) := by
  unfold FanoBoundary.keys FanoSigns.edges
  decide +kernel

private theorem left_in_row (p : FanoBoundary.Packet) (e : FanoBoundary.RowKey) :
    FanoBoundary.privateName p.1 e.2.1 ∈ (FanoBoundary.row p e).map Prod.fst := by
  rcases e with ⟨i,j,k⟩
  simp [FanoBoundary.row,FanoBoundary.rowNames]

private theorem right_in_row (p : FanoBoundary.Packet) (e : FanoBoundary.RowKey) :
    FanoBoundary.privateName p.1 e.2.2 ∈ (FanoBoundary.row p e).map Prod.fst := by
  rcases e with ⟨i,j,k⟩
  simp [FanoBoundary.row,FanoBoundary.rowNames]

private theorem needed_rows {f : Formula} {p : FanoBoundary.Packet} (ready : FanoBoundary.ready f p = true)
    {q : Row} (used : q ∈ FanoBoundary.body p) : Quotient.hasMatch f q = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2 _ used

theorem body_clique {f : Formula} {p : FanoBoundary.Packet} (ready : FanoBoundary.ready f p = true) :
    ∀ i j, i ≠ j → Adjacent f (privateAt p.1 i) (privateAt p.1 j) := by
  intro i j apart
  obtain ⟨e,found,h⟩ := pair_key i j apart
  have body : FanoBoundary.row p e ∈ FanoBoundary.body p := List.mem_map_of_mem found
  obtain ⟨r,present,same⟩ := named_match (needed_rows ready body)
  have left := same _ |>.mp (left_in_row p e)
  have right := same _ |>.mp (right_in_row p e)
  rcases h with ⟨one,two⟩ | ⟨one,two⟩
  · rw [one] at left
    rw [two] at right
    exact ⟨r,present,left,right⟩
  · rw [one] at left
    rw [two] at right
    exact ⟨r,present,right,left⟩

theorem padded_no_ready (f : Formula) (p : FanoBoundary.Packet) : FanoBoundary.ready (padded f) p = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).1
  have inj := private_at_injective safe
  have roots := four_clique_only_roots inj (body_clique ready)
  have bodyRoots {r : Row} (listed : r ∈ FanoBoundary.body p) {z : Nat} (named : z ∈ r.map Prod.fst) :
      ∃ x, z = home x := by
    obtain ⟨e,key,rfl⟩ := List.mem_map.mp listed
    obtain ⟨lo,hi,apart⟩ := key_shape e key
    let i : Fin 4 := ⟨e.2.1,lo⟩
    let j : Fin 4 := ⟨e.2.2,hi⟩
    obtain ⟨x,_,first⟩ := roots i
    obtain ⟨y,_,second⟩ := roots j
    have different : x ≠ y := by
      intro same
      have clash := inj (first.trans (by rw [same,← second]))
      exact apart (congrArg Fin.val clash)
    obtain ⟨q,present,names⟩ := named_match (needed_rows ready listed)
    have onFirst : privateAt p.1 i ∈ q.map Prod.fst := (names _).mp (left_in_row p e)
    have onSecond : privateAt p.1 j ∈ q.map Prod.fst := (names _).mp (right_in_row p e)
    have core := row_with_two_roots present different (first ▸ onFirst) (second ▸ onSecond)
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp core
    have inQ := (names _).mp named
    rw [JointFixed.names_relabel] at inQ
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inQ
    exact ⟨v,rfl⟩
  obtain ⟨x,live,first⟩ := roots 0
  obtain ⟨r,listed,homeIn,privateIn⟩ := root_has_private_row live
  have inside : home x ∈ FanoContract.privateNames p.1 := by
    rw [← first]
    exact List.mem_cons_self
  obtain ⟨l,inR,nameEq⟩ := List.mem_map.mp homeIn
  have touched : FanoContract.touches p.1 r = true :=
    List.any_eq_true.mpr ⟨l,inR,List.contains_iff_mem.mpr (nameEq.symm ▸ inside)⟩
  have cover := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 r listed
  have matched : Quotient.hasMatch (FanoBoundary.body p) r = true := by simpa [touched] using cover
  obtain ⟨q,inBody,same⟩ := named_match matched
  obtain ⟨y,clash⟩ := bodyRoots inBody ((same _).mp privateIn)
  have bad := (JointFixed.sites_disjoint (by decide : 1 < 9) (by decide : 0 < 9) clash).2
  exact (by decide : 1 ≠ 0) bad

theorem padded_no_site (f : Formula) : FanoBoundary.pick (padded f) = none := by
  apply List.find?_eq_none.mpr
  intro p _ accepted
  have enabled := (FanoBoundary.admitted accepted).1
  rw [padded_no_ready] at enabled
  contradiction

private theorem relabel_positive {f : Formula} (name : Nat → Nat)
    (yes : OneSAT.positiveCheck f = true) : OneSAT.positiveCheck (f.relabel name) = true := by
  have original := (OneSAT.positiveCheck_iff _).mp yes
  apply (OneSAT.positiveCheck_iff _).mpr
  intro r listed l found
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp listed
  obtain ⟨v,inOld,rfl⟩ := List.mem_map.mp found
  exact original old used v inOld

theorem padded_positive {f : Formula} (yes : OneSAT.positiveCheck f = true) :
    OneSAT.positiveCheck (padded f) = true := by
  apply (OneSAT.positiveCheck_iff _).mpr
  intro r used l hit
  rcases List.mem_append.mp used with original | extra
  · exact (OneSAT.positiveCheck_iff _).mp (relabel_positive home yes) r original l hit
  · obtain ⟨owner,_,inPatch⟩ := List.mem_flatMap.mp extra
    have plus : OneSAT.positiveCheck JointFixed.pattern = true := by decide +kernel
    exact (OneSAT.positiveCheck_iff _).mp (relabel_positive (atSite owner) plus) r inPatch l hit

private theorem binary_none {f : Formula} (shape : f.IsExactThreeDistinct) :
    ParityClosure.binaryEdges f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  obtain ⟨u,v,row,_⟩ := ParityClosure.binary_witness used
  have len := (shape _ row).1
  simp at len

theorem padded_no_parity {f : Formula} (width : f.IsExactThreeDistinct)
    (yes : OneSAT.positiveCheck f = true) : ParityClosure.edges (padded f) = [] := by
  simp [ParityClosure.edges,binary_none (JointFixed.padded_exact_three width),
    Quotient.Closure.positive_no_edges (padded_positive yes)]

theorem padded_terminal {f : Formula} (width : f.IsExactThreeDistinct)
    (yes : OneSAT.positiveCheck f = true) : ParityClosure.advance (padded f) = none :=
  (ParityClosure.terminal_iff _).mpr ⟨padded_no_parity width yes,padded_no_site f⟩

theorem padded_fixed {f : Formula} (width : f.IsExactThreeDistinct)
    (yes : OneSAT.positiveCheck f = true) : ParityClosure.close (padded f) = padded f := by
  change ParityClosure.run (padded f) (ParityClosure.measure (padded f)) = padded f
  cases ParityClosure.measure (padded f) <;> simp [ParityClosure.run,padded_terminal width yes]

private theorem core_only_roots {f : Formula} {r : Row} {z : Nat}
    (core : r ∈ f.relabel home) (used : z ∈ r.map Prod.fst) : ∃ x, z = home x := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp core
  rw [JointFixed.names_relabel] at used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
  exact ⟨x,rfl⟩

private theorem patch_root {x y : Nat} {r : Row} (fromPatch : r ∈ patch x) (used : home y ∈ r.map Prod.fst) :
    y = x := by
  obtain ⟨i,small,eq⟩ := JointFixed.patch_owns_name fromPatch used
  exact (JointFixed.sites_disjoint (by decide : 0 < 9) small eq).1

private theorem core_patch_meet {f : Formula} {r q : Row} {x u v : Nat}
    (core : r ∈ f.relabel home) (inPatch : q ∈ patch x)
    (ur : u ∈ r.map Prod.fst) (vr : v ∈ r.map Prod.fst)
    (uq : u ∈ q.map Prod.fst) (vq : v ∈ q.map Prod.fst) : u = v := by
  obtain ⟨a,rfl⟩ := core_only_roots core ur
  obtain ⟨b,rfl⟩ := core_only_roots core vr
  exact congrArg home ((patch_root inPatch uq).trans (patch_root inPatch vq).symm)

theorem padded_linear {f : Formula} (linear : LinearRows f) : LinearRows (padded f) := by
  intro r inR q inQ u ur v vr apart uq vq
  rcases List.mem_append.mp inR with originalR | extraR <;> rcases List.mem_append.mp inQ with originalQ | extraQ
  · exact linear_relabel linear JointFixed.home_injective r originalR q originalQ u ur v vr apart uq vq
  · obtain ⟨x,_,blockQ⟩ := List.mem_flatMap.mp extraQ
    exact (apart (core_patch_meet originalR blockQ ur vr uq vq)).elim
  · obtain ⟨x,_,blockR⟩ := List.mem_flatMap.mp extraR
    exact (apart (core_patch_meet originalQ blockR uq vq ur vr)).elim
  · obtain ⟨x,_,blockR⟩ := List.mem_flatMap.mp extraR
    obtain ⟨y,_,blockQ⟩ := List.mem_flatMap.mp extraQ
    obtain ⟨i,hi,eqI⟩ := JointFixed.patch_owns_name blockR ur
    obtain ⟨j,hj,eqJ⟩ := JointFixed.patch_owns_name blockQ uq
    have owners := (JointFixed.sites_disjoint hi hj (eqI.symm.trans eqJ)).1
    subst y
    by_contra distinct
    exact JointFixed.patch_line blockR blockQ distinct ur vr apart uq vq

theorem padded_linear_terminal {f : Formula} (width : f.IsExactThreeDistinct)
    (linear : LinearRows f) : ParityClosure.advance (padded f) = none := by
  have shape := JointFixed.padded_exact_three width
  refine (ParityClosure.terminal_iff _).mpr ⟨?_,padded_no_site f⟩
  simp [ParityClosure.edges,binary_none shape,linear_no_edges shape (padded_linear linear)]

theorem padded_occurrence_lower {f : Formula} {v : Nat} (used : v ∈ (padded f).vars) :
    3 ≤ (hitRows (padded f) v).length := by
  obtain ⟨x,old,i,rfl⟩ := JointFixed.padded_name_site used
  by_cases root : i.val = 0
  · have smaller := JointFixed.old_hit_more_than_three old
    rw [root]
    exact Nat.le_of_lt smaller
  · rw [JointFixed.private_hit old root,JointFixed.patch_hit_length]

private theorem unavailable_replacement (g : Formula) (v : Nat) (enough : 3 ≤ g.length) :
    replacement g v = none := by
  rcases g with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;> simp_all [replacement]

theorem padded_occurrence_core {f : Formula} (width : f.IsExactThreeDistinct) :
    core (padded f) = padded f := by
  have distinct : DistinctNames (padded f) := fun r used => (JointFixed.padded_exact_three width r used).2
  rw [core,JointFixed.normalize_unique distinct]
  have stay (k : Nat) (queue : List Nat) (live : queue ⊆ (padded f).vars) :
      (tick^[k] (padded f,queue)).1 = padded f := by
    induction k generalizing queue with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases short : smallRow (padded f)
      · cases queue with
        | nil => simpa [tick,short] using ih [] live
        | cons v rest =>
          have none := unavailable_replacement _ v (padded_occurrence_lower (live List.mem_cons_self))
          simpa [tick,short,none] using ih rest (fun _ used => live (List.mem_cons_of_mem _ used))
      · simpa [tick,short] using ih queue live
  exact stay _ _ (fun _ used => CNF.mem_distinctVars.mp used)

#print axioms named_match
#print axioms private_at_injective
#print axioms body_clique
#print axioms padded_no_ready
#print axioms padded_no_site
#print axioms padded_positive
#print axioms padded_terminal
#print axioms padded_fixed
#print axioms padded_linear
#print axioms padded_linear_terminal
#print axioms padded_occurrence_lower
#print axioms padded_occurrence_core

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments
