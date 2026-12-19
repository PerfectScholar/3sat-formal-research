import ResidualIncidenceNeighborhoodNative
import ResidualSignedIncidenceMatchingNative

namespace CanonicalResidual.TwoTerminal.IncidencePadding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.TwoTerminal.SignedIncidence (inside eligible)

set_option maxHeartbeats 1000000

private theorem count_append (f g : CNF Nat) (l : Literal Nat) :
    AutarkyProfile.occurrences (f ++ g) l = AutarkyProfile.occurrences f l + AutarkyProfile.occurrences g l := by
  simp [AutarkyProfile.occurrences,List.filter_append]

private theorem count_zero (f : CNF Nat) (l : Literal Nat) (absent : ∀ r ∈ f,l ∉ r) :
    AutarkyProfile.occurrences f l = 0 := by
  unfold AutarkyProfile.occurrences
  rw [List.filter_eq_nil_iff.mpr (by simpa using absent)]
  rfl

private theorem count_in_cell {t : Tag} (legal : Legal t) {k : Nat} (hk : k < 21) (b : Bool) :
    AutarkyProfile.occurrences (gadget t) (place t k,b) = 1 := by
  have lookup (r : Row) : (r.relabel (place t)).contains (place t k,b) = r.contains (k,b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact ⟨preimage_literal legal,fun h => List.mem_map_of_mem (f := Prod.map (place t) id) h⟩
  unfold gadget
  simpa only [AutarkyProfile.occurrences,CNF.relabel,List.filter_map,Function.comp_def,lookup,List.length_map]
    using IncidenceCell.balanced hk b

theorem private_occurrences {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    {k : Nat} (hk : k < 21) (hp : ¬ ThreeBoundaryPadding.exposed k) (b : Bool) :
    AutarkyProfile.occurrences (pad cap f) (place t k,b) = 1 := by
  let lit : Literal Nat := (place t k,b)
  have bodyZero : AutarkyProfile.occurrences (f.relabel source) lit = 0 := by
    apply count_zero
    intro r hr hit
    obtain ⟨base,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨v,s⟩,_,eq⟩ := List.mem_map.mp hit
    exact private_not_source (tag_legal ht) hk hp v (congrArg Prod.fst eq).symm
  let rest := (tags cap f).erase t
  have roster : (tags cap f).Perm (t :: rest) := List.perm_cons_erase ht
  have absent : t ∉ rest := (List.nodup_cons.mp (roster.nodup_iff.mp (ThreeBoundaryPadding.tags_nodup cap f))).1
  have restZero : AutarkyProfile.occurrences (rest.flatMap gadget) lit = 0 := by
    apply count_zero
    intro r hr hit
    obtain ⟨s,hs,inc⟩ := List.mem_flatMap.mp hr
    have legal := tag_legal ((List.erase_sublist (a := t) (l := tags cap f)).subset hs)
    have eq := private_owner legal (tag_legal ht) hk hp (row_scope inc (support_mem.mpr ⟨lit,hit,rfl⟩))
    exact absent (eq ▸ hs)
  have move : AutarkyProfile.occurrences ((tags cap f).flatMap gadget) lit =
      AutarkyProfile.occurrences ((t :: rest).flatMap gadget) lit := by
    unfold AutarkyProfile.occurrences
    exact ((roster.flatMap_right gadget).filter (fun r : Row => r.contains lit)).length_eq
  change AutarkyProfile.occurrences (f.relabel source ++ (tags cap f).flatMap gadget) lit = 1
  rw [count_append,bodyZero,move,List.flatMap_cons,count_append,restZero]
  simpa only [Nat.zero_add,Nat.add_zero] using count_in_cell (tag_legal ht) hk b

theorem private_in_matching {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {k : Nat} (hk : k < 21) (hp : ¬ ThreeBoundaryPadding.exposed k) :
    place t k ∈ inside (pad cap f) := by
  have seen := scope_active used (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩)
  exact List.mem_filter.mpr ⟨seen,by simp [eligible,private_occurrences used hk hp]⟩

theorem source_outside_matching {cap : Nat} {f : CNF Nat} {v : Nat} (active : v ∈ f.distinctVars) :
    source v ∉ inside (pad cap f) := by
  intro picked
  obtain ⟨ht,eqT⟩ := source_block (cap := cap) active
  let t : Tag := (2*v,0)
  let u : Tag := (2*v,2)
  have usedU : u ∈ tags cap f := ThreeBoundaryPadding.tags_mem.mpr
    ⟨(ThreeBoundaryPadding.tags_mem.mp ht).1,by change 2 < 3; decide⟩
  have eqU : place u 8 = source v := by
    simp [u,place,ThreeBoundaryPadding.place,ThreeBoundaryPadding.next,source,ThreeBoundaryPadding.source]
  let p : Row := [(2,true),(4,true),(5,true)]
  let q : Row := [(8,true),(7,true),(6,true)]
  have onP : p ∈ IncidenceCell.table := by decide
  have onQ : q ∈ IncidenceCell.table := by decide
  have rowP : p.relabel (place t) ∈ gadget t := List.mem_map_of_mem onP
  have rowQ : q.relabel (place u) ∈ gadget u := List.mem_map_of_mem onQ
  have hitP : (source v,true) ∈ p.relabel (place t) := by
    change place t 2 = source v at eqT
    rw [← eqT]
    exact List.mem_map_of_mem (f := Prod.map (place t) id) (show (2,true) ∈ p by decide)
  have hitQ : (source v,true) ∈ q.relabel (place u) := by
    rw [← eqU]
    exact List.mem_map_of_mem (f := Prod.map (place u) id) (show (8,true) ∈ q by decide)
  have same := SignedIncidence.occurrence_unique (SignedIncidence.inside_eligible picked true)
    (own ht rowP) (own usedU rowQ) hitP hitQ
  have pScope := row_scope rowP
  have qScope := row_scope rowQ
  rw [← same] at qScope
  have both : support (p.relabel (place t)) ⊆ scope t ∩ scope u :=
    fun _ h => Finset.mem_inter.mpr ⟨pScope h,qScope h⟩
  have few := (Finset.card_le_card both).trans
    (scope_overlap (tag_legal ht) (tag_legal usedU) (by intro h; have eq := congrArg Prod.snd h; contradiction))
  have three := ((gadget_linear (tag_legal ht)).1 _ rowP).2
  omega

private theorem source_rows_untouched {cap : Nat} {f : CNF Nat} {r : Row} (body : r ∈ f.relabel source) :
    touches (inside (pad cap f)) r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,hl,active⟩ := (touches_iff ..).mp yes
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp body
  obtain ⟨⟨v,bit⟩,used,rfl⟩ := List.mem_map.mp hl
  exact source_outside_matching (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,bit,used⟩)) active

private theorem private_value {t : Tag} (legal : Legal t) {k : Nat} (hk : k < 21)
    (hp : ¬ ThreeBoundaryPadding.exposed k) (a : Nat → Bool) :
    lift a (place t k) = (k % 3 == 1) := by
  by_cases old : k < 9
  · have j : t.2 < 3 := legal
    have natural : (ThreeBoundaryPadding.place t k) % 64 = 10*t.2+k+8 := by
      rw [ThreeBoundaryPadding.private_place old hp]
      omega
    have residue : ((ThreeBoundaryPadding.place t k % 64 - 8) % 10) = k := by rw [natural]; omega
    have out : ThreeBoundaryPadding.place t k % 64 ≠ 3 := by omega
    simp [old_place old,evenName,lift,out,residue]
  · have parity : place t k % 2 ≠ 0 := by rw [new_place (by omega) hk]; omega
    have half : place t k / 2 % 64 = k := by rw [new_place (by omega) hk]; omega
    simp [lift,parity,half]

private theorem internal_witness {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    (a : Nat → Bool) {r : Row} (hr : r ∈ gadget t) :
    ∃ l ∈ r,l.1 ∈ inside (pad cap f) ∧ lift a l.1 = l.2 := by
  have check : IncidenceCell.table.all (fun row => row.any (fun l =>
    decide (¬ ThreeBoundaryPadding.exposed l.1) && ((l.1 % 3 == 1) == l.2))) = true := by decide +kernel
  obtain ⟨row,onTable,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp check row onTable)
  obtain ⟨aPrivate,truth⟩ := Bool.and_eq_true_iff.mp both
  have hp := of_decide_eq_true aPrivate
  have small := IncidenceCell.range onTable hl
  exact ⟨(place t l.1,l.2),List.mem_map_of_mem (f := Prod.map (place t) id) hl,
    private_in_matching ht small hp,(private_value (tag_legal ht) small hp a).trans (beq_iff_eq.mp truth)⟩

theorem matching_recovers (cap : Nat) (f : CNF Nat) : SignedIncidence.check (pad cap f) = true := by
  apply SignedIncidence.matching_of_internal_model (b := lift (fun _ => false))
  · exact SignedIncidence.owners_of_subset (fun _ hr => (mem_local.mp hr).1)
  · intro r used
    have rowMem := (mem_local.mp used).1
    rcases List.mem_append.mp rowMem with body | padded
    · have denied := source_rows_untouched (cap := cap) body
      have selected := (List.mem_filter.mp used).2
      rw [denied] at selected
      contradiction
    · obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp padded
      exact internal_witness ht _ hr

theorem matching_recovers_source (cap : Nat) (f : CNF Nat) :
    SignedIncidence.run (pad cap f) = f.relabel source := by
  have accepts := matching_recovers cap f
  change SignedIncidence.checkOn (pad cap f) (inside (pad cap f)) = true at accepts
  simp only [SignedIncidence.run,SignedIncidence.removed,accepts,ite_true]
  change ((f.relabel source ++ (tags cap f).flatMap gadget).filter (fun r => !touches (inside (pad cap f)) r)) = _
  rw [List.filter_append]
  have kept : (f.relabel source).filter (fun r => !touches (inside (pad cap f)) r) = f.relabel source := by
    apply List.filter_eq_self.mpr
    intro r hr
    rw [source_rows_untouched hr]
    decide
  have gone : ((tags cap f).flatMap gadget).filter (fun r => !touches (inside (pad cap f)) r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨t,ht,there⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,yes,_⟩ := internal_witness ht (fun _ => false) there
    rw [(touches_iff ..).mpr ⟨l,hl,yes⟩]
    decide
  rw [kept,gone,List.append_nil]

theorem unbounded_parameter_comparison (frame width cap : Nat) (f : CNF Nat) :
    NeighborhoodBatch.run width cap (pad frame f) = pad frame f ∧
      SignedIncidence.run (pad frame f) = f.relabel source :=
  ⟨neighborhood_fixed frame width cap f,matching_recovers_source frame f⟩

end CanonicalResidual.TwoTerminal.IncidencePadding
