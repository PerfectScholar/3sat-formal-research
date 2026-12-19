import ResidualSplitPathComponentPeel

namespace CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open TwoTerminal.SignedIncidence (inside matching_of_internal_model)
open TwoTerminal.SignedIncidence.Components
  (query discover discover_mem catalogue_closed active_query block_walk seed_hit seed_catalogued
    block_owners block_connected hop)
open TwoTerminal.SignedIncidence.ComponentCount (block_both matched_iff_count)
open PhaseJoin.Cofactor.Blocks (Closed)
open SinglePairPivot (rowCount)

theorem selected_names_inside {f : CNF Nat} : (selected f).flatten ⊆ inside f := by
  intro v live
  obtain ⟨b,hb,atB⟩ := List.mem_flatten.mp live
  have used := discover_mem.mp (List.mem_filter.mp hb).1
  have inFrame := PhaseJoin.Cofactor.Blocks.block_scope used atB
  rwa [active_query] at inFrame

theorem covered_component_selected {f : CNF Nat} {scope : Names} {seed : Nat}
    (insideScope : scope ⊆ inside f) (closed : Closed (query f) scope)
    (covered : ∃ a : Nat → Bool, ∀ r ∈ localRows f scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2)
    (live : seed ∈ scope) :
    seed ∈ (selected f).flatten := by
  let q := query f
  let b := TwoTerminal.SignedIncidence.Components.atSeed q seed
  have active : seed ∈ PhaseJoin.Cofactor.Blocks.active q := by
    rw [active_query]
    exact insideScope live
  have known := seed_catalogued active
  have stays {v : Nat} (path : Relation.ReflTransGen (hop q) seed v) : v ∈ scope := by
    induction path with
    | refl => exact live
    | tail _ edge ih =>
      obtain ⟨allowed,r,hr,⟨p,hp⟩,⟨s,hs⟩⟩ := edge
      exact closed _ (mem_local.mpr ⟨hr,(_,p),hp,ih⟩) (_,s) hs
        (PhaseJoin.Cofactor.Blocks.mem_active.mp allowed).2
  have sub : b ⊆ scope := fun _ h => stays (block_walk active rfl h)
  obtain ⟨a,cert⟩ := covered
  have pays (r : Clause Nat) (hr : r ∈ localRows f b) :
      ∃ l ∈ r, l.1 ∈ b ∧ a l.1 = l.2 := by
    obtain ⟨inF,l,hl,hit⟩ := mem_local.mp hr
    obtain ⟨p,hp,inScope,value⟩ := cert r (mem_local.mpr ⟨inF,l,hl,sub hit⟩)
    exact ⟨p,hp,catalogue_closed known r hr p hp (insideScope inScope),value⟩
  have fits := (matched_iff_count (block_owners known) (block_both known)
    (block_connected known)).mp (matching_of_internal_model (block_owners known) pays)
  exact List.mem_flatten.mpr ⟨b,List.mem_filter.mpr ⟨discover_mem.mpr known,decide_eq_true fits⟩,seed_hit active⟩

theorem erase_split_noise {name : SplitRetag.SplitName ↪ Nat} {source seed noise raw : CNF Nat}
    {scope : Names}
    (whole : raw.Perm (seed ++ noise)) (insideScope : scope ⊆ inside raw)
    (closed : Closed (query raw) scope)
    (covered : ∃ a : Nat → Bool, ∀ r ∈ localRows raw scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2)
    (coreSafe : ∀ r ∈ seed, ∀ l ∈ r, l.1 ∉ (selected raw).flatten)
    (interference : ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ b : Bool,
      ∀ s ∈ noise, (name (.inr (i,j)),b) ∈ s → ∃ l ∈ s, l.1 ∈ scope) :
    ∃ extras, SplitAlign.Scrambled (erase raw) (seed ++ extras) ∧ LeavesPrivate name source extras := by
  let area := (selected raw).flatten
  let extras := outsideRows noise area
  have left : outsideRows seed area = seed := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact (List.mem_filter.mp (mem_outside.mpr ⟨hr,coreSafe r hr⟩)).2
  have perm : (erase raw).Perm (seed ++ extras) := by
    have kept := whole.filter (fun r => !TwoTerminal.touches area r)
    change (erase raw).Perm (outsideRows (seed ++ noise) area) at kept
    have split : outsideRows (seed ++ noise) area = outsideRows seed area ++ extras :=
      List.filter_append seed noise
    rwa [split,left] at kept
  refine ⟨extras,⟨_,perm,List.forall₂_same.mpr fun _ _ => List.Perm.refl _⟩,?_⟩
  intro i r atI j below b
  apply List.countP_eq_zero.mpr
  intro s hs bad
  obtain ⟨fromNoise,away⟩ := mem_outside.mp hs
  obtain ⟨l,hl,live⟩ := interference i r atI j below b s fromNoise (List.contains_iff_mem.mp bad)
  exact away l hl (covered_component_selected insideScope closed covered live)

theorem rejects_split_with_covered_noise {name : SplitRetag.SplitName ↪ Nat}
    {source seed noise raw : CNF Nat} {scope : Names}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : raw.Perm (seed ++ noise)) (both : PureSweep.BothSigns raw)
    (insideScope : scope ⊆ inside raw) (closed : Closed (query raw) scope)
    (covered : ∃ a : Nat → Bool, ∀ r ∈ localRows raw scope, ∃ l ∈ r, l.1 ∈ scope ∧ a l.1 = l.2)
    (coreSafe : ∀ r ∈ seed, ∀ l ∈ r, l.1 ∉ (selected raw).flatten)
    (interference : ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ b : Bool,
      ∀ s ∈ noise, (name (.inr (i,j)),b) ∈ s → ∃ l ∈ s, l.1 ∈ scope)
    (separated : SplitRetag.Separated source)
    (refuted : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt raw = some false := by
  obtain ⟨extras,partition,privateLinks⟩ :=
    erase_split_noise whole insideScope closed covered coreSafe interference
  have recovered := attempt_with_other_rows name core partition separated privateLinks refuted
  have same : reduced raw = erase raw := by rw [reduced,PureSweep.sweep_of_both both]
  exact attempt_of_reduced_reject (same.symm ▸ Subsumption.attempt_extends recovered)

end CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel
