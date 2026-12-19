import ResidualSplitPathSubsumption

namespace CanonicalResidual.SemanticSupport.SplitPath.Subsumption

open Cslib Cslib.Logic.PL Finset BitString
open SplitRetag (Separated)
open ParityCatalog (RowsInto)
open SinglePairPivot (rowCount)

def MinimalIn (seed raw : CNF Nat) : Prop :=
  ∀ r ∈ seed, ∀ s ∈ raw, s ⊆ r → r ⊆ s

def RemovableReads (name : SplitRetag.SplitName ↪ Nat) (source seed raw : CNF Nat) : Prop :=
  ∀ i : Nat, ∀ r, source[i]? = some r → ∀ j < r.length - 3, ∀ b : Bool,
    ∀ s ∈ raw, (name (.inr (i,j)),b) ∈ s →
      (∃ q ∈ seed, canonical s = canonical q) ∨ ∃ q ∈ raw, q ⊆ s ∧ ¬s ⊆ q

theorem core_retained {raw seed : CNF Nat} (placed : RowsInto seed raw)
    (minimal : MinimalIn seed raw) : seed.map canonical ⊆ clean raw := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨s,hs,same⟩ := placed r hr
  exact mem_clean.mpr ⟨⟨s,hs,canonical_eq_iff.mpr ⟨same.symm.subset,same.subset⟩⟩,minimal r hr⟩

theorem scrubbed_partition {raw seed : CNF Nat} (placed : RowsInto seed raw)
    (minimal : MinimalIn seed raw) (distinct : (seed.map canonical).Nodup) :
    (clean raw).Perm (seed.map canonical ++
      (clean raw).filter (fun q => !(seed.map canonical).contains q)) := by
  let base := seed.map canonical
  let test := base.contains
  have left : ((clean raw).filter test).Perm base := by
    apply (List.perm_ext_iff_of_nodup ((clean_nodup raw).sublist List.filter_sublist) distinct).mpr
    intro q
    simp only [List.mem_filter,test,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨core_retained placed minimal h,h⟩⟩
  exact (List.filter_append_perm test (clean raw)).symm.trans (left.append_right _)

theorem clean_instance {name : SplitRetag.SplitName ↪ Nat} {source seed raw : CNF Nat}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (simple : ∀ r ∈ seed, r.Nodup)
    (distinct : (seed.map canonical).Nodup)
    (placed : RowsInto seed raw)
    (minimal : MinimalIn seed raw)
    (removable : RemovableReads name source seed raw) :
    ∃ extras, SplitAlign.Scrambled (clean raw) (seed.map canonical ++ extras) ∧
      SplitAlign.Scrambled (seed.map canonical) (source.to3CNF.relabel name) ∧
      LeavesPrivate name source extras := by
  let extras := (clean raw).filter (fun q => !(seed.map canonical).contains q)
  refine ⟨extras,⟨_,scrubbed_partition placed minimal distinct,
    List.forall₂_same.mpr (fun _ _ => List.Perm.refl _)⟩,?_,?_⟩
  · obtain ⟨rs,perm,aligned⟩ := core
    refine ⟨rs.map canonical,perm.map _,List.forall₂_map_left_iff.mpr ?_⟩
    have rsSimple (q : Row) (hq : q ∈ rs) := simple q (perm.mem_iff.mpr hq)
    have paired (as bs : CNF Nat) (rel : List.Forall₂ List.Perm as bs)
        (plain : ∀ r ∈ as,r.Nodup) : List.Forall₂ (fun a b => (canonical a).Perm b) as bs := by
      induction rel with
      | nil => exact .nil
      | @cons a b as bs ab rest ih =>
        exact .cons ((canonical_perm (plain a List.mem_cons_self)).trans ab)
          (ih fun q hq => plain q (List.mem_cons_of_mem _ hq))
    exact paired rs _ aligned rsSimple
  · intro i r atI j within b
    apply List.countP_eq_zero.mpr
    intro s hs hit
    obtain ⟨survived,away⟩ := List.mem_filter.mp hs
    obtain ⟨old,used,rfl⟩ := clean_representative survived
    have live := mem_canonical.mp (List.contains_iff_mem.mp hit)
    rcases removable i r atI j within b old used live with ⟨q,hq,same⟩ | ⟨q,hq,sub,proper⟩
    · have copy : canonical old ∈ seed.map canonical := same.symm ▸ List.mem_map_of_mem hq
      rw [List.contains_iff_mem.mpr copy] at away
      exact Bool.noConfusion away
    · exact proper ((mem_clean.mp survived).2 q hq sub)

theorem attempt_with_removable_reads {name : SplitRetag.SplitName ↪ Nat} {source seed raw : CNF Nat}
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (simple : ∀ r ∈ seed, r.Nodup)
    (distinct : (seed.map canonical).Nodup)
    (placed : RowsInto seed raw)
    (minimal : MinimalIn seed raw)
    (removable : RemovableReads name source seed raw)
    (separated : Separated source)
    (rejected : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt raw = some false := by
  obtain ⟨extras,whole,cleanCore,privateLinks⟩ := clean_instance core simple distinct placed minimal removable
  exact attempt_of_clean_reject (attempt_with_other_rows name cleanCore whole separated privateLinks rejected)

theorem attempt_tseitin_with_removable_reads {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitRetag.SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected)
    (enough : 3 ≤ Fintype.card V ∨ SplitRetag.TwoNonloops ends) (odd : parityOn univ charge = true)
    {seed raw : CNF Nat}
    (core : SplitAlign.Scrambled seed (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name))
    (simple : ∀ r ∈ seed, r.Nodup)
    (distinct : (seed.map canonical).Nodup)
    (placed : RowsInto seed raw)
    (minimal : MinimalIn seed raw)
    (removable : RemovableReads name ((CNF.tseitinFormula ends charge).relabel edgeName) seed raw) :
    attempt raw = some false := by
  obtain ⟨extras,whole,cleanCore,privateLinks⟩ := clean_instance core simple distinct placed minimal removable
  exact attempt_of_clean_reject
    (attempt_tseitin_with_other_rows ends charge edgeName name connected enough odd cleanCore whole privateLinks)

end CanonicalResidual.SemanticSupport.SplitPath.Subsumption
