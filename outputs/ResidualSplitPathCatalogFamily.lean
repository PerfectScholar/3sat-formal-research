import ResidualSplitPathCatalogCoverage

namespace CanonicalResidual.SemanticSupport.SplitPath

open Cslib Cslib.Logic.PL Finset BitString
open SplitRetag (SplitName Separated rowCount_scrambled split_aux_rowCount split_original_rowCount)
open SinglePairPivot (rowCount)
open ParityCatalog (RowsInto)

set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

theorem materialize_length (f : CNF Nat) : (materialize f).length = 2 * f.length := by
  simp [materialize,additions,Nat.two_mul]

def LeavesPrivate (name : SplitRetag.SplitName ↪ Nat) (source noise : CNF Nat) : Prop :=
  ∀ i : Nat,∀ r,source[i]? = some r → ∀ j < r.length-3,∀ b : Bool,
    rowCount noise (name (.inr (i,j)),b) = 0

theorem recover_with_other_rows {source seed noise raw : CNF Nat} (name : SplitRetag.SplitName ↪ Nat)
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : SplitAlign.Scrambled raw (seed ++ noise))
    (separated : Separated source) (privateLinks : LeavesPrivate name source noise) :
    RowsInto (source.relabel (name ∘ Sum.inl)) (materialize raw) := by
  have placed : RowsInto (source.to3CNF.relabel name) raw := by
    intro r hr
    obtain ⟨q,hq,pq⟩ := SplitRetag.scrambled_row core hr
    obtain ⟨s,hs,ps⟩ := SplitRetag.scrambled_row whole (List.mem_append_left noise hq)
    exact ⟨s,hs,pq.symm.trans ps.symm⟩
  have once (i : Nat) (r : Clause Nat) (atI : source[i]? = some r) (j : Nat)
      (bound : j < r.length-3) (b : Bool) : rowCount raw (name (.inr (i,j)),b) = 1 := by
    rw [rowCount_scrambled whole,rowCount,List.countP_append,← rowCount,← rowCount,
      rowCount_scrambled core,split_aux_rowCount name source i j r atI bound b,
      privateLinks i r atI j bound b,Nat.add_zero]
  have quiet (v : Nat) (seen : v ∈ source.vars) : SplitRetag.marked raw (name (.inl v)) = false := by
    obtain ⟨b,freq⟩ := separated v seen
    have enough : 2 ≤ rowCount raw (name (.inl v),b) := by
      rw [rowCount_scrambled whole,rowCount,List.countP_append,← rowCount,← rowCount,rowCount_scrambled core]
      exact (freq.trans (split_original_rowCount name source v b)).trans (Nat.le_add_right _ _)
    have notOne : rowCount raw (name (.inl v),b) ≠ 1 := by omega
    cases b <;> simp [SplitRetag.marked,notOne]
  exact source_reappears name placed once quiet

theorem attempt_with_other_rows {source seed noise raw : CNF Nat} (name : SplitRetag.SplitName ↪ Nat)
    (core : SplitAlign.Scrambled seed (source.to3CNF.relabel name))
    (whole : SplitAlign.Scrambled raw (seed ++ noise))
    (separated : Separated source) (privateLinks : LeavesPrivate name source noise)
    (rejected : ParityCatalog.attempt (source.relabel (name ∘ Sum.inl)) = some false) :
    attempt raw = some false :=
  ParityCatalog.reject_mono (recover_with_other_rows name core whole separated privateLinks) rejected

theorem attempt_tseitin_with_other_rows {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitRetag.SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected)
    (enough : 3 ≤ Fintype.card V ∨ SplitRetag.TwoNonloops ends)
    (odd : parityOn univ charge = true)
    {seed noise raw : CNF Nat}
    (core : SplitAlign.Scrambled seed (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name))
    (whole : SplitAlign.Scrambled raw (seed ++ noise))
    (privateLinks : LeavesPrivate name ((CNF.tseitinFormula ends charge).relabel edgeName) noise) :
    attempt raw = some false := by
  let original := CNF.tseitinFormula ends charge
  let both : E ↪ Nat := ⟨name ∘ Sum.inl ∘ edgeName,
    name.injective.comp (Sum.inl_injective.comp edgeName.injective)⟩
  have same : (original.relabel edgeName).relabel (name ∘ Sum.inl) = original.relabel both := by
    simp only [CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp,both]
    rfl
  have known : ParityCatalog.attempt (original.relabel both) = some false := by
    simpa only [SplitDecode.attempt_roundtrip,odd,Bool.not_true] using
      SplitDecode.attempt_tseitin ends charge both connected
  exact attempt_with_other_rows name core whole (SplitRetag.tseitin_separated ends charge edgeName connected enough)
    privateLinks (same.symm ▸ known)

end CanonicalResidual.SemanticSupport.SplitPath
