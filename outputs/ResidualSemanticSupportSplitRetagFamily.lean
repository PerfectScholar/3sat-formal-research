import ResidualSemanticSupportSplitRetagAssembly

namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib Cslib.Logic.PL Cslib.Complexity
open SinglePairPivot (rowCount)

noncomputable def paritySource (blocks : List (Finset Nat × Bool)) : CNF Nat :=
  blocks.flatMap fun p => CNF.parityOnEq p.1 p.2

theorem parity_source_separated (blocks : List (Finset Nat × Bool)) (wide : ∀ p ∈ blocks, 3 ≤ p.1.card) :
    Separated (paritySource blocks) := by
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq inside
  have belongs : v ∈ p.1 := (Clause.mem_exclude.mp lit).1
  have sub : (CNF.parityOnEq p.1 p.2).Sublist (paritySource blocks) := by
    have one : [p].Sublist blocks := List.singleton_sublist.mpr hp
    simpa [paritySource] using one.flatMap (fun p => CNF.parityOnEq p.1 p.2)
  refine ⟨false,(parity_block_frequent p.1 p.2 v belongs (wide p hp) false).trans ?_⟩
  exact sub.countP_le (p := fun r : Clause Nat => r.contains (v,false))

private theorem no_complement (blocks : List (Finset Nat × Bool)) :
    ∀ r ∈ paritySource blocks, ∀ v : Nat, ¬((v,false) ∈ r ∧ (v,true) ∈ r) := by
  intro r hr v both
  obtain ⟨p,_,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq inside
  exact (by decide : false ≠ true) ((Clause.mem_exclude.mp both.1).2.trans (Clause.mem_exclude.mp both.2).2.symm)

theorem attempt_masked_parityBlocks {f : CNF Nat} (name : SplitName ↪ Nat)
    (blocks : List (Finset Nat × Bool)) (wide : ∀ p ∈ blocks, 3 ≤ p.1.card)
    (rel : SplitAlign.Scrambled f ((paritySource blocks).to3CNF.relabel name)) :
    ∃ b, attempt f = some b ∧ (b = true ↔ (paritySource blocks).Satisfiable) := by
  let original : Nat ↪ Nat := ⟨name ∘ Sum.inl,fun _ _ h => Sum.inl.inj (name.injective h)⟩
  obtain ⟨b,ans⟩ := SplitDecode.attempt_named_parityBlocks original blocks
  have pass := (attempt_separated rel (parity_source_separated blocks wide) (no_complement blocks)).trans ans
  exact ⟨b,pass,(ParityCatalog.attempt_sound ans).trans (CNF.satisfiable_relabel original.injective _)⟩

private def mixed : CNF Nat := ParityCatalog.block [4,1,9,2] false ++ ParityCatalog.block [1,2,9] false

private def hide (f : CNF Nat) : CNF Nat := (((toThreeSAT f).relabel (fun v => 2*v+1000)).map List.reverse).reverse

set_option linter.hashCommand false in
#guard attempt (hide mixed) == some true

set_option linter.hashCommand false in
#guard attempt (hide (mixed ++ ParityCatalog.block [1,2,9] true)) == some false

end CanonicalResidual.SemanticSupport.SplitRetag
