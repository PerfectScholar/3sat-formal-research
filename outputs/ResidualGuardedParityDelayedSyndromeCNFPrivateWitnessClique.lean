import ResidualGuardedParityDelayedSyndromeCNFPrivateWitnessNative
import ResidualGuardedParityDelayedSyndromeCNFFrontierCliquePolyBudget

/-! The pruning pass removes the paired formulas before any frontier table is built. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

open Cslib.Logic.PL

private theorem name_ne_witness (k i j : Nat) : Clique.name k ≠ Clique.witness i j := by
  intro eq
  change 2*k = 2*Nat.pair i j+1 at eq
  omega

private theorem witness_occurs {i j a b : Nat} {s : Bool}
    (hit : touches (Clique.witness i j) (Clique.row a b s) = true) : i = a ∧ j = b := by
  obtain ⟨l,hl,eq⟩ := touches_iff.mp hit
  simp only [Clique.row,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact (name_ne_witness a i j eq).elim
  · exact (name_ne_witness b i j eq).elim
  · exact SignatureImage.coordinate_inj eq.symm

private theorem witness_tautology (i j : Nat) (b : Bool) :
    SignedPropagationSubstitution.tautology ((Clique.row i j b).map
      (SignedPropagationSubstitution.rename (substitute (Clique.witness i j) (Clique.name i,true)))) = true := by
  apply List.any_eq_true.mpr
  refine ⟨(Clique.name i,b),?_,?_⟩
  · refine List.mem_map.mpr ⟨(Clique.name i,b),by simp [Clique.row],?_⟩
    simp [SignedPropagationSubstitution.rename,substitute,SignedPropagationSubstitution.signedValue,
      name_ne_witness]
  · apply List.contains_iff_mem.mpr
    change (Clique.name i,!b) ∈ _
    refine List.mem_map.mpr ⟨(Clique.witness i j,b),by simp [Clique.row],?_⟩
    simp [SignedPropagationSubstitution.rename,substitute,SignedPropagationSubstitution.signedValue]

private theorem checked_private {n i j : Nat} {f : CNF Nat}
    (incident : ∀ r ∈ f, touches (Clique.witness i j) r = true → r ∈ Clique.formula n) :
    checked f (Clique.witness i j) (Clique.name i,true) = true := by
  apply checked_iff.mpr
  intro r hr hit
  obtain ⟨a,_,b,_,_,s,rfl⟩ := Clique.row_cases (incident r hr hit)
  obtain ⟨rfl,rfl⟩ := witness_occurs hit
  exact witness_tautology _ _ s

theorem clique_witness_checked {n : Nat} {f : CNF Nat} (order : f.Perm (Clique.formula n))
    (i j : Nat) : checked f (Clique.witness i j) (Clique.name i,true) = true :=
  checked_private fun _ hr _ => order.mem_iff.mp hr

theorem sweep_clique {n : Nat} {f : CNF Nat} (order : f.Perm (Clique.formula n)) : sweep f = [] := by
  apply sweep_empty_of_cover
  intro r hr
  obtain ⟨i,_,j,_,_,b,rfl⟩ := Clique.row_cases (order.mem_iff.mp hr)
  refine ⟨(Clique.witness i j,b),by simp [Clique.row],(Clique.name i,true),?_,clique_witness_checked order i j⟩
  exact CNF.mem_vars.mpr ⟨Clique.row i j b,hr,b,by simp [Clique.row]⟩

theorem decideAfterSweep_clique (d : Nat) {n : Nat} {f : CNF Nat} (order : f.Perm (Clique.formula n)) :
    decideAfterSweep d f = some true := by
  rw [decideAfterSweep,sweep_clique order]
  rfl

theorem sweep_clique_append {n : Nat} (g : CNF Nat)
    (privateOff : ∀ i < n, ∀ j < n, i < j → Clique.witness i j ∉ g.vars) :
    (sweep (Clique.formula n ++ g)).Sublist g := by
  let f := Clique.formula n ++ g
  have gone (r : Clause Nat) (hr : r ∈ Clique.formula n) : r ∉ sweep f := by
    intro still
    obtain ⟨i,hi,j,hj,ordered,b,rfl⟩ := Clique.row_cases hr
    have inFull : Clique.row i j b ∈ f := List.mem_append_left _ hr
    have good : checked f (Clique.witness i j) (Clique.name i,true) = true := by
      apply checked_private (n := n)
      intro c hc h
      rcases List.mem_append.mp hc with fromClique | fromTail
      · exact fromClique
      · obtain ⟨⟨v,s⟩,literal,eq⟩ := touches_iff.mp h
        change v = Clique.witness i j at eq
        subst v
        exact (privateOff i hi j hj ordered (CNF.mem_vars.mpr ⟨c,fromTail,s,literal⟩)).elim
    have used : Clique.witness i j ∈ f.vars :=
      CNF.mem_vars.mpr ⟨_,inFull,b,by simp [Clique.row]⟩
    have target : Clique.name i ∈ f.vars :=
      CNF.mem_vars.mpr ⟨_,inFull,b,by simp [Clique.row]⟩
    exact sweep_eliminates used target good (CNF.mem_vars.mpr ⟨_,still,b,by simp [Clique.row]⟩)
  let outside (r : Clause Nat) : Bool := !(Clique.formula n).contains r
  have trim := (sweep_sublist f).filter outside
  have kept : (sweep f).filter outside = sweep f := List.filter_eq_self.mpr (by
    intro r hr
    have off : r ∉ Clique.formula n := fun old => gone r old hr
    simp [outside,off])
  have empty : (Clique.formula n).filter outside = [] := List.filter_eq_nil_iff.mpr (by
    intro r hr
    simp [outside,hr])
  rw [kept,show f = Clique.formula n ++ g from rfl,List.filter_append,empty,List.nil_append] at trim
  exact trim.trans List.filter_sublist

theorem fixes_degree_failure (d : Nat) :
    ∃ n ≥ 3, ∀ f : CNF Nat, f.Perm (Clique.formula n) →
      decideWithPolyBudget d f = none ∧ decideAfterSweep d f = some true := by
  obtain ⟨n,large,old⟩ := Clique.fixed_degree_fails d
  exact ⟨n,large,fun f order => ⟨old f order,decideAfterSweep_clique d order⟩⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.fixes_degree_failure
