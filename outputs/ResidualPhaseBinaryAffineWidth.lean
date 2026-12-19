import ResidualPhaseBinaryAffineFixture

namespace CanonicalResidual.ProjectionWidth.BinaryAffine

open Cslib.Logic.PL
open ProductParityInvariant (ValidClause)
open ProductSeeds (refutationKey refuteCNF basis initial)
open ProductZone (formula)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def retained : Clause Nat := [(0,true),(1,false),(2,false)]

theorem trial_unknown_of_retained {f : CNF Nat} (present : retained ∈ f) :
    ProductPlan.trial (refutationKey f) = none := by
  let q : SharedProduct.Check := (([],f),[])
  have pin : SharedProduct.pinned q = [] := rfl
  have noWhole : JointPivot.implies ([],[[]]) = false := by decide +kernel
  have kept : SharedProduct.shorten [] retained = [retained] := by decide +kernel
  have tooWide : ¬ SharedProduct.binary (SharedProduct.query q) = true := by
    intro check
    have live : retained ∈ SharedProduct.query q := by
      change retained ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) f
      rw [pin,List.nil_append]
      exact List.mem_flatMap.mpr ⟨retained,present,by simp [kept]⟩
    exact (show ¬ retained.length ≤ 2 from by decide)
      ((SharedProduct.binary_spec _).mp check retained live)
  change (if JointPivot.implies ([],[[]]) then some true else
    SharedProduct.decideBinary (SharedProduct.query q)) = none
  rw [ite_eq_right (by simp [noWhole]),SharedProduct.decideBinary,ite_eq_right tooWide]

private theorem extended_width {qs : List ProductAlphabet.Key} (oldWidth : ∀ p ∈ qs, p.2.length ≤ 4) :
    ∀ q ∈ ProductAlphabet.extend qs, q.2.length ≤ 4 := by
  intro q hq
  have present : q ∈ ProductAlphabet.overflow qs ++ (ProductAlphabet.entries qs).flatMap
      (ProductAlphabet.words qs) := List.mem_dedup.mp hq
  rw [ProductAlphabet.overflow_eq_nil oldWidth,List.nil_append] at present
  obtain ⟨e,_,live⟩ := List.mem_flatMap.mp present
  obtain ⟨r,offered,rfl⟩ := List.mem_map.mp
    (show q ∈ (ConsequenceClosure.shortWords (ProductAlphabet.alphabet qs e) 4).map _ from live)
  exact (ConsequenceClosure.mem_shortWords.mp offered).1

theorem width_refuter_misses {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 4)
    (present : retained ∈ f) (unsat : ¬ f.Satisfiable) (s : SignedPropagationSubstitution.Substitution Nat)
    (valid : ∀ r ∈ f, ValidClause K33Parity.constraints (r.map (SignedPropagationSubstitution.rename s))) :
    refuteCNF f = none := by
  let root := refutationKey f
  let bs := basis [root]
  have source {p : ProductAlphabet.Key} (raw : p ∈ bs) : p.2 ∈ f := by
    obtain ⟨entry,word⟩ := ProductSeeds.mem_basis.mp raw
    obtain ⟨q,hq,eq⟩ := ProductAlphabet.mem_entries.mp entry
    have same : q = root := List.mem_singleton.mp hq
    subst q
    rw [← eq] at word
    exact word
  have table : ∀ p, (p,some true) ∈ initial [root] bs →
      ValidClause K33Parity.constraints (p.2.map (SignedPropagationSubstitution.rename s)) := by
    intro p hp
    change (p,some true) ∈ ProductPlan.solveKeys [root] ++ ProductSeeds.mark bs at hp
    rcases List.mem_append.mp hp with direct | basisRow
    · have miss : ProductPlan.trial root = none := trial_unknown_of_retained present
      simp [ProductPlan.solveKeys,miss] at direct
    · obtain ⟨q,inBasis,eq⟩ := List.mem_map.mp basisRow
      have same : q = p := congrArg Prod.fst eq
      subst q
      exact valid _ (source inBasis)
  have poolWidth : ∀ p ∈ ProductAlphabet.extend ([root] ++ bs), p.2.length ≤ 4 := by
    apply extended_width
    intro p hp
    rcases List.mem_append.mp hp with active | raw
    · cases List.mem_singleton.mp active
      exact Nat.zero_le 4
    · exact wide _ (source raw)
  cases out : refuteCNF f with
  | none => rfl
  | some result =>
    cases result
    · have impossible : false = true := (ProductSeeds.refuteCNF_exact out).mpr unsat
      cases impossible
    · have proof := (ProductSeeds.refuteCNF_iff_derivation f).mp out
      have property := NarrowAffine.transported_valid K33Parity.constraints_closed s poolWidth table root proof
      have impossible : Clause.eval (fun _ => false) [] = true := property _ (K33Parity.empty_good _)
      exact (Bool.false_ne_true impossible).elim

private def collapse : SignedPropagationSubstitution.Substitution Nat :=
  fun v => if v = 9 ∨ v = 10 ∨ v = 11 then (0,true) else (v,false)

private theorem mapped_valid {r : Clause Nat} (live : r ∈ twoHops) :
    ValidClause K33Parity.constraints (r.map (SignedPropagationSubstitution.rename collapse)) := by
  have tautology : ValidClause K33Parity.constraints [(0,true),(0,false)] := by
    intro a _
    cases ha : a 0 <;> simp [Clause.eval_cons,Literal.eval,ha]
  change r ∈ beginRow 9 :: finalRow 9 [10,11] ::
    [(9,false),(10,true)] :: [(10,false),(11,true)] :: _ at live
  rcases List.mem_cons.mp live with rfl | tail
  · exact tautology
  rcases List.mem_cons.mp tail with rfl | tail
  · exact K33Parity.source_valid (r := NarrowAffine.replaced) (by decide +kernel)
  rcases List.mem_cons.mp tail with rfl | tail
  · exact tautology
  rcases List.mem_cons.mp tail with rfl | tail
  · exact tautology
  have source := (List.mem_filter.mp tail).1
  have audit : K33Parity.cnf.all (fun q => q.all fun l => decide (l.1 < 9)) = true := by decide +kernel
  have each := List.all_eq_true.mp audit _ source
  have identity : r.map (SignedPropagationSubstitution.rename collapse) = r := by
    calc
      _ = r.map id := List.map_congr_left (fun l hl => by
        have small := of_decide_eq_true (List.all_eq_true.mp each l hl)
        have n9 : l.1 ≠ 9 := by omega
        have n10 : l.1 ≠ 10 := by omega
        have n11 : l.1 ≠ 11 := by omega
        simp [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue,collapse,n9,n10,n11])
      _ = r := List.map_id r
  rw [identity]
  exact K33Parity.source_valid source

theorem previous_refuter_unknown : NarrowAffine.refute twoHops = none := by
  have width := obscured_width 9 [10,11]
  have prior : refuteCNF twoHops = none := width_refuter_misses
    (fun r hr => (width r hr).trans (by decide)) (by decide +kernel)
    (reject_sound (rejects_after_any_length 9 [10,11])) collapse (fun _ hr => mapped_valid hr)
  simp [NarrowAffine.refute,one_round_misses,prior]

theorem strict_fixture : NarrowAffine.refute twoHops = none ∧ refute twoHops = some true :=
  ⟨previous_refuter_unknown,strict_affine_fixture.2⟩

end CanonicalResidual.ProjectionWidth.BinaryAffine

#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.width_refuter_misses
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.strict_fixture
