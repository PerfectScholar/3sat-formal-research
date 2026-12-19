import ResidualPhaseK33Parity

namespace CanonicalResidual.ProjectionWidth.K33Parity

open Cslib.Logic.PL
open ProductParityInvariant (ValidClause all_derivations_valid)
open ProductSeeds (refutationKey refuteCNF basis initial)
open ProductZone (formula)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev Key := ProductParityInvariant.Key

def root : Key := refutationKey cnf
def baseKeys : List Key := basis [root]
def evidence : ProductPlan.Table := initial [root] baseKeys

private def firstRow : Clause Nat := [(0,true),(1,true),(2,true)]

private theorem implication_fails {c r : CNF Nat} (width : ∀ q ∈ c,q.length ≤ 2)
    (a : Nat → Bool) (ha : c.eval a = true) (bad : r.eval a = false) :
    JointPivot.implies (c,r) = false :=
  Bool.eq_false_iff.mpr (fun yes =>
    Bool.false_ne_true (bad.symm.trans ((JointPivot.implies_spec c r width).mp yes a ha)))

theorem direct_unknown : ProductPlan.trial root = none := by
  let q : SharedProduct.Check := (([],cnf),[])
  have pin : SharedProduct.pinned q = [] := rfl
  have noneImplied : JointPivot.implies ([],[[]]) = false :=
    implication_fails (by simp) (fun _ => false) (by decide +kernel) (by decide +kernel)
  have noWhole : JointPivot.implies ([],[firstRow]) = false :=
    implication_fails (by simp) (fun _ => false) (by decide +kernel) (by decide +kernel)
  have noCut (l : Literal Nat) (hl : l ∈ firstRow) : SharedProduct.cut [] firstRow l = false := by
    have binary : ∀ t ∈ ([] : CNF Nat) ++ [[l]], t.length ≤ 2 := by
      intro t ht
      cases List.mem_singleton.mp ht
      exact (show (1 : Nat) ≤ 2 by decide)
    apply implication_fails binary (· == l.1)
    all_goals
      simp only [firstRow,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide +kernel
  have noFind : firstRow.find? (SharedProduct.cut [] firstRow) = none :=
    List.find?_eq_none.mpr (fun l hl => by simp [noCut l hl])
  have kept : SharedProduct.shorten [] firstRow = [firstRow] := by
    rw [SharedProduct.shorten,ite_eq_right (by simp [noWhole]),noFind]
    rfl
  have tooWide : ¬ SharedProduct.binary (SharedProduct.query q) = true := by
    intro check
    have live : firstRow ∈ SharedProduct.query q := by
      change firstRow ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) cnf
      rw [pin,List.nil_append]
      exact List.mem_flatMap.mpr ⟨firstRow,by decide +kernel,by simp [kept]⟩
    exact (show ¬ firstRow.length ≤ 2 from by decide)
      ((SharedProduct.binary_spec _).mp check firstRow live)
  change (if JointPivot.implies ([],[[]]) then some true else
    SharedProduct.decideBinary (SharedProduct.query q)) = none
  rw [ite_eq_right (by simp [noneImplied]),SharedProduct.decideBinary,ite_eq_right tooWide]

theorem initial_valid : ∀ q, (q,some true) ∈ evidence → ValidClause constraints q.2 := by
  intro q h
  change (q,some true) ∈ ProductPlan.solveKeys [root] ++ ProductSeeds.mark baseKeys at h
  rcases List.mem_append.mp h with direct | source
  · simp [ProductPlan.solveKeys,direct_unknown] at direct
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp source
    have same : p = q := congrArg Prod.fst eq
    subst p
    obtain ⟨active,row⟩ := ProductSeeds.mem_basis.mp hp
    obtain ⟨k,hk,eq⟩ := ProductAlphabet.mem_entries.mp active
    have uses : k = root := List.mem_singleton.mp hk
    subst k
    change q.2 ∈ formula q.1 at row
    rw [← eq] at row
    exact source_valid row

theorem no_width_four_derivation (u : List Key) (wide : ∀ q ∈ u, q.2.length ≤ 4) :
    ¬ ProductAlphabet.Derives u evidence root := by
  intro proof
  have valid := all_derivations_valid constraints_closed wide initial_valid root proof
  have contradicts : Clause.eval (fun _ => false) [] = true := valid _ (empty_good _)
  exact Bool.false_ne_true contradicts

private theorem extend_width {qs : List Key} (oldWidth : ∀ p ∈ qs, p.2.length ≤ 4) :
    ∀ q ∈ ProductAlphabet.extend qs, q.2.length ≤ 4 := by
  intro q hq
  have present : q ∈ ProductAlphabet.overflow qs ++ (ProductAlphabet.entries qs).flatMap
      (ProductAlphabet.words qs) := List.mem_dedup.mp hq
  rw [ProductAlphabet.overflow_eq_nil oldWidth,List.nil_append] at present
  obtain ⟨e,_,has⟩ := List.mem_flatMap.mp present
  obtain ⟨r,live,rfl⟩ := List.mem_map.mp
    (show q ∈ (ConsequenceClosure.shortWords (ProductAlphabet.alphabet qs e) 4).map _ from has)
  exact (ConsequenceClosure.mem_shortWords.mp live).1

private theorem original_pool_width : ∀ q ∈ ProductAlphabet.extend ([root] ++ baseKeys), q.2.length ≤ 4 := by
  apply extend_width
  intro p hp
  rcases List.mem_append.mp hp with active | raw
  · cases List.mem_singleton.mp active
    exact Nat.zero_le 4
  · have word := (ProductSeeds.mem_basis.mp raw).2
    obtain ⟨q,hq,eq⟩ := ProductAlphabet.mem_entries.mp (ProductSeeds.mem_basis.mp raw).1
    have same : q = root := List.mem_singleton.mp hq
    subst q
    rw [← eq] at word
    exact (width_three _ word).le.trans (by decide)

theorem refuter_unknown : refuteCNF cnf = none := by
  cases out : refuteCNF cnf with
  | none => rfl
  | some b =>
    cases b
    · have impossible : false = true := (ProductSeeds.refuteCNF_exact out).mpr unsatisfiable
      cases impossible
    · exact (no_width_four_derivation _ original_pool_width ((ProductSeeds.refuteCNF_iff_derivation cnf).mp out)).elim

theorem unsatisfiable_3cnf_stops_at_width_four :
    (∀ r ∈ cnf, r.length = 3) ∧ ¬ cnf.Satisfiable ∧ refuteCNF cnf = none :=
  ⟨width_three,unsatisfiable,refuter_unknown⟩

end CanonicalResidual.ProjectionWidth.K33Parity

#print axioms CanonicalResidual.ProjectionWidth.K33Parity.direct_unknown
#print axioms CanonicalResidual.ProjectionWidth.K33Parity.no_width_four_derivation
#print axioms CanonicalResidual.ProjectionWidth.K33Parity.unsatisfiable_3cnf_stops_at_width_four
