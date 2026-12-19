import ResidualPhaseNarrowAffineNative
import ResidualPhaseNarrowAffineTransport
import ResidualPhaseK33WidthBarrier

namespace CanonicalResidual.ProjectionWidth.NarrowAffine

open Cslib.Logic.PL Cslib.Complexity
open ProductParityInvariant (ValidClause)
open ProductSeeds (refutationKey refuteCNF basis initial)
open ProductZone (formula)
open SignedPropagationSubstitution (Substitution)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Key := ProductAlphabet.Key

def replaced : Clause Nat := [(0,true),(1,true),(2,true)]
def leftRow : Clause Nat := [(0,true),(9,true)]
def rightRow : Clause Nat := [(9,false),(1,true),(2,true)]

def splitCNF : CNF Nat := leftRow :: rightRow :: K33Parity.cnf.filter (· != replaced)

theorem split_width : ∀ r ∈ splitCNF, r.length ≤ 3 := by
  intro r h
  have audit : splitCNF.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp audit r h)

theorem recovers_replaced : replaced ∈ narrow splitCNF := by
  apply narrow_mem.mpr
  refine ⟨leftRow,by simp [splitCNF],rightRow,by simp [splitCNF],pairRows_mem.mpr ?_⟩
  exact ⟨by decide,(9,true),by decide,by decide,by decide +kernel⟩

private theorem old_rows_present : K33Parity.cnf ⊆ strengthen splitCNF := by
  intro r live
  by_cases changeRow : r = replaced
  · exact List.mem_append_right _ (changeRow ▸ recovers_replaced)
  · have keep : r ∈ K33Parity.cnf.filter (· != replaced) :=
      List.mem_filter.mpr ⟨live,by simp [changeRow]⟩
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ keep))

private theorem vertex_rows (g : K33Parity.Vertex) : AffineCertificate.rows g = K33Parity.rows g := by
  obtain ⟨x,y,z,b⟩ := g
  cases b <;> rfl

private theorem inconsistent_vertices :
    ¬ XORSAT.Satisfiable (K33Parity.vertices.map AffineCertificate.equation) := by
  rintro ⟨a,ha⟩
  apply K33Parity.unsatisfiable
  refine ⟨a,(CNF.eval_flatMap_eq_true_iff ..).mpr (fun g live => ?_)⟩
  rw [← vertex_rows g]
  exact (AffineCertificate.rows_equation a g).mpr (ha _ (List.mem_map_of_mem live))

theorem narrow_rejects : reject splitCNF = true := by
  apply AffineCertificate.reject_of_rows (gs := K33Parity.vertices) _ inconsistent_vertices
  intro g used r live
  rw [vertex_rows] at live
  exact old_rows_present (List.mem_flatMap.mpr ⟨g,used,live⟩)

theorem direct_affine_misses : AffineCertificate.reject splitCNF = false := by
  have audit : splitCNF.all (fun r => !AffineCertificate.eligible splitCNF r ||
      !(AffineCertificate.gateAt r).2.2.2) = true := by decide +kernel
  have model : (AffineCertificate.extract splitCNF).Holds (fun _ => false) := by
    intro e live
    obtain ⟨r,eligible,rfl⟩ := List.mem_map.mp live
    obtain ⟨source,passes⟩ := List.mem_filter.mp eligible
    have rhs : (AffineCertificate.gateAt r).2.2.2 = false := by
      simpa [passes] using List.all_eq_true.mp audit r source
    change (AffineCertificate.equation (AffineCertificate.gateAt r)).Holds (fun _ => false)
    rcases found : AffineCertificate.gateAt r with ⟨x,y,z,b⟩
    have even : b = false := by simpa only [found] using rhs
    subst b
    rfl
  simp [AffineCertificate.reject,(XORSAT.solve_eq_true_iff _).mpr ⟨_,model⟩]

def substitution : Substitution Nat := fun v => if v = 9 then (0,true) else (v,false)

private theorem mapped_source {r : Clause Nat} (h : r ∈ splitCNF) :
    ValidClause K33Parity.constraints (r.map (SignedPropagationSubstitution.rename substitution)) := by
  change r ∈ leftRow :: rightRow :: _ at h
  rcases List.mem_cons.mp h with rfl | h
  · change ValidClause K33Parity.constraints [(0,true),(0,false)]
    intro a _
    cases ha : a 0 <;> simp [Clause.eval_cons,Literal.eval,ha]
  rcases List.mem_cons.mp h with rfl | h
  · change ValidClause K33Parity.constraints replaced
    exact K33Parity.source_valid (by decide +kernel)
  have live := (List.mem_filter.mp h).1
  have audit : K33Parity.cnf.all (fun r => r.all fun l => l.1 != 9) = true := by decide +kernel
  have each := List.all_eq_true.mp audit r live
  have eq : r.map (SignedPropagationSubstitution.rename substitution) = r := by
    calc
      _ = r.map id := List.map_congr_left (fun l hl => by
        have name : l.1 ≠ 9 := by simpa using List.all_eq_true.mp each l hl
        simp [SignedPropagationSubstitution.rename,substitution,SignedPropagationSubstitution.signedValue,name])
      _ = r := List.map_id r
  rw [eq]
  exact K33Parity.source_valid live

def splitRoot : Key := refutationKey splitCNF
def splitKeys : List Key := basis [splitRoot]
def splitEvidence : ProductPlan.Table := initial [splitRoot] splitKeys

private def retained : Clause Nat := [(0,true),(1,false),(2,false)]

theorem split_trial_unknown : ProductPlan.trial splitRoot = none := by
  let q : SharedProduct.Check := (([],splitCNF),[])
  have pin : SharedProduct.pinned q = [] := rfl
  have noWhole : JointPivot.implies ([],[[]]) = false := by decide +kernel
  have kept : SharedProduct.shorten [] retained = [retained] := by decide +kernel
  have tooWide : ¬ SharedProduct.binary (SharedProduct.query q) = true := by
    intro check
    have live : retained ∈ SharedProduct.query q := by
      change retained ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) splitCNF
      rw [pin,List.nil_append]
      exact List.mem_flatMap.mpr ⟨retained,by decide +kernel,by simp [kept]⟩
    exact (show ¬ retained.length ≤ 2 from by decide)
      ((SharedProduct.binary_spec _).mp check retained live)
  change (if JointPivot.implies ([],[[]]) then some true else
    SharedProduct.decideBinary (SharedProduct.query q)) = none
  rw [ite_eq_right (by simp [noWhole]),SharedProduct.decideBinary,ite_eq_right tooWide]

private theorem split_initial_valid : ∀ q, (q,some true) ∈ splitEvidence →
    ValidClause K33Parity.constraints (q.2.map (SignedPropagationSubstitution.rename substitution)) := by
  intro q h
  change (q,some true) ∈ ProductPlan.solveKeys [splitRoot] ++ ProductSeeds.mark splitKeys at h
  rcases List.mem_append.mp h with direct | source
  · simp [ProductPlan.solveKeys,split_trial_unknown] at direct
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp source
    have same : p = q := congrArg Prod.fst eq
    subst p
    obtain ⟨active,row⟩ := ProductSeeds.mem_basis.mp hp
    obtain ⟨k,hk,eq⟩ := ProductAlphabet.mem_entries.mp active
    have uses : k = splitRoot := List.mem_singleton.mp hk
    subst k
    change q.2 ∈ formula q.1 at row
    rw [← eq] at row
    exact mapped_source row

theorem split_no_width_four (u : List Key) (wide : ∀ q ∈ u, q.2.length ≤ 4) :
    ¬ ProductAlphabet.Derives u splitEvidence splitRoot := by
  intro proof
  have valid := transported_valid K33Parity.constraints_closed substitution wide split_initial_valid splitRoot proof
  have contradiction : Clause.eval (fun _ => false) [] = true := valid _ (K33Parity.empty_good _)
  exact Bool.false_ne_true contradiction

private theorem split_pool_width : ∀ q ∈ ProductAlphabet.extend ([splitRoot] ++ splitKeys), q.2.length ≤ 4 := by
  have oldWidth : ∀ p ∈ [splitRoot] ++ splitKeys, p.2.length ≤ 4 := by
    intro p hp
    rcases List.mem_append.mp hp with active | raw
    · cases List.mem_singleton.mp active
      exact Nat.zero_le 4
    · obtain ⟨entry,word⟩ := ProductSeeds.mem_basis.mp raw
      obtain ⟨q,hq,eq⟩ := ProductAlphabet.mem_entries.mp entry
      have same : q = splitRoot := List.mem_singleton.mp hq
      subst q
      rw [← eq] at word
      exact (split_width _ word).trans (by decide)
  intro q hq
  have present : q ∈ ProductAlphabet.overflow ([splitRoot] ++ splitKeys) ++
      (ProductAlphabet.entries ([splitRoot] ++ splitKeys)).flatMap
        (ProductAlphabet.words ([splitRoot] ++ splitKeys)) := List.mem_dedup.mp hq
  rw [ProductAlphabet.overflow_eq_nil oldWidth,List.nil_append] at present
  obtain ⟨e,_,has⟩ := List.mem_flatMap.mp present
  obtain ⟨r,live,rfl⟩ := List.mem_map.mp
    (show q ∈ (ConsequenceClosure.shortWords (ProductAlphabet.alphabet ([splitRoot] ++ splitKeys) e) 4).map _ from has)
  exact (ConsequenceClosure.mem_shortWords.mp live).1

theorem split_product_unknown : refuteCNF splitCNF = none := by
  cases out : refuteCNF splitCNF with
  | none => rfl
  | some b =>
    cases b
    · have impossible : false = true := (ProductSeeds.refuteCNF_exact out).mpr (reject_sound narrow_rejects)
      cases impossible
    · exact (split_no_width_four _ split_pool_width ((ProductSeeds.refuteCNF_iff_derivation splitCNF).mp out)).elim

theorem strict_fixture :
    AffineCertificate.reject splitCNF = false ∧ refuteCNF splitCNF = none ∧
    refute splitCNF = some true ∧ ¬ splitCNF.Satisfiable := by
  exact ⟨direct_affine_misses,split_product_unknown,by simp [refute,narrow_rejects],reject_sound narrow_rejects⟩

end CanonicalResidual.ProjectionWidth.NarrowAffine

#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.direct_affine_misses
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.split_no_width_four
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.strict_fixture
