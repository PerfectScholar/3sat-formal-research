import ResidualMaskRupChunks

/-! RUP verification needs only the retained nodes and their actual parents. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.SparseRup

open MaskRup

abbrev Entry := Nat × List Nat

def conclusions (proof : List Entry) : List Nat := proof.map Prod.fst

def parents (proof : List Entry) : List Nat := proof.flatMap Prod.snd

def checkEntry (db : Database) (start : Nat) (available : List Nat) (entry : Entry) : Bool :=
  ((start ≤ entry.1) && (entry.2.all fun id => (id < start) || available.contains id)) &&
    checkStep db entry.1 entry.2

def check (db : Database) (start : Nat) (proof : List Entry) : Bool :=
  let available := conclusions proof
  proof.all (checkEntry db start available)

theorem check_sound {db : Database} {start : Nat} {proof : List Entry} {a : Nat → Bool}
    (passes : check db start proof = true)
    (imported : ∀ j < start, j ∈ parents proof → Holds a (db j)) :
    ∀ j ∈ conclusions proof, Holds a (db j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro selected
    obtain ⟨entry,inProof,asIndex⟩ := List.mem_map.mp selected
    obtain ⟨id,hints⟩ := entry
    change id = j at asIndex
    subst id
    have accepted : checkEntry db start (conclusions proof) (j,hints) = true :=
      List.all_eq_true.mp passes _ inProof
    obtain ⟨support,replay⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨_,covers⟩ := Bool.and_eq_true_iff.mp support
    obtain ⟨order,rup⟩ := Bool.and_eq_true_iff.mp replay
    apply MaskRup.sound rup
    intro r used
    obtain ⟨k,inHints,rfl⟩ := List.mem_map.mp used
    have choice := List.all_eq_true.mp covers _ inHints
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at choice
    rcases choice with early | resolved
    · exact imported k early (List.mem_flatMap.mpr ⟨(j,hints),inProof,inHints⟩)
    · exact ih k (of_decide_eq_true (List.all_eq_true.mp order _ inHints)) resolved

theorem unsat_of_sparse_check {input : Std.Sat.CNF Nat} {db : Database} {proof : List Entry} {last : Nat}
    (basis : ∀ j (h : j < input.clauses.size), j ∈ parents proof → db j = ofRow input.clauses[j].literals)
    (passes : check db input.clauses.size proof = true)
    (concluded : last ∈ conclusions proof) (empty : db last = zero) : input.Unsat := by
  apply Std.Sat.CNF.unsat_iff_not_sat.mpr
  intro a accepted
  have imported (j : Nat) (h : j < input.clauses.size) (used : j ∈ parents proof) : Holds a (db j) := by
    rw [basis j h used,holds_ofRow,KernelRup.holds_literals_iff]
    exact (Std.Sat.CNF.sat_iff_all_mem_sat.mp accepted) _ (Std.Sat.CNF.Internal.mem_iff.mpr (Array.getElem_mem h))
  obtain ⟨l,seen,_⟩ := check_sound passes imported last concluded
  rw [empty] at seen
  exact not_contains_zero l seen

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.SparseRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.SparseRup.unsat_of_sparse_check
