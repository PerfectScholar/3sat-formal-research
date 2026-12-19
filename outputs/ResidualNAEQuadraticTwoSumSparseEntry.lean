import ResidualNAEQuadraticTwoSumSparseOrder

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

open RootDebit (symmetricBias)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

def solve (es : List Coupling) (ps : List Key) (t : Int) : Option Bool :=
  if symmetricBias es ps then
    (discover 2 es ps).bind fun l => Cycle.decidePlan es l (order (adjacency es l) ps) t
  else none

theorem solve_exact {es : List Coupling} {ps : List Key} {t : Int} {out : Bool}
    (nd : (endpoints ps).Nodup) (h : solve es ps t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold solve at h
  split at h
  next sym =>
    cases seen : discover 2 es ps with
    | none => simp [seen] at h
    | some l =>
      simp only [seen,Option.bind_some] at h
      have deg := discover_sound seen
      have original := roster_nodup nd
      have perm := (order_perm (adjacency_symmetric sym) (adjacency_degree deg) original).symm
      have cov : (endpoints ps).Perm (endpoints (order (adjacency es l) ps).flatten) :=
        perm.flatMap (fun _ _ => List.Perm.refl _)
      have exact := Cycle.decide_plan_exact (cov.nodup_iff.mp nd) h
      simpa only [← RootDebit.defect_perm perm sym] using exact
  next => cases h

theorem solve_complete {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (ok : BoundedDegree 2 es ps l) (t : Int) :
    ∃ out, solve es ps t = some out := by
  obtain ⟨target,hit⟩ := discover_complete nd ok
  have fits := order_checked sym nd (discover_sound hit)
  exact ⟨Cycle.reaches es target (order (adjacency es target) ps) t,by
    simp [solve,hit,sym,Cycle.decidePlan,fits]⟩

def check (es : List Coupling) (ps : List Key) : Bool := solve es ps (-1) == some false

def recognizeSparse := recognizeWith check

theorem recognize_sparse_exact {e q : Energy} (h : recognizeSparse e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  have none := (solve_exact nd (beq_iff_eq.mp safe)).mpr
  by_contra bad
  exact Bool.false_ne_true (none ⟨a,by omega⟩)

def recognizeWithSparse (e : Energy) : Option Energy :=
  (recognizeSparse e).orElse (fun _ => Match.recognizeWithMatching e)

theorem recognize_with_sparse_exact {e q : Energy} (h : recognizeWithSparse e = some q) :
    Feasible q ↔ Feasible e := by
  cases first : recognizeSparse e with
  | none =>
    exact Match.recognize_with_matching_exact (by simpa [recognizeWithSparse,first] using h)
  | some t =>
    have eq : t = q := by simpa [recognizeWithSparse,first] using h
    exact eq ▸ recognize_sparse_exact first

#print axioms solve_exact
#print axioms solve_complete
#print axioms recognize_sparse_exact
#print axioms recognize_with_sparse_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
