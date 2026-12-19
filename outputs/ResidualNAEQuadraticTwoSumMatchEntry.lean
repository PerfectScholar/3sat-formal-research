import ResidualNAEQuadraticTwoSumMatchRates

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open RootDebit (symmetricBias)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

def solve (es : List Coupling) (ps : List Key) (t : Int) : Option Bool :=
  if symmetricBias es ps then
    (discover es ps).map (fun l => reaches es l (blocks es ps l) t)
  else none

theorem solve_exact {es : List Coupling} {ps : List Key} {t : Int} {out : Bool}
    (nd : (endpoints ps).Nodup) (h : solve es ps t = some out) :
    out = true ↔ ∃ a, defectEnergy es ps a ≤ t := by
  unfold solve at h
  split at h
  next sym =>
    cases seen : discover es ps with
    | none => simp [seen] at h
    | some l =>
      simp only [seen,Option.map_some,Option.some.injEq] at h
      subst out
      have original := roster_nodup nd
      have legal := discover_sound original seen
      have perm := blocks_perm sym original legal
      have cov : (endpoints ps).Perm (endpoints (vertices (blocks es ps l))) :=
        perm.flatMap (fun _ _ => List.Perm.refl _)
      have reached := reaches_exact (cov.nodup_iff.mp nd) (blocks_separated sym original legal) t
      simpa only [← RootDebit.defect_perm perm sym] using reached
  next => cases h

theorem solve_complete {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup) (ok : DegreeOne es ps l) (t : Int) :
    ∃ out, solve es ps t = some out := by
  obtain ⟨plan,found⟩ := discover_complete sym nd ok
  exact ⟨reaches es plan (blocks es ps plan) t,by simp [solve,sym,found]⟩

def check (es : List Coupling) (ps : List Key) : Bool := solve es ps (-1) == some false

def recognizeMatching := recognizeWith check

theorem recognize_matching_exact {e q : Energy} (h : recognizeMatching e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  have none := (solve_exact nd (beq_iff_eq.mp safe)).mpr
  by_contra bad
  exact Bool.false_ne_true (none ⟨a,by omega⟩)

def recognizeWithMatching (e : Energy) : Option Energy :=
  (recognizeMatching e).orElse (fun _ => ExceptionSet.Joint.Uniform.recognizeUniform e)

theorem recognize_with_matching_exact {e q : Energy} (h : recognizeWithMatching e = some q) :
    Feasible q ↔ Feasible e := by
  cases first : recognizeMatching e with
  | none =>
    exact ExceptionSet.Joint.Uniform.recognize_uniform_exact (by simpa [recognizeWithMatching,first] using h)
  | some t =>
    have eq : t = q := by simpa [recognizeWithMatching,first] using h
    exact eq ▸ recognize_matching_exact first

#print axioms solve_exact
#print axioms solve_complete
#print axioms recognize_matching_exact
#print axioms recognize_with_matching_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
