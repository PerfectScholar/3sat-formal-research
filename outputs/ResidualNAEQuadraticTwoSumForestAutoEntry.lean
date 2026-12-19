import ResidualNAEQuadraticTwoSumForestDiscover
import ResidualNAEQuadraticTwoSumForestGraft
import ResidualNAEQuadraticTwoSumSparseEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)
open Sparse (Adjacency adjacency)

set_option maxHeartbeats 1350000

abbrev BuildState := List Key × Program

def parent (g : Adjacency) (p q : Key) (qs : List Key) : Key :=
  ((q::qs).find? (g p)).getD q

def extendCode (g : Adjacency) (s : BuildState) (p : Key) : BuildState :=
  (p::s.1,match s.1 with
  | [] => [some p]
  | q::qs => insertTokens p (parent g p q qs) s.2)

def build (g : Adjacency) (ps : List Key) : BuildState := ps.reverse.foldl (extendCode g) ([],[])

def synthesize (g : Adjacency) (ps : List Key) : Program := (build g ps).2

theorem build_cons (g : Adjacency) (p : Key) (ps : List Key) :
    build g (p::ps) = extendCode g (build g ps) p := by
  simp only [build,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem build_keys (g : Adjacency) (ps : List Key) : (build g ps).1 = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [build_cons]; simp only [extendCode,ih]

theorem build_length (g : Adjacency) (ps : List Key) : (build g ps).2.length ≤ 2*ps.length := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [build_cons]
    simp only [extendCode,build_keys]
    cases ps with
    | nil => change 1 ≤ 2; decide
    | cons q qs =>
      have size := insert_length p (parent g p q qs) (build g (q::qs)).2
      simp only [List.length_cons] at *
      omega

private theorem parent_mem (g : Adjacency) (p q : Key) (qs : List Key) : parent g p q qs ∈ q::qs := by
  unfold parent
  cases h : (q::qs).find? (g p) with
  | none => exact List.mem_cons_self
  | some a => exact List.mem_of_find?_eq_some h

private theorem parent_only {g : Adjacency} {p q : Key} {qs : List Key} (away : p ∉ q::qs)
    (limit : Tip g (q::qs) p) {u : Key} (hu : u ∈ q::qs) (ne : u ≠ parent g p q qs) : g p u = false := by
  unfold parent at ne
  cases h : (q::qs).find? (g p) with
  | none => exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h u hu)
  | some a =>
    rw [h] at ne
    change u ≠ a at ne
    apply Bool.eq_false_iff.mpr
    intro edge
    have ha : a ∈ q::qs := List.mem_of_find?_eq_some h
    have live (v : Key) (hv : v ∈ q::qs) (linked : g p v = true) : v ∈ neighbours g (q::qs) p :=
      mem_neighbours.mpr ⟨hv,fun eq => away (eq ▸ hv),linked⟩
    have x := live u hu edge
    have y := live a ha (List.find?_some h)
    unfold Tip at limit
    cases eq : neighbours g (q::qs) p with
    | nil => rw [eq] at x; cases x
    | cons v vs =>
      have zero : vs = [] := List.length_eq_zero_iff.mp (by rw [eq,List.length_cons] at limit; omega)
      subst vs
      rw [eq] at x y
      exact ne ((List.mem_singleton.mp x).trans (List.mem_singleton.mp y).symm)

theorem plan_program_keys (a : Plan) : a.program.filterMap id = a.keys := by
  induction a with
  | atom p => rfl
  | attach a b ha hb =>
    rw [Plan.program,List.filterMap_append,List.filterMap_append,ha,hb,Plan.keys]
    simp only [show ([none] : Program).filterMap id = [] from rfl,List.append_nil]

theorem synthesize_fits {es : List Coupling} {l : Layout} {ps order : List Key}
    (sym : RootDebit.symmetricBias es ps = true) (inSource : order ⊆ ps) (nd : order.Nodup)
    (steps : Peels (adjacency es l) order) (live : order ≠ []) :
    ∃ a : Plan, a.keys.Perm order ∧ Fits es l a ∧ a.program = synthesize (adjacency es l) order := by
  let g := adjacency es l
  induction order with
  | nil => exact (live rfl).elim
  | cons p order ih =>
    cases order with
    | nil => exact ⟨.atom p,.refl _,True.intro,rfl⟩
    | cons q qs =>
      obtain ⟨a,roster,fit,code⟩ := ih (fun u hu => inSource (List.mem_cons_of_mem _ hu))
        (List.nodup_cons.mp nd).2 steps.2 (by simp)
      let target := parent g p q qs
      have hit : target ∈ a.keys := roster.symm.subset (parent_mem g p q qs)
      have absent : p ∉ q::qs := (List.nodup_cons.mp nd).1
      have nos (u : Key) (hu : u ∈ a.keys) (ne : u ≠ target) : bias es p u = rate l p u := by
        have source := roster.subset hu
        exact Sparse.agrees_of_no_edge (fun eq => absent (eq ▸ source)) (parent_only absent steps.1 source ne)
      have other (u : Key) (hu : u ∈ a.keys) (ne : u ≠ target) : bias es u p = rate l u p := by
        have pIn : p ∈ ps := inSource List.mem_cons_self
        have uIn : u ∈ ps := inSource (List.mem_cons_of_mem _ (roster.subset hu))
        rw [ExceptionSet.bias_symm sym uIn pIn,Match.rate_symmetric l u p]
        exact nos u hu ne
      refine ⟨graft p target a,(graft_keys hit).trans (roster.cons p),
        graft_fits fit (roster.nodup_iff.mpr (List.nodup_cons.mp nd).2) hit nos other,?_⟩
      change (graft p target a).program = (build g (p::q::qs)).2
      rw [graft_code hit,code,build_cons]
      simp only [extendCode,build_keys,synthesize,target]
      rfl

def autoSolve (es : List Coupling) (ps : List Key) (t : Int) : Option Bool :=
  if ps.isEmpty then some (decide (0 ≤ t))
  else if RootDebit.symmetricBias es ps then
    (discover es ps).bind fun (l,order) =>
      let code := synthesize (adjacency es l) order
      solve es l (code.filterMap id) code t
  else none

private theorem build_for {es : List Coupling} {ps order : List Key} {l : Layout}
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (nonempty : ps ≠ [])
    (hit : discover es ps = some (l,order)) :
    ∃ a : Plan, a.keys.Perm ps ∧ Fits es l a ∧ a.program = synthesize (adjacency es l) order := by
  obtain ⟨perm,steps⟩ := discover_sound hit
  have live : order ≠ [] := fun eq => nonempty (List.nil_perm.mp (eq ▸ perm))
  obtain ⟨a,key,fit,code⟩ := synthesize_fits sym perm.subset (perm.nodup_iff.mpr nd) steps live
  exact ⟨a,key.trans perm,fit,code⟩

theorem auto_solve_exact {es : List Coupling} {ps : List Key} {t : Int} {answer : Bool}
    (nd : (endpoints ps).Nodup) (h : autoSolve es ps t = some answer) :
    answer = true ↔ ∃ x, defectEnergy es ps x ≤ t := by
  unfold autoSolve at h
  split at h
  next empty =>
    obtain rfl := List.isEmpty_iff.mp empty
    obtain rfl := Option.some.inj h
    simp [defectEnergy,pairs,tails]
  next alive =>
    have nonempty : ps ≠ [] := fun eq => alive (List.isEmpty_iff.mpr eq)
    split at h
    next sym =>
      cases seen : discover es ps with
      | none => simp [seen] at h
      | some c =>
        obtain ⟨l,order⟩ := c
        obtain ⟨a,perm,_,code⟩ := build_for sym (roster_nodup nd) nonempty seen
        simp only [seen,Option.bind_some,← code,plan_program_keys] at h
        have ends : (endpoints ps).Perm (endpoints a.keys) := perm.symm.flatMap (fun _ _ => List.Perm.refl _)
        have exact := solve_exact (ends.nodup_iff.mp nd) h
        simpa only [← RootDebit.defect_perm perm.symm sym] using exact
    next => cases h

theorem auto_solve_complete {es : List Coupling} {ps : List Key} {l : Layout} (t : Int)
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (fit : HasForest es ps l) :
    ∃ out, autoSolve es ps t = some out := by
  cases ps with
  | nil => exact ⟨_,rfl⟩
  | cons p ps =>
    obtain ⟨⟨l',order⟩,seen⟩ := discover_complete sym nd fit
    obtain ⟨a,_,fits,code⟩ := build_for sym nd (by simp) seen
    obtain ⟨r,ok⟩ := solve_complete fits t
    exact ⟨r,by
      simp only [autoSolve,List.isEmpty_cons,Bool.false_eq_true,ite_false,sym,ite_true,seen,Option.bind_some,
        ← code,plan_program_keys]
      exact ok⟩

def autoCheck (es : List Coupling) (ps : List Key) : Bool := autoSolve es ps (-1) == some false

def recognizeForest := recognizeWith autoCheck

theorem recognize_forest_exact {e q : Energy} (h : recognizeForest e = some q) : Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe x
  have no := (auto_solve_exact nd (beq_iff_eq.mp safe)).mpr
  by_contra bad
  exact Bool.false_ne_true (no ⟨x,by omega⟩)

def recognizeWithForest (e : Energy) : Option Energy :=
  (recognizeForest e).orElse (fun _ => Sparse.recognizeWithSparse e)

theorem recognize_with_forest_exact {e q : Energy} (h : recognizeWithForest e = some q) : Feasible q ↔ Feasible e := by
  cases first : recognizeForest e with
  | none => exact Sparse.recognize_with_sparse_exact (by simpa [recognizeWithForest,first] using h)
  | some t =>
    have same : t = q := by simpa [recognizeWithForest,first] using h
    exact same ▸ recognize_forest_exact first

#print axioms build_length
#print axioms synthesize_fits
#print axioms auto_solve_exact
#print axioms auto_solve_complete
#print axioms recognize_with_forest_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
