import ResidualBinaryBankScopedExchange
import ResidualBinaryBankScopedAffineDecision

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows)

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500

def pool (entries : List Entry) : CNF Nat := entries.map Prod.fst

def fresh (intf : Interface) (prior : CNF Nat) (queries : Feedback.State) : CNF Nat :=
  (queries.filter fun e => !prior.contains e.1.1 && refutes (intf,e.1.2 ++ prior)).map fun e => e.1.1

def extend (intf : Interface) (prior : CNF Nat) (queries : Feedback.State) : CNF Nat :=
  prior ++ fresh intf prior queries

def frame (shared : Shared) (ends : Nat × Nat) : CNF Nat :=
  extend (prepare (exteriorSystem shared.2 ends) (pool shared.1)) (Affine.frame shared.1 shared.2 ends)
    (Feedback.prepare shared.1 ends)

theorem pool_exact (f : CNF Nat) : pool (cache f) = tests f := by
  simp [pool,cache,List.map_map,Function.comp_def]

theorem frame_covers {p : Input} : Affine.frame (cache p.1) (AffineCertificate.extract p.1) p.2 ⊆ frame (book p.1) p.2 :=
  fun _ hr => List.mem_append_left _ hr

theorem frame_width (p : Input) : ∀ r ∈ frame (book p.1) p.2,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with old | added
  · exact Affine.frame_width p r old
  · obtain ⟨⟨⟨q,c⟩,on⟩,picked,eq⟩ := List.mem_map.mp added
    change q = r at eq
    subst r
    have key := List.mem_map_of_mem (f := Prod.fst) (List.mem_filter.mp picked).1
    exact (tests_exact.mp (Feedback.prepared_exact (p := p).mp key).1).1

theorem frame_sound {p : Input} {a : Nat → Bool} (outer : (outsideRows p).eval a = true) :
    (frame (book p.1) p.2).eval a = true := by
  let prior := Affine.frame (cache p.1) (AffineCertificate.extract p.1) p.2
  let intf := prepare (exteriorSystem (AffineCertificate.extract p.1) p.2) (pool (cache p.1))
  have known : prior.eval a = true := Affine.frame_sound outer
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with old | added
  · exact (CNF.eval_eq_true_iff ..).mp known r old
  · obtain ⟨⟨⟨q,c⟩,on⟩,picked,eq⟩ := List.mem_map.mp added
    change q = r at eq
    subst r
    obtain ⟨source,passed⟩ := List.mem_filter.mp picked
    change (!prior.contains q && refutes (intf,c ++ prior)) = true at passed
    have key := List.mem_map_of_mem (f := Prod.fst) source
    have body := (Feedback.prepared_exact (p := p).mp key).2
    change c = directCore q p ++ Feedback.denialPins q at body
    subst c
    have thin := Feedback.conditioned_width p q (Affine.frame_width p)
    have short : ∀ r ∈ intf.2,r.length ≤ 2 := by
      intro r hr
      change r ∈ pool (cache p.1) at hr
      rw [pool_exact] at hr
      exact (tests_exact.mp hr).1
    have covers : Covered intf := prepare_covered (exteriorSystem (AffineCertificate.extract p.1) p.2) (pool (cache p.1))
    have no := refutes_sound (p := (intf,_)) covers thin short (Bool.and_eq_true_iff.mp passed).2
    cases value : q.eval a
    · apply (no ⟨a,(prepare_holds ..).mpr (exteriorSystem_holds outer),?_⟩).elim
      simp only [CNF.eval_append,Bool.and_eq_true]
      exact ⟨⟨directCore_model value outer,(Feedback.denialPins_exact q a).mpr value⟩,known⟩
    · rfl

theorem frame_learns {p : Input} {q : Clause Nat} (tested : q ∈ tests p.1)
    (found : refutes (prepare (exteriorSystem (AffineCertificate.extract p.1) p.2) (pool (cache p.1)),
      (directCore q p ++ Feedback.denialPins q) ++ Affine.frame (cache p.1) (AffineCertificate.extract p.1) p.2) = true) :
    q ∈ frame (book p.1) p.2 := by
  let prior := Affine.frame (cache p.1) (AffineCertificate.extract p.1) p.2
  by_cases old : q ∈ prior
  · exact frame_covers old
  · apply List.mem_append_right
    have source : (q,directCore q p ++ Feedback.denialPins q) ∈
        (Feedback.prepare (cache p.1) p.2).map Prod.fst := Feedback.prepared_exact.mpr ⟨tested,rfl⟩
    obtain ⟨⟨key,on⟩,seen,eq⟩ := List.mem_map.mp source
    change key = (q,directCore q p ++ Feedback.denialPins q) at eq
    subst key
    have absent : prior.contains q = false := Bool.eq_false_iff.mpr fun yes => old (List.contains_iff_mem.mp yes)
    refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨seen,?_⟩,rfl⟩
    change (!prior.contains q && _) = true
    simp only [absent,Bool.not_false,Bool.true_and]
    exact found

def banks (shared : Shared) (p : Input) : Banks := TernaryTriples.withFrame (frame shared p.2) p

abbrev ownBanks (p : Input) := banks (book p.1) p

theorem ownBanks_size (p : Input) : (ownBanks p).length ≤ 4 := by
  simp [ownBanks,banks,TernaryTriples.withFrame,JointPivot.pool]

theorem ownBanks_width {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    ∀ g ∈ ownBanks p,∀ r ∈ g,r.length ≤ 2 := by
  intro g used r row
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  exact (List.mem_append.mp row).elim (frame_width p r) (localBank_width wide hb r)

def projectWith (shared : Shared) (p : Input) : Option (CNF Nat) := (summary (banks shared p)).map (finish p)

def decideWith (shared : Shared) (p : Input) : Option Bool := (projectWith shared p).bind TwoTerminal.finishBinary

theorem projection_exact {p : Input} {out : CNF Nat}
    (wide : ∀ r ∈ p.1,r.length ≤ 3) (hit : projectWith (book p.1) p = some out) (a : Nat → Bool) :
    out.eval a = true ↔ (PairProjection.project p).eval a = true := by
  obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size p) (ownBanks_width wide) chosen
  rw [finish_exact thin a,meaning a,ownBanks,banks,TernaryTriples.withFrame_model,PairProjection.project,
    CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨⟨_,localModel⟩,outer⟩ => ⟨outer,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨⟨frame_sound outer,localModel⟩,outer⟩⟩

theorem decideWith_sound {p : Input} {b : Bool} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : decideWith (book p.1) p = some b) : b = true ↔ p.1.Satisfiable := by
  obtain ⟨out,projected,chosen⟩ := Option.bind_eq_some_iff.mp hit
  exact (TwoTerminal.finishBinary_sound chosen).trans
    ((exists_congr (projection_exact wide projected)).trans (PairProjection.project_sat p))

def scan (f : CNF Nat) (shared : Shared) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? fun ends => decideWith shared (f,ends)

theorem scan_sound {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {b : Bool}
    (hit : scan f (book f) = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,answer,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact decideWith_sound wide answer

theorem scan_reaches {f : CNF Nat} {ends : Nat × Nat} {b : Bool} (wide : ∀ r ∈ f,r.length ≤ 3)
    (present : ends ∈ PairUniversalErase.pairs f) (hit : decideWith (book f) (f,ends) = some b) :
    scan f (book f) = some b := by
  cases actual : scan f (book f) with
  | none =>
    unfold scan at actual
    have absent := List.findSome?_eq_none_iff.mp actual ends present
    rw [hit] at absent
    contradiction
  | some c => exact congrArg some (Bool.eq_iff_iff.mpr ((scan_sound wide actual).trans (decideWith_sound wide hit).symm))

def probe (f : CNF Nat) : Option Bool := if EUThreeSAT.syntaxCheck f then scan f (book f) else none

def solve (f : CNF Nat) : Option Bool := (Affine.solve f).orElse fun _ => probe f

theorem probe_sound {f : CNF Nat} {b : Bool} (hit : probe f = some b) : b = true ↔ f.Satisfiable := by
  unfold probe at hit
  split at hit
  · next shape => exact scan_sound (fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp shape r hr).1.le) hit
  · contradiction

theorem solve_sound {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Affine.solve f with
  | none => exact probe_sound (by simpa [solve,prior] using hit)
  | some _ => exact Affine.solve_sound (by simpa [solve,prior] using hit)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : Affine.solve f = some b) : solve f = some b := by
  simp [solve,old]

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
