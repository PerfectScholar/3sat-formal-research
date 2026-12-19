import ResidualAffineCoverClosureSolve

/-! Use the affine envelope of two denials as a trial guard.
All denials participate in proving whether the guard is impossible. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverEnvelope (envelope envelope_contains envelope_least blockNeg blockNeg_sound)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 12500
set_option maxHeartbeats 5700000

abbrev Pair := Equations × Equations

def pairs (ds : Denials) : List Pair :=
  ds.flatMap fun d => ds.map fun e => (d,e)

def guard (base : Equations) (p : Pair) : Equations :=
  envelope (base,[p.1,p.2])

def impossible (q : Query) (h : Equations) : Bool :=
  !XORSAT.solve (AffineCoverClosure.close (h ++ q.1,q.2)).1

def exclude (q : Query) (h : Equations) : Equations :=
  let neg := blockNeg q.1 h
  if neg.isEmpty then [] else if impossible q h then neg else []

def offer (q : Query) (p : Pair) : Equations := exclude q (guard q.1 p)

def learn (q : Query) : Equations := (pairs q.2).flatMap (offer q)

def strengthen (q : Query) : Query := (learn q ++ q.1,q.2)

theorem mem_pairs (ds : Denials) (p : Pair) :
    p ∈ pairs ds ↔ p.1 ∈ ds ∧ p.2 ∈ ds := by
  simp only [pairs,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨d,hd,e,he,eq⟩
    cases eq
    exact ⟨hd,he⟩
  · rintro ⟨hd,he⟩
    exact ⟨p.1,hd,p.2,he,Prod.eta _⟩

theorem guard_holds (base : Equations) (p : Pair) (a : Assignment)
    (on : base.Holds a) (hit : p.1.Holds a ∨ p.2.Holds a) :
    (guard base p).Holds a := by
  apply envelope_contains
  refine ⟨on,?_⟩
  rcases hit with hd | he
  · exact ⟨p.1,by simp,hd⟩
  · exact ⟨p.2,by simp,he⟩

theorem guard_least (base : Equations) (p : Pair) (f : Equations)
    (covers : ∀ a : Assignment,base.Holds a → p.1.Holds a ∨ p.2.Holds a → f.Holds a)
    (a : Assignment) (on : (guard base p).Holds a) : f.Holds a := by
  apply envelope_least (q := (base,[p.1,p.2])) ?_ a on
  rintro b ⟨bbase,d,used,hit⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact covers b bbase (Or.inl hit)
  · exact covers b bbase (Or.inr hit)

theorem impossible_sound {q : Query} {h : Equations} (hit : impossible q h = true)
    {a : Assignment} (ha : AffineCoverClosure.Holds q a) : ¬ h.Holds a := by
  intro on
  have inside : AffineCoverClosure.Holds (h ++ q.1,q.2) a :=
    ⟨(holds_append ..).mpr ⟨on,ha.1⟩,ha.2⟩
  have live := (AffineCoverClosure.close_exact _ _).mpr inside
  have trueBoard := (XORSAT.solve_eq_true_iff _).mpr ⟨a,live.1⟩
  simp [impossible,trueBoard] at hit

theorem exclude_sound (q : Query) (h : Equations) (a : Assignment)
    (on : AffineCoverClosure.Holds q a) : (exclude q h).Holds a := by
  by_cases hit : impossible q h = true
  · have follows := blockNeg_sound on.1 (impossible_sound hit on)
    by_cases empty : (blockNeg q.1 h).isEmpty = true
    · simp [exclude,empty,AffineSystem.Holds]
    · simpa [exclude,empty,hit] using follows
  · simp [exclude,hit,AffineSystem.Holds]

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (strengthen q) a ↔ AffineCoverClosure.Holds q a := by
  change (learn q ++ q.1).Holds a ∧ (∀ d ∈ q.2,¬ d.Holds a) ↔ _
  rw [holds_append]
  constructor
  · exact fun ⟨⟨_,base⟩,keeps⟩ => ⟨base,keeps⟩
  · intro on
    refine ⟨⟨?_,on.1⟩,on.2⟩
    intro e he
    obtain ⟨p,_,used⟩ := List.mem_flatMap.mp he
    exact exclude_sound q (guard q.1 p) a on e used

theorem learned_excludes_pair {q : Query} {p : Pair} (used : p ∈ pairs q.2)
    (thin : (AffineRelativeBasis.select q.1 (guard q.1 p)).length ≤ 1)
    (dead : impossible q (guard q.1 p) = true) {a : Assignment}
    (on : (strengthen q).1.Holds a) : ¬ (guard q.1 p).Holds a := by
  obtain ⟨learned,base⟩ := (holds_append ..).mp on
  have nonempty : (blockNeg q.1 (guard q.1 p)).isEmpty = false := by
    cases choice : AffineRelativeBasis.select q.1 (guard q.1 p) with
    | nil => simp [blockNeg,choice,AffineCoverLeaf.bottom]
    | cons row rest =>
      cases rest with
      | nil => simp [blockNeg,choice]
      | cons r rs => simp [choice] at thin
  apply AffineCoverEnvelope.blockNeg_complete base thin
  intro e he
  apply learned e
  exact List.mem_flatMap.mpr ⟨p,used,by simpa [offer,exclude,nonempty,dead]⟩

def finish (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if q.2.isEmpty then some true else AffineCoverClosure.run q
  else some false

theorem finish_exact {q : Query} {out : Bool} (hit : finish q = some out) :
    out = true ↔ AffineCoverLeaf.SAT q := by
  by_cases live : XORSAT.solve q.1 = true
  · by_cases empty : q.2.isEmpty = true
    · have ans : true = out := by simpa [finish,live,empty] using hit
      have nil := List.isEmpty_iff.mp empty
      obtain ⟨a,base⟩ := (XORSAT.solve_eq_true_iff _).mp live
      exact ⟨fun _ => ⟨a,base,by simp [nil]⟩,fun _ => ans.symm⟩
    · exact AffineCoverClosure.run_exact (by simpa [finish,live,empty] using hit)
  · have ans : false = out := by simpa [finish,live] using hit
    exact ⟨fun yes => (Bool.false_ne_true (ans.trans yes)).elim,fun ⟨a,base,_⟩ =>
      (live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩)).elim⟩

def improve (q : Query) : Option Bool := finish (AffineCoverClosure.close (strengthen q))

def run (q : Query) : Option Bool := (AffineCoverClosure.run q).orElse fun _ => improve q

theorem improve_exact {q : Query} {out : Bool} (hit : improve q = some out) :
    out = true ↔ AffineCoverLeaf.SAT q := by
  refine (finish_exact hit).trans ?_
  exact exists_congr fun a => (AffineCoverClosure.close_exact _ a).trans (strengthen_exact q a)

theorem run_exact {q : Query} {out : Bool} (hit : run q = some out) :
    out = true ↔ AffineCoverLeaf.SAT q := by
  cases old : AffineCoverClosure.run q with
  | none => exact improve_exact (by simpa [run,old] using hit)
  | some _ => exact AffineCoverClosure.run_exact (by simpa [run,old] using hit)

theorem run_keeps_previous {q : Query} {out : Bool} (hit : AffineCoverClosure.run q = some out) :
    run q = some out := by simp [run,hit]

private abbrev familyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

def runCNF (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then run ([],familyEncode f) else none

theorem runCNF_exact {f : CNF Nat} {out : Bool} (hit : runCNF f = some out) :
    out = true ↔ f ∈ EUThreeSAT := by
  unfold runCNF at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp well
    have plain : AffineCoverLeaf.SAT ([],familyEncode f) ↔
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat (familyEncode f) := by
      simp [AffineCoverLeaf.SAT,CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,AffineSystem.Holds]
    exact (run_exact hit).trans (plain.trans
      ((CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_sat shape).trans
        (and_iff_right shape).symm))
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverGuard
