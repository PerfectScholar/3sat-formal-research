import ResidualSemanticSupportPrivateWitnessConnectorJoinEntry
import ResidualCNFPinHallCofactorFactored

/-! A factor can forget its private coordinates even when its shared coordinates have no common parent. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board Factor common remainder overlapAgrees)
open PairProjectionSupport (masks masks_capture)
open CanonicalResidual.PinSummary.ExteriorScope
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff)

def boundary (ts : Board) (t : Factor) : Names := common t.1 (remainder ts t)

def project (s : Names) (t : Factor) : Factor :=
  (s,(t.2.map fun w => w.filter s.contains).dedup)

def replace (ts : Board) (t edited : Factor) : Board :=
  ts.map (fun r => if r == t then edited else r)

theorem replace_models {ts : Board} {t u : Factor} {a : Nat → Bool} (used : t ∈ ts) :
    Join.Models (replace ts t u) a ↔ Join.Holds a u ∧ Join.Models (remainder ts t) a := by
  constructor
  · intro all
    refine ⟨all u (List.mem_map.mpr ⟨t,used,by simp⟩),?_⟩
    intro q hq
    obtain ⟨seen,away⟩ := Join.mem_remainder.mp hq
    exact all q (List.mem_map.mpr ⟨q,seen,by simp [away]⟩)
  · rintro ⟨new,old⟩ q picked
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp picked
    by_cases eq : r = t
    · simpa [eq] using new
    · simpa [eq] using old r (Join.mem_remainder.mpr ⟨seen,eq⟩)

private theorem filtered_value (s w : Names) {v : Nat} (live : v ∈ s) :
    (w.filter s.contains).contains v = w.contains v := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_filter]
  exact ⟨fun h => h.1,fun h => ⟨h,live⟩⟩

theorem project_models (ts : Board) (t : Factor) (a : Nat → Bool) (seen : t ∈ ts) :
    Join.Models (replace ts t (project (boundary ts t) t)) a ↔
      ∃ b, Join.Models ts b ∧ ∀ q ∈ remainder ts t, ∀ v ∈ q.1, b v = a v := by
  let shared := boundary ts t
  rw [replace_models seen]
  constructor
  · rintro ⟨⟨w,found,read⟩,others⟩
    obtain ⟨word,stored,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
    let b := Join.merge t.1 a word
    have keeps (q : Factor) (hq : q ∈ remainder ts t) (v : Nat) (hv : v ∈ q.1) :
        b v = a v := by
      by_cases source : v ∈ t.1
      · have both : v ∈ shared := Join.mem_common.mpr ⟨source,q,hq,hv⟩
        exact (ite_eq_left source).trans ((filtered_value shared word both).symm.trans (read v both).symm)
      · exact ite_eq_right source
    refine ⟨b,?_ ,keeps⟩
    intro q hq
    by_cases same : q = t
    · subst q
      exact ⟨word,stored, fun _ hv => ite_eq_left hv⟩
    · have hr : q ∈ remainder ts t := Join.mem_remainder.mpr ⟨hq,same⟩
      obtain ⟨z,exists_,agreement⟩ := others q hr
      exact ⟨z,exists_,fun v hv => (keeps q hr v hv).trans (agreement v hv)⟩
  · rintro ⟨b,model,keeps⟩
    obtain ⟨w,stored,values⟩ := model t seen
    refine ⟨⟨w.filter shared.contains,List.mem_dedup.mpr (List.mem_map_of_mem stored),?_⟩,?_⟩
    · intro v hv
      obtain ⟨on,q,seenQ,inside⟩ := Join.mem_common.mp hv
      exact ((keeps q seenQ v inside).symm.trans (values v on)).trans (filtered_value shared w hv).symm
    · intro q hq
      obtain ⟨w,hw,values⟩ := model q (Join.mem_remainder.mp hq).1
      exact ⟨w,hw,fun v hv => (keeps q hq v hv).symm.trans (values v hv)⟩

theorem project_sat (ts : Board) (t : Factor) (used : t ∈ ts) :
    Join.Satisfiable (replace ts t (project (boundary ts t) t)) ↔ Join.Satisfiable ts := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := (project_models ts t a used).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(project_models ts t a used).mpr ⟨a,model,fun _ _ _ _ => rfl⟩⟩

def shrinks (p : Board × Factor) : Bool := decide ((boundary p.1 p.2).length < p.2.1.length)

def privateStep (ts : Board) : Option Board :=
  match ts.find? (fun t => shrinks (ts,t)) with
  | none => none
  | some t => some (replace ts t (project (boundary ts t) t))

def next (ts : Board) : Option Board :=
  match Join.step ts with
  | none => privateStep ts
  | some us => some us

def advance (ts : Board) : Board := (next ts).getD ts

theorem privateStep_found {ts us : Board} (hit : privateStep ts = some us) :
    ∃ t ∈ ts,(boundary ts t).length < t.1.length ∧ us = replace ts t (project (boundary ts t) t) := by
  cases chosen : ts.find? (fun t => shrinks (ts,t)) with
  | none => simp [privateStep,chosen] at hit
  | some t =>
    have yes := List.find?_some chosen
    exact ⟨t,List.mem_of_find?_eq_some chosen,of_decide_eq_true yes,
      by simpa [privateStep,chosen] using hit.symm⟩

theorem next_exact {ts us : Board} (hit : next ts = some us) :
    Join.Satisfiable us ↔ Join.Satisfiable ts := by
  cases joined : Join.step ts with
  | none =>
    obtain ⟨t,used,_,rfl⟩ := privateStep_found (by simpa [next,joined] using hit)
    exact project_sat _ _ used
  | some g =>
    have same : g = us := by simpa [next,joined] using hit
    subst g
    exact Join.step_exact joined

theorem advance_exact (ts : Board) : Join.Satisfiable (advance ts) ↔ Join.Satisfiable ts := by
  cases changed : next ts with
  | none => simp [advance,changed]
  | some us => simpa [advance,changed] using next_exact changed

def deny (s w : Names) : Clause Nat := s.map (fun v => (v,!w.contains v))

def emit (t : Factor) : CNF Nat :=
  ((masks 2 t.1).filter fun w => !(t.2.any (overlapAgrees t.1 w))).map (deny t.1)

theorem emit_exact (t : Factor) (short : t.1.length ≤ 2) (a : Nat → Bool) :
    (emit t).eval a = true ↔ Join.Holds a t := by
  constructor
  · intro sat
    let w := t.1.filter a
    have sample : w ∈ masks 2 t.1 := masks_capture 2 _ _ short
    have value (v : Nat) (hv : v ∈ t.1) : w.contains v = a v := by
      apply Bool.eq_iff_iff.mpr
      simp [w,hv]
    have found : t.2.any (overlapAgrees t.1 w) = true := by
      by_contra absent
      have rejected : deny t.1 w ∈ emit t := by
        refine List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨sample,?_⟩,rfl⟩
        rw [Bool.eq_false_iff.mpr absent]
        rfl
      have wrong := (CNF.eval_eq_true_iff ..).mp sat _ rejected
      obtain ⟨l,hl,true_⟩ := (Clause.eval_eq_true_iff ..).mp wrong
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      change a v = !w.contains v at true_
      rw [value v hv] at true_
      cases read : a v <;> simp [read] at true_
    obtain ⟨y,hy,agrees⟩ := List.any_eq_true.mp found
    exact ⟨y,hy,fun v hv => (value v hv).symm.trans (Join.overlap_agrees_exact.mp agrees v hv)⟩
  · rintro ⟨y,hy,agrees⟩
    refine (CNF.eval_eq_true_iff ..).mpr ?_
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,fails⟩ := List.mem_filter.mp hw
    by_contra absent
    have same : overlapAgrees t.1 w y = true := Join.overlap_agrees_exact.mpr (by
      intro v hv
      by_contra different
      have opposite : y.contains v = !w.contains v := by
        cases hy : y.contains v <;> cases hw : w.contains v <;> simp_all
      exact absent ((Clause.eval_eq_true_iff ..).mpr
        ⟨(v,!w.contains v),List.mem_map_of_mem hv,(agrees v hv).trans opposite⟩))
    have possible := List.any_eq_true.mpr ⟨y,hy,same⟩
    rw [possible] at fails
    contradiction

theorem emit_width (t : Factor) (short : t.1.length ≤ 2) : ∀ r ∈ emit t,r.length ≤ 2 := by
  intro r hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
  simpa [deny] using short

def toBinary (ts : Board) : CNF Nat := ts.flatMap emit

def allBinary (ts : Board) : Bool := ts.all fun t => decide (t.1.length ≤ 2)

def finish (ts : Board) : Option Bool :=
  if allBinary ts then some (TwoSAT.solve (toBinary ts)) else Join.finish ts

theorem finish_exact {ts : Board} {b : Bool} (hit : finish ts = some b) :
    b = true ↔ Join.Satisfiable ts := by
  by_cases binary : allBinary ts = true
  · have short : ∀ t ∈ ts,t.1.length ≤ 2 :=
      fun t ht => of_decide_eq_true (List.all_eq_true.mp binary t ht)
    have width : ∀ r ∈ toBinary ts,r.length ≤ 2 := by
      intro r appeared
      obtain ⟨t,ht,printed⟩ := List.mem_flatMap.mp appeared
      exact emit_width t (short t ht) r printed
    have verify (a : Nat → Bool) : (toBinary ts).eval a = true ↔ Join.Models ts a := by
      rw [toBinary,CNF.eval_flatMap_eq_true_iff]
      exact forall₂_congr (fun t ht => emit_exact t (short t ht) a)
    have answer : TwoSAT.solve (toBinary ts) = b := by
      simpa only [finish,ite_eq_left binary,Option.some.injEq] using hit
    rw [← answer,TwoSAT.solve_eq_true_iff,and_iff_right width]
    exact exists_congr verify
  · exact Join.finish_exact (by simpa only [finish,ite_eq_right binary] using hit)

#print axioms project_models
#print axioms next_exact
#print axioms emit_exact
#print axioms finish_exact

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel
