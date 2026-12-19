import ResidualFanoOverlapCapacityNative
import ResidualScopeGuardImplicationTableNative
import ResidualPhaseRelativeBorderForcedBatchNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase

open Cslib.Logic.PL
open Projection (packet equations triangles)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open GuardImplicationTable (Oracle)

set_option maxHeartbeats 1300000

def unitForced (p : Oracle × Literal Nat) : Bool :=
  GuardImplicationTable.precedes p.1 p.2.negate p.2

theorem unitForced_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (l : Literal Nat) :
    unitForced (GuardImplicationTable.build f,l) = true ↔ ∀ a, f.eval a = true → a l.1 = l.2 := by
  rw [unitForced,GuardImplicationTable.precedes_exact width]
  change (∀ a, f.eval a = true → Literal.eval a l.negate = true → l.eval a = true) ↔ _
  constructor
  · intro imply a model
    by_contra differs
    have negative : Literal.eval a l.negate = true := (Literal.eval_eq_true_iff ..).mpr (by
      rcases l with ⟨v,b⟩
      cases b <;> cases val : a v <;> simp_all [Std.Sat.Literal.negate])
    exact differs ((Literal.eval_eq_true_iff ..).mp (imply a model negative))
  · intro imply a model _
    exact (Literal.eval_eq_true_iff ..).mpr (imply a model)

def fixed (p : Oracle × Nat) : Option Bool :=
  if unitForced (p.1,(p.2,false)) then some false
  else if unitForced (p.1,(p.2,true)) then some true else none

theorem fixed_sound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {v : Nat} {b : Bool} (seen : fixed (GuardImplicationTable.build f,v) = some b) :
    ∀ a, f.eval a = true → a v = b := by
  unfold fixed at seen
  split at seen
  · obtain rfl := Option.some.inj seen
    exact (unitForced_exact width (v,false)).mp (by assumption)
  · split at seen
    · obtain rfl := Option.some.inj seen
      exact (unitForced_exact width (v,true)).mp (by assumption)
    · contradiction

theorem fixed_none_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (v : Nat) :
    fixed (GuardImplicationTable.build f,v) = none ↔
      (∃ a, f.eval a = true ∧ a v = false) ∧ ∃ a, f.eval a = true ∧ a v = true := by
  classical
  let o := GuardImplicationTable.build f
  have both : (fixed (o,v) = none) ↔
      unitForced (o,(v,false)) ≠ true ∧ unitForced (o,(v,true)) ≠ true := by
    by_cases no : unitForced (o,(v,false)) = true <;> by_cases yes : unitForced (o,(v,true)) = true <;>
      simp [fixed,no,yes]
  refine both.trans ((and_congr (not_congr (unitForced_exact width (v,false)))
    (not_congr (unitForced_exact width (v,true)))).trans ?_)
  push Not
  simp only [Bool.not_eq_false, Bool.not_eq_true]
  exact and_comm

def tie (p : Located) : CNF Nat := link p.2 (anchor p.1) ++ equations p.1

def frame (q : CNF Nat × List Located) : CNF Nat := q.1 ++ q.2.flatMap tie

def binaryBody (q : Site × Bool) : CNF Nat :=
  (triangles q.1).map fun t => [(t.2.1,!q.2),(t.2.2,!q.2)]

theorem binaryBody_exact (s : Site) (b : Bool) (a : Nat → Bool) :
    (binaryBody (s,b)).eval a = true ↔ ∀ t ∈ triangles s, a t.2.1 ≠ b ∨ a t.2.2 ≠ b := by
  have row (t : Triple) :
      Clause.eval a [(t.2.1,!b),(t.2.2,!b)] = true ↔ a t.2.1 ≠ b ∨ a t.2.2 ≠ b := by
    cases b <;> cases le : a t.2.1 <;> cases ri : a t.2.2 <;>
      simp [Clause.eval_cons,Literal.eval,le,ri]
  simp only [CNF.eval_eq_true_iff,binaryBody,List.forall_mem_map,row]

theorem binaryBody_width {q : Site × Bool} {r : Clause Nat} (seen : r ∈ binaryBody q) : r.length ≤ 2 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp seen
  rfl

def body (q : Oracle × Located) : CNF Nat :=
  match fixed (q.1,q.2.2) with
  | none => packet q.2.1
  | some b => binaryBody (q.2.1,b)

def bodies (q : Oracle × List Located) : CNF Nat := q.2.flatMap fun p => body (q.1,p)

def substitute (q : CNF Nat × List Located) : CNF Nat :=
  let base := frame q
  let o := GuardImplicationTable.build (HornHull.binaryPart base)
  base ++ bodies (o,q.2)

private theorem binary_model {f : CNF Nat} {a : Nat → Bool} (good : f.eval a = true) :
    (HornHull.binaryPart f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp good r (List.mem_filter.mp hr).1)

theorem frame_has_tie {q : CNF Nat × List Located} {a : Nat → Bool}
    (held : (frame q).eval a = true) {p : Located} (seen : p ∈ q.2) :
    a p.2 = a (anchor p.1) ∧ (equations p.1).eval a = true := by
  rw [frame,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff] at held
  have both := held.2 p seen
  rwa [tie,CNF.eval_append,Bool.and_eq_true,link_exact] at both

private theorem body_exact {q : CNF Nat × List Located} {a : Nat → Bool}
    (base : (frame q).eval a = true) {p : Located} (pIn : p ∈ q.2) :
    (body (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p)).eval a = true ↔
      (packet p.1).eval a = true := by
  let bin := HornHull.binaryPart (frame q)
  have ⟨agree,localEq⟩ := frame_has_tie base pIn
  change (body (GuardImplicationTable.build bin,p)).eval a = true ↔ _
  cases hh : fixed (GuardImplicationTable.build bin,p.2) with
  | none => simp [body,hh]
  | some b =>
    have value := fixed_sound (Obstruction.binary_width (frame q)) hh a (binary_model base)
    have bit : a (anchor p.1) = b := agree.symm.trans value
    rw [body,hh,binaryBody_exact,packet_pairs,bit]
    exact ⟨fun holds => ⟨localEq,holds⟩,And.right⟩

theorem substitute_exact (outer : CNF Nat) (ss : List Site) (a : Nat → Bool) :
    (substitute (outer,locate ss)).eval a = true ↔ outer.eval a = true ∧ ∀ s ∈ ss,(packet s).eval a = true := by
  simp only [substitute,CNF.eval_append,Bool.and_eq_true,bodies,CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨base,bodiesHold⟩
    have outerOk : outer.eval a = true := by
      have eqs := base
      rw [frame,CNF.eval_append,Bool.and_eq_true] at eqs
      exact eqs.1
    refine ⟨outerOk,?_⟩
    intro s hs
    let p : Located := (s,Batch.representative (network ss) (anchor s))
    have seen : p ∈ locate ss := located_iff.mpr ⟨hs,rfl⟩
    exact (body_exact base seen).mp (bodiesHold p seen)
  · rintro ⟨tail,models⟩
    have base : (frame (outer,locate ss)).eval a = true := by
      rw [frame,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]
      refine ⟨tail,?_⟩
      intro p hp
      have source := models p.1 (located_iff.mp hp).1
      rw [tie,CNF.eval_append,Bool.and_eq_true,link_exact]
      exact ⟨(located_sound hp models).symm,(Projection.equations_exact ..).mpr (local_ports source)⟩
    exact ⟨base,fun p hp => (body_exact base hp).mpr (models p.1 (located_iff.mp hp).1)⟩

def prepare (f : CNF Nat) : CNF Nat :=
  let ss := catalog f
  substitute (exterior (f,ss),locate ss)

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (substitute_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem tie_width {p : Located} {r : Clause Nat} (seen : r ∈ tie p) : r.length ≤ 2 := by
  rcases List.mem_append.mp seen with edge | ports
  · by_cases same : p.2 = anchor p.1
    · simp [link,same] at edge
    · simp only [link,same,ite_false,ProjectionWidth.CommonQuotient.rows,List.mem_cons,
        List.not_mem_nil,or_false] at edge
      rcases edge with rfl | rfl <;> exact le_rfl
  · simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at ports
    rcases ports with rfl | rfl | rfl | rfl <;> exact le_rfl

theorem substitute_binary {q : CNF Nat × List Located}
    (wide : ∀ r ∈ q.1,r.length ≤ 2)
    (known : ∀ p ∈ q.2, (fixed (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p.2)).isSome = true) :
    ∀ r ∈ substitute q,r.length ≤ 2 := by
  intro r seen
  rcases List.mem_append.mp seen with base | rest
  · rcases List.mem_append.mp base with outer | ties
    · exact wide r outer
    · obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp ties
      exact tie_width hit
  · obtain ⟨p,member,hit⟩ := List.mem_flatMap.mp rest
    cases choice : fixed (GuardImplicationTable.build (HornHull.binaryPart (frame q)),p.2) with
    | none =>
      have accepted := known p member
      simp [choice] at accepted
    | some b =>
      have use : r ∈ binaryBody (p.1,b) := by simpa [body,choice] using hit
      exact binaryBody_width use

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase
