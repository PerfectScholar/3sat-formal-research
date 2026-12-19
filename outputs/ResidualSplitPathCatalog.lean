import ResidualBoundedInputResolutionSplit
import ResidualSemanticSupportSplitRetagTseitin

namespace CanonicalResidual.SemanticSupport.SplitPath

open Cslib.Logic.PL
open SplitRetag (marked)
open BoundedInputResolution (join join_sound opposite without)

set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

abbrev Index := List (Nat × Clause Nat)
abbrev Frame := List Nat × Index
abbrev Plan := Nat × Frame
abbrev State := Frame × Clause Nat × Clause Nat

def candidates (f : CNF Nat) : List Nat := f.distinctVars.filter (marked f)

def negative (p : CNF Nat × Nat) : Clause Nat :=
  (p.1.find? (fun r => r.contains (p.2,false))).getD []

def index (p : CNF Nat × List Nat) : Index := p.2.map fun v => (v,negative (p.1,v))

def prepare (f : CNF Nat) : Frame :=
  let names := candidates f
  (names,index (f,names))

def plan (f : CNF Nat) : Plan :=
  let frame := prepare f
  (frame.1.length,frame)

def eligible (p : List Nat × Literal Nat) : Bool := p.2.2 && p.1.contains p.2.1

def outgoing (p : Frame × Clause Nat) : Option (Literal Nat) :=
  p.2.find? fun l => eligible (p.1.1,l)

def partner (p : Frame × Literal Nat) : Clause Nat :=
  ((p.1.2.find? fun entry => entry.1 == p.2.1).map Prod.snd).getD []

def splice (p : State × Literal Nat) : State :=
  let next := partner (p.1.1,p.2)
  if p.1.2.2.contains p.2 && next.contains (opposite p.2) then
    (p.1.1,next,join p.1.2.2 next p.2)
  else p.1

def step (s : State) : State :=
  (outgoing (s.1,s.2.1)).elim s (fun l => splice (s,l))

def follow (p : Plan × Clause Nat) : Clause Nat :=
  (step^[p.1.1] (p.1.2,p.2,p.2)).2.2

def additions (f : CNF Nat) : CNF Nat :=
  let shared := plan f
  f.map fun r => follow (shared,r)

def materialize (f : CNF Nat) : CNF Nat := f ++ additions f

def attempt (f : CNF Nat) : Option Bool := ParityCatalog.attempt (materialize f)

theorem candidates_exact {f : CNF Nat} {v : Nat} :
    v ∈ candidates f ↔ v ∈ f.distinctVars ∧ marked f v = true := by
  simp [candidates,List.mem_filter]

theorem lookup_prepared {f : CNF Nat} {l : Literal Nat} (markedName : l.1 ∈ candidates f) :
    partner (prepare f,l) = negative (f,l.1) := by
  unfold partner
  cases found : (prepare f).2.find? (fun e => e.1 == l.1) with
  | none =>
    have entry : (l.1,negative (f,l.1)) ∈ (prepare f).2 := List.mem_map_of_mem markedName
    have misses := List.find?_eq_none.mp found _ entry
    simp at misses
  | some e =>
    have sign := List.find?_some (p := fun entry : Nat × Clause Nat => entry.1 == l.1) found
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have same : x = l.1 := beq_iff_eq.mp sign
    subst x
    rfl

private theorem partner_source {f : CNF Nat} {l : Literal Nat}
    (used : opposite l ∈ partner (prepare f,l)) : partner (prepare f,l) ∈ f := by
  unfold partner at used ⊢
  dsimp only at used ⊢
  cases found : (prepare f).2.find? (fun e => e.1 == l.1) with
  | none => simp [found] at used
  | some e =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    rw [found] at used
    change opposite l ∈ (f.find? (fun r => r.contains (v,false))).getD [] at used
    change (f.find? (fun r => r.contains (v,false))).getD [] ∈ f
    cases hr : f.find? (fun r => r.contains (v,false)) with
    | none => simp only [hr,Option.getD_none,List.not_mem_nil] at used
    | some r => exact List.mem_of_find?_eq_some hr

private theorem splice_preserves {f : CNF Nat} {r summary : Clause Nat} {l : Literal Nat}
    {a : Nat → Bool} (model : f.eval a = true) (prior : summary.eval a = true) :
    (splice ((prepare f,r,summary),l)).1 = prepare f ∧
      (splice ((prepare f,r,summary),l)).2.2.eval a = true := by
  unfold splice
  dsimp only
  split
  · rename_i usable
    have mate := partner_source (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp usable).2)
    exact ⟨rfl,join_sound _ _ _ a prior ((CNF.eval_eq_true_iff ..).mp model _ mate)⟩
  · exact ⟨rfl,prior⟩

theorem step_frame (s : State) : (step s).1 = s.1 := by
  unfold step
  cases outgoing (s.1,s.2.1)
  · rfl
  · simp only [Option.elim_some]
    unfold splice
    dsimp only
    split <;> rfl

private theorem repeat_model {f : CNF Nat} {a : Nat → Bool} (valid : f.eval a = true)
    (source : Clause Nat) (n : Nat) (initial : source.eval a = true) :
    (step^[n] (prepare f,source,source)).1 = prepare f ∧
      (step^[n] (prepare f,source,source)).2.2.eval a = true := by
  induction n with
  | zero => exact ⟨rfl,initial⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases old : (step^[n] (prepare f,source,source)) with ⟨frame,row,summary⟩
    rw [old] at ih
    change frame = prepare f ∧ summary.eval a = true at ih
    obtain ⟨rfl,earlier⟩ := ih
    unfold step
    cases outgoing (prepare f,row)
    · exact ⟨rfl,earlier⟩
    · exact splice_preserves valid earlier

theorem materialize_eval (f : CNF Nat) (a : Nat → Bool) : (materialize f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,materialize,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun valid => ⟨valid,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩⟩
  obtain ⟨source,used,rfl⟩ := List.mem_map.mp hr
  exact (repeat_model valid source (plan f).1 ((CNF.eval_eq_true_iff ..).mp valid source used)).2

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  (ParityCatalog.attempt_sound hit).trans (exists_congr (fun a => by rw [materialize_eval]))

end CanonicalResidual.SemanticSupport.SplitPath
