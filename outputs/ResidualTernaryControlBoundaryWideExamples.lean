import ResidualTernaryControlBoundaryWideIndependent
import ResidualTernaryPairFeedbackFano

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide.Examples

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open Feedback (ThreeDistinct)

private def rows (i : Nat) : Input :=
  [(((i,true),(3,true),(4,true)),(0,false)),(((i,true),(3,true),(5,true)),(0,false))]

private def group (i : Nat) : Block := blockFor (rows i) 0

def sharedPorts : CNF Nat := (List.range 3).flatMap fun i => [
  [(i,true),(3,true),(4,true)],[(i,true),(3,true),(5,true)]]

private theorem start : prepare sharedPorts = ([],(List.range 3).map group) := by decide +kernel

private theorem group_yes (i : Nat) (a : Assignment) (yes : a i = true) : Model (group i) a := by
  apply Or.inr
  have equal : groupRows (rows i) 0 = rows i := by simp [groupRows,rows]
  change (specialize (groupRows (rows i) 0) (fun _ => true)).eval a = true
  rw [equal,specialize_exact]
  simp [rows,allowed,value,Literal.eval,yes]

private theorem privateTest : (List.range 3).all (fun i =>
    !(bankNames (((List.range 3).map group).filter (· != group i))).contains i) = true := by
  decide +kernel

private theorem full : FullOutside (prepare sharedPorts).2 := by
  intro b hb a
  rw [start] at hb ⊢
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  have no : i ∉ bankNames (((List.range 3).map group).filter (· != group i)) := by
    have tested := List.all_eq_true.mp privateTest i hi
    simpa using tested
  let t := Function.update a i true
  refine ⟨t,group_yes i t (by simp [t]),fun v hv => Function.update_of_ne (show v ≠ i from ?_) _ _⟩
  intro same
  subst v
  exact no hv

private theorem oldGate : Boundary.pick (prepare sharedPorts) = none := by decide +kernel

theorem all_eliminated : (close (prepare sharedPorts)).2 = [] := by
  have valid : CheckedInput (prepare sharedPorts) := load_checked _
  exact full_close_empty valid (by intro a; simp [start]) full

private theorem sharedPorts_sat : sharedPorts ∈ ThreeSAT := by
  rw [ThreeSAT,Set.mem_ofPred_eq]
  exact ⟨by decide,fun _ => true,by decide +kernel⟩

theorem raw_separation : Boundary.attempt 0 sharedPorts = none ∧ attempt 0 sharedPorts = some true := by
  have miss {s : State} (no : Boundary.pick s = none) (frame : s.1 = []) (many : s.2.length = 3) :
      finish 0 (Boundary.close s) = none := by
    have fixed : Boundary.step s = s := by simp [Boundary.step,no]
    rw [Boundary.close,Function.iterate_fixed fixed,finish,frame,many]
    rfl
  have no : Boundary.attempt 0 sharedPorts = none := miss oldGate (congrArg Prod.fst start)
    (congrArg (fun s : State => s.2.length) start)
  have ready (s : State) (empty : s.2 = []) : (finish 0 s).isSome = true := by
    cases h : TwoSAT.solve s.1 <;> simp [finish,h,empty]
  have defined : (attempt 0 sharedPorts).isSome = true := ready _ all_eliminated
  refine ⟨no,?_⟩
  cases h : attempt 0 sharedPorts with
  | none => simp [h] at defined
  | some b => rw [(attempt_exact 0 sharedPorts h).mpr sharedPorts_sat]

theorem private_unit_accepts {f g : CNF Nat} {ns : Names} {v : Nat} (wf : Binary f) (wg : Binary g)
    (hidden : v ∉ f.vars) (closed : v ∉ ns) : (inspect ((f,(g,[[(v,true)]])),ns)).isSome = true := by
  classical
  have one : Binary ([[(v,true)]] : CNF Nat) := by simp [Binary]
  apply (inspect_iff_binary wf wg one).mpr
  refine ⟨projectPhase f ns,fun r hr => (projectPhase_row hr).1,fun a => (projectPhase_exact wf ns a).trans ?_⟩
  constructor
  · rintro ⟨t,base,pins⟩
    let updated := Function.update t v true
    have unchanged (w : Nat) (ne : w ≠ v) : updated w = t w := Function.update_of_ne ne _ _
    have model : f.eval updated = true := (CNF.eval_congr fun w hw =>
      unchanged w (fun same => hidden (same ▸ hw))).trans base
    have unit : CNF.eval updated [[(v,true)]] = true := by
      simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,updated]
    exact ⟨updated,model,Or.inr unit,fun w hw =>
      (unchanged w (fun same => closed (same ▸ hw))).trans (pins w hw)⟩
  · rintro ⟨t,model,_,pins⟩
    exact ⟨t,model,pins⟩

private def longFrame (n : Nat) : CNF Nat := [(n+1,false)] ::
  (List.range n).map fun v => [(n+1,true),(v,true)]

def wideQuery (n : Nat) : Query :=
  ((longFrame n,([[(n+2,true),(n+3,true)]],[[(n,true)]])),List.range n)

theorem arbitrary_width (n : Nat) : (wideQuery n).2.length = n ∧ (inspect (wideQuery n)).isSome = true := by
  constructor
  · simp [wideQuery]
  have base : Binary (longFrame n) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | mapped
    · simp
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mapped
      simp
  have hidden : n ∉ (longFrame n).vars := by
    intro found
    obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp found
    rcases List.mem_cons.mp hr with rfl | mapped
    · simp at hl
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mapped
      have before := List.mem_range.mp hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
      omega
  exact private_unit_accepts base (by simp [Binary]) hidden (by simp)

private def asRow (c : Clause Nat) : Row := (tripleOf c,(0,false))

private def asBlock (c : Clause Nat) : Block := blockFor [asRow c] 0

open CanonicalResidual.NAE (fano)

set_option maxRecDepth 5000 in
private theorem fano_start : prepare fano = ([],fano.map asBlock) := by decide +kernel

private theorem rowShape : fano.all (fun c => decide (Feedback.Pairwise.Genuine c ∧ literals (asRow c).1 = c)) = true :=
  by decide +kernel

set_option maxRecDepth 8000 in
private theorem fano_boundary : (prepare fano).2.all (fun b =>
    (layout (prepare fano) b).1.1.1.isEmpty &&
    (names b).all (layout (prepare fano) b).1.2.contains) = true := by decide +kernel

theorem full_scope_singleton_is_nonbinary {r : Row} (dist : ThreeDistinct r) {ns : Names}
    (scope : names (blockFor [r] r.2.1) ⊆ ns) : inspect (([],blockFor [r] r.2.1),ns) = none := by
  let b := blockFor [r] r.2.1
  have lo : Binary b.1 := specialize_width (groupRows [r] r.2.1) (fun _ => false)
  have hi : Binary b.2 := specialize_width (groupRows [r] r.2.1) (fun _ => true)
  have empty : Binary ([] : CNF Nat) := by simp [Binary]
  cases out : inspect (([],b),ns) with
  | none => rfl
  | some g =>
    exfalso
    have equiv (a : Assignment) : Projection (([],b),ns) a ↔ Model b a := by
      have contains (v : Nat) (hv : v ∈ b.1.vars ∨ v ∈ b.2.vars) : v ∈ ns :=
        scope (by simpa [names,CNF.mem_distinctVars,CNF.vars] using hv)
      constructor
      · rintro ⟨t,_,seen,pins⟩
        unfold Model at seen ⊢
        rw [CNF.eval_congr (fun v hv => pins v (contains v (.inl hv))),
          CNF.eval_congr (fun v hv => pins v (contains v (.inr hv)))] at seen
        exact seen
      · intro yes
        exact ⟨a,rfl,yes,fun _ _ => rfl⟩
    have short : Binary g := by rw [inspect_message out]; exact fun _ hr => (message_spec hr).1
    have sum := summary_complete (f := []) (b := b) empty lo hi short
      (fun a => ((inspect_exact empty lo hi out a).trans (equiv a)).trans (by simp))
    have denied : summary [] b = Option.none := distinct_singleton_declines r dist.1 dist.2.1 dist.2.2
    simp [denied] at sum

theorem fano_pick_none : pick (prepare fano) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro b hb
  have edge := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fano_boundary b hb)
  have frame : (layout (prepare fano) b).1.1.1 = [] := List.isEmpty_iff.mp edge.1
  have scope : names b ⊆ (layout (prepare fano) b).1.2 := fun _ h =>
    List.contains_iff_mem.mp (List.all_eq_true.mp edge.2 _ h)
  rw [fano_start] at hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨genuine,source⟩ := of_decide_eq_true (List.all_eq_true.mp rowShape c hc)
  have nd : (Feedback.Pairwise.namesOf (literals (asRow c).1)).Nodup := source.symm ▸ genuine.2
  have dist : ThreeDistinct (asRow c) := by simpa [literals,ThreeDistinct,not_or,and_assoc] using nd
  have cut : (layout (prepare fano) (asBlock c)).1 =
      (([],blockFor [asRow c] (asRow c).2.1),(layout (prepare fano) (asBlock c)).1.2) := by
    change (((layout (prepare fano) (asBlock c)).1.1.1,asBlock c),_) = _
    rw [frame]
    rfl
  have failed : inspect (layout (prepare fano) (asBlock c)).1 = Option.none := by
    rw [cut]
    exact full_scope_singleton_is_nonbinary dist scope
  change (inspect (layout (prepare fano) (asBlock c)).1).map
    (fun g => normalize (splice (layout (prepare fano) (asBlock c)) g)) = Option.none
  rw [failed]
  rfl

theorem fano_remains : ¬ fano.Satisfiable ∧ (close (prepare fano)).2.length = 14 := by
  have normal : normalize (prepare fano) = prepare fano := by simp [fano_start,normalize]
  have fixed : step (prepare fano) = prepare fano := by simp [step,fano_pick_none]
  refine ⟨Feedback.Pairwise.Fano.unsat_stalled.1,?_⟩
  rw [close,normal,Function.iterate_fixed fixed,fano_start]
  rfl

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide.Examples
