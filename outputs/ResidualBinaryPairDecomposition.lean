import ResidualBinaryPairScanSize

/-! Adjacent representable pairs remain representable as the binary core grows. -/
namespace CanonicalResidual.BinaryPairScan

open BoundaryStates Cslib.Logic.PL

def PairReady (b : CNF Nat) (r s : Clause Nat) : Prop :=
  r.length = 3 ∧ s.length = 3 ∧ MajorityClosed (fun x => CNF.eval x (b ++ [r,s]) = true)

def Ready (b : CNF Nat) : CNF Nat → Prop
  | [] => True
  | [_] => False
  | r :: s :: tail => PairReady b r s ∧ Ready b tail

private theorem eval_parts (b todo : CNF Nat) (x : Nat → Bool) :
    CNF.eval x (b ++ todo) = true ↔ b.eval x = true ∧ todo.eval x = true := by
  rw [CNF.eval_append,Bool.and_eq_true]

theorem ready_grows {b c todo : CNF Nat} (narrow : LocalBinary.Binary c) (kept : b ⊆ c)
    (ready : Ready b todo) : Ready c todo := by
  have entails (x : Nat → Bool) (ht : c.eval x = true) : b.eval x = true :=
    (CNF.eval_eq_true_iff _ _).mpr fun r used => (CNF.eval_eq_true_iff _ _).mp ht r (kept used)
  have upgrade (r s : Clause Nat) (local_ : PairReady b r s) : PairReady c r s := by
    obtain ⟨lenR,lenS,closed⟩ := local_
    refine ⟨lenR,lenS,fun a d e ha hd he => ?_⟩
    have ra := (eval_parts c [r,s] a).mp ha
    have rd := (eval_parts c [r,s] d).mp hd
    have re := (eval_parts c [r,s] e).mp he
    have extended := BinaryCoreSummary.widthTwo_majority c narrow a d e ra.1 rd.1 re.1
    have previous := closed a d e ((eval_parts b [r,s] a).mpr ⟨entails a ra.1,ra.2⟩)
      ((eval_parts b [r,s] d).mpr ⟨entails d rd.1,rd.2⟩)
      ((eval_parts b [r,s] e).mpr ⟨entails e re.1,re.2⟩)
    exact (eval_parts c [r,s] _).mpr ⟨extended,((eval_parts b [r,s] _).mp previous).2⟩
  induction todo using List.twoStepInduction with
  | nil => trivial
  | singleton r => exact False.elim ready
  | cons_cons r s tail ih =>
    exact ⟨upgrade r s ready.1,ih ready.2⟩

private theorem first_is_zero (r s : Clause Nat) (rs : CNF Nat) :
    ∃ rem, positions (r::s::rs) = (0,0) :: rem := by
  unfold positions
  change ∃ rem, ((List.range ((rs.length+1)+1)).flatMap
    (fun i => (List.range (rs.length+1)).map (i,·))) = (0,0) :: rem
  rw [List.range_succ_eq_map (n := rs.length+1),List.flatMap_cons,
    List.range_succ_eq_map (n := rs.length),List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

theorem advance_first_ready {b : CNF Nat} {r s : Clause Nat} (tail : CNF Nat)
    (width : LocalBinary.Binary b) (ready : PairReady b r s) :
    ∃ c, advance (b,r::s::tail) = some (c,tail) ∧ LocalBinary.Binary c ∧ b ⊆ c := by
  let q : BatchBinary.Batch := (b,[r,s])
  have test : BatchBinary.shape q = true := by
    apply (BatchBinary.shape_iff q).mpr
    refine ⟨width,fun row used => ?_⟩
    simp only [q,List.mem_cons,List.not_mem_nil,or_false] at used
    exact used.elim (fun eq => eq.symm ▸ ready.1) (fun eq => eq.symm ▸ ready.2.1)
  have fit : 3^q.2.length ≤ BatchBinary.capacity q := by
    change 3^2 ≤ (b.length + 2 + 1)^2
    exact Nat.pow_le_pow_left (by omega) 2
  obtain ⟨c,pass⟩ := BatchBinary.run_complete test fit
    ((SemanticBinary.exact_binary_iff (b ++ [r,s])).mpr ready.2.2)
  have probe : inspect (b,r::s::tail) (0,0) = some c := pass
  obtain ⟨rest,begin_⟩ := first_is_zero r s tail
  have get : find (b,r::s::tail) = some (0,0) := by
    unfold find
    rw [begin_]
    simp [probe]
  have remainder : (partition (r::s::tail) (0,0)).2 = tail := rfl
  refine ⟨c,?_,(BatchBinary.run_sound pass).1,run_keeps_base pass⟩
  unfold advance
  rw [get]
  simp only [Option.bind_some,probe,Option.map_some,remainder]

private theorem clear_with_fuel (n : Nat) (b todo : CNF Nat) (width : LocalBinary.Binary b)
    (ready : Ready b todo) (fuel : todo.length < n) : (step^[n] (false,(b,todo))).2.2 = [] := by
  induction n generalizing b todo with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases todo with _ | ⟨r,_ | ⟨s,tail⟩⟩
    · have none : advance (b,[]) = none := by simp [advance,find,positions]
      have frozen : step (false,(b,[])) = (true,(b,[])) := by simp [step,none]
      rw [frozen,iterate_frozen]
    · exact False.elim ready
    · obtain ⟨c,move,narrow,kept⟩ := advance_first_ready tail width ready.1
      have step' : step (false,(b,r::s::tail)) = (false,(c,tail)) := by simp [step,move]
      rw [step']
      exact ih c tail narrow (ready_grows narrow kept ready.2) (by simp at fuel; omega)

theorem clears_ready (q : State) (width : LocalBinary.Binary q.1) (ready : Ready q.1 q.2) :
    (saturate q).2 = [] :=
  clear_with_fuel _ q.1 q.2 width ready (Nat.lt_succ_self _)

def linkedBase : CNF Nat := [[(2,false),(3,true)],[(2,true),(3,false)]]
def linkedRows : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,false)]]
def linkedExample : CNF Nat := linkedBase ++ linkedRows

private theorem linked_base_width : LocalBinary.Binary linkedBase := by
  simp [linkedBase,LocalBinary.Binary]

private theorem linked_pair_equiv (x : Nat → Bool) :
    linkedExample.eval x = CNF.eval x (linkedBase ++ [[(0,true),(1,true)]]) := by
  cases a : x 0 <;> cases b : x 1 <;> cases u : x 2 <;> cases v : x 3 <;>
    simp [linkedExample,linkedBase,linkedRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,a,b,u,v]

private theorem linked_ready : Ready linkedBase linkedRows := by
  refine ⟨⟨rfl,rfl,?_⟩,trivial⟩
  change MajorityClosed (fun x => linkedExample.eval x = true)
  intro a b c ha hb hc
  rw [linked_pair_equiv]
  have narrow : LocalBinary.Binary (linkedBase ++ [[(0,true),(1,true)]]) := by
    simp [linkedBase,LocalBinary.Binary]
  exact BinaryCoreSummary.widthTwo_majority _ narrow a b c
    ((linked_pair_equiv a).symm.trans ha) ((linked_pair_equiv b).symm.trans hb) ((linked_pair_equiv c).symm.trans hc)

private theorem linked_local_fixed : LocalBinary.Fixed (linkedBase,linkedRows) := by
  let a : Literal Nat := (0,true)
  let b : Literal Nat := (1,true)
  let u : Literal Nat := (2,true)
  let v : Literal Nat := (3,false)
  have p1 : LocalBinary.probe linkedBase a b u = true :=
    (LocalBinary.probe_iff linked_base_width a b u).mpr ⟨fun n => n == 2 || n == 3,by decide⟩
  have p2 : LocalBinary.probe linkedBase a u b = true :=
    (LocalBinary.probe_iff linked_base_width a u b).mpr ⟨fun n => n == 1,by decide⟩
  have p3 : LocalBinary.probe linkedBase b u a = true :=
    (LocalBinary.probe_iff linked_base_width b u a).mpr ⟨fun n => n == 0,by decide⟩
  have p4 : LocalBinary.probe linkedBase a b v = true :=
    (LocalBinary.probe_iff linked_base_width a b v).mpr ⟨fun _ => false,by decide⟩
  have p5 : LocalBinary.probe linkedBase a v b = true :=
    (LocalBinary.probe_iff linked_base_width a v b).mpr ⟨fun n => n == 1 || n == 2 || n == 3,by decide⟩
  have p6 : LocalBinary.probe linkedBase b v a = true :=
    (LocalBinary.probe_iff linked_base_width b v a).mpr ⟨fun n => n == 0 || n == 2 || n == 3,by decide⟩
  intro row seen
  change row ∈ [[a,b,u],[a,b,v]] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl
  · simp [LocalBinary.tryRow,LocalBinary.shorten,p1,p2,p3]
  · simp [LocalBinary.tryRow,LocalBinary.shorten,p4,p5,p6]

theorem linked_local_then_joint :
    (LocalBinary.saturate linkedExample).2 = linkedRows ∧
      (saturate (LocalBinary.saturate linkedExample)).2 = [] := by
  have initial : LocalBinary.start linkedExample = (linkedBase,linkedRows) := by decide
  have fixed : LocalBinary.Fixed (LocalBinary.start linkedExample) := initial.symm ▸ linked_local_fixed
  rw [LocalBinary.saturate_of_fixed _ fixed,initial]
  exact ⟨rfl,clears_ready _ linked_base_width linked_ready⟩

end CanonicalResidual.BinaryPairScan

#print axioms CanonicalResidual.BinaryPairScan.clears_ready
#print axioms CanonicalResidual.BinaryPairScan.linked_local_then_joint
