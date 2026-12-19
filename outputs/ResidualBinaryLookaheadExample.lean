import ResidualBinaryLookaheadReady
import ResidualGuardCycle

/-! A global switch can occur only in the binary background. -/
namespace CanonicalResidual.BinaryLookahead

open Cslib.Logic.PL Cslib.Complexity

def guardName (n i : Nat) : Nat := n + 1 + i

private def wires (n i : Nat) : CNF Nat :=
  [[(0,false),(guardName n i,true)],[(0,true),(guardName n i,false)]]

def ties (n : Nat) : CNF Nat := (List.range n).flatMap (wires n)

private def guardedEdge (n i : Nat) : CNF Nat :=
  (GuardCycle.edge n i).map fun tail => (guardName n i,false) :: tail

def maskedRows (n : Nat) : CNF Nat := (List.range n).flatMap (guardedEdge n)

def masked (n : Nat) : CNF Nat := ties n ++ maskedRows n

private theorem ties_len (n : Nat) : ∀ r ∈ ties n, r.length = 2 := by
  intro r hr
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
  simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem rows_len (n : Nat) : ∀ r ∈ maskedRows n, r.length = 3 := by
  intro r hr
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
  by_cases h : i+1 < n <;> simp [guardedEdge,GuardCycle.edge,h] at used <;>
    rcases used with rfl | rfl <;> rfl

theorem masked_split (n : Nat) : LocalBinary.start (masked n) = (ties n,maskedRows n) := by
  have base (r : Clause Nat) (used : r ∈ ties n) : LocalBinary.isBinary r = true := by
    simp [LocalBinary.isBinary,ties_len n r used]
  have pending (r : Clause Nat) (used : r ∈ maskedRows n) : LocalBinary.isBinary r = false := by
    simp [LocalBinary.isBinary,rows_len n r used]
  have baseKeep : (ties n).filter LocalBinary.isBinary = ties n := List.filter_eq_self.mpr base
  have baseDrop : (ties n).filter (fun r => !LocalBinary.isBinary r) = [] :=
    List.filter_eq_nil_iff.mpr (by intro r hr; simp [base r hr])
  have todoDrop : (maskedRows n).filter LocalBinary.isBinary = [] :=
    List.filter_eq_nil_iff.mpr (by intro r hr; simp [pending r hr])
  have todoKeep : (maskedRows n).filter (fun r => !LocalBinary.isBinary r) = maskedRows n :=
    List.filter_eq_self.mpr (by intro r hr; simp [pending r hr])
  simp only [LocalBinary.start,masked,List.filter_append,baseKeep,baseDrop,todoDrop,todoKeep,
    List.nil_append,List.append_nil]

private theorem wire_mem {n i : Nat} (hi : i < n) {r : Clause Nat} (hr : r ∈ wires n i) :
    r ∈ ties n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩

private theorem tied {n i : Nat} (hi : i < n) {x : Nat → Bool} (hx : (ties n).eval x = true) :
    x (guardName n i) = x 0 := by
  have pos : Clause.eval x [(0,false),(guardName n i,true)] = true :=
    (CNF.eval_eq_true_iff _ _).mp hx _ (wire_mem hi (by simp [wires]))
  have neg : Clause.eval x [(0,true),(guardName n i,false)] = true :=
    (CNF.eval_eq_true_iff _ _).mp hx _ (wire_mem hi (by simp [wires]))
  cases q : x 0 <;> simp_all [Clause.eval_cons,Literal.eval]

private theorem phase_masked_ready (n : Nat) (b : Bool) :
    Ready (LocalBinary.start (pin (masked n) 0 b)) := by
  have split : LocalBinary.start (pin (masked n) 0 b) = (pin (ties n) 0 b,maskedRows n) := by
    have splitPinned (f : CNF Nat) (v : Nat) : LocalBinary.start (pin f v b) =
        (pin (LocalBinary.start f).1 v b,(LocalBinary.start f).2) := by
      simp [pin,LocalBinary.start,LocalBinary.isBinary]
    rw [splitPinned,masked_split]
  rw [split]
  intro r hr
  obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail,_,same⟩ := List.mem_map.mp used
  refine ⟨rows_len n r hr,(guardName n i,false),?_,b,?_⟩
  · rw [← same]
    exact List.mem_cons_self
  · intro x hx
    have info := (pin_eval ..).mp hx
    exact (tied (List.mem_range.mp hi) info.2).trans info.1

private theorem masked_model (n : Nat) : (masked n).eval (fun _ => false) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro r hr
  rcases List.mem_append.mp hr with binary | ternary
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp binary
    simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp [Clause.eval_cons]
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp ternary
    obtain ⟨tail,_,rfl⟩ := List.mem_map.mp used
    simp [Clause.eval_cons]

theorem masked_lookahead {n : Nat} (positive : 0 < n) :
    tryLook (masked n) = some true := by
  have zero : 0 ∈ (masked n).vars :=
    CNF.mem_vars.mpr ⟨[(0,false),(guardName n 0,true)],
      List.mem_append_left _ (wire_mem positive (by simp [wires])),false,by simp⟩
  have available := scan_answers_ready zero (phase_masked_ready n)
  have shaped : widthTest (masked n) = true := by
    apply List.all_eq_true.mpr
    intro r used
    rcases List.mem_append.mp used with first | last
    · simp [ties_len _ _ first]
    · simp [rows_len _ _ last]
  have witness : (masked n).Satisfiable := ⟨fun _ => false,masked_model _⟩
  cases answer : scan (masked n) with
  | none => simp [answer] at available
  | some value =>
    have yes := (scan_sound answer).mpr witness
    simp [tryLook,shaped,answer,yes]

theorem masked_no_common {n : Nat} (large : 4 ≤ n) :
    CommonPivot.tryCommon (masked n) = none := by
  have row (i : Nat) (hi : i+1 < n) :
      [(guardName n i,false),(i+1,false),(i+2,true)] ∈ maskedRows n := by
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr (by omega),by simp [guardedEdge,GuardCycle.edge,hi]⟩
  have absent : CommonPivot.find (maskedRows n) = none := by
    cases h : CommonPivot.find (maskedRows n) with
    | none => rfl
    | some l =>
      have each := (CommonPivot.common_iff ..).mp (CommonPivot.find_sound h)
      obtain ⟨a,ha,eq⟩ := each _ (row 0 (by omega))
      obtain ⟨b,hb,eq'⟩ := each _ (row 2 (by omega))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp [guardName] at eq eq' <;> omega
  unfold CommonPivot.tryCommon CommonPivot.tryPivot
  rw [masked_split]
  simp [absent]

end CanonicalResidual.BinaryLookahead

#print axioms CanonicalResidual.BinaryLookahead.masked_lookahead
#print axioms CanonicalResidual.BinaryLookahead.masked_no_common
