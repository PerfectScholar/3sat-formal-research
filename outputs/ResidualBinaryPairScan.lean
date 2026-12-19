import ResidualBinaryBatchEntry

/-! Search every ordered pair of distinct pending occurrences. -/
namespace CanonicalResidual.BinaryPairScan

open Cslib.Logic.PL

abbrev State := LocalBinary.State
abbrev Position := Nat × Nat

def eraseAt (rows : CNF Nat) (i : Nat) : CNF Nat :=
  rows.take i ++ rows.drop (i+1)

def positions (rows : CNF Nat) : List Position :=
  (List.range rows.length).flatMap fun i => (List.range (rows.length-1)).map (i,·)

def partition (rows : CNF Nat) (p : Position) : CNF Nat × CNF Nat :=
  let once := eraseAt rows p.1
  ([rows.getD p.1 [],once.getD p.2 []],eraseAt once p.2)

def inspect (s : State) (p : Position) : Option (CNF Nat) :=
  BatchBinary.run (s.1,(partition s.2 p).1)

def find (s : State) : Option Position :=
  (positions s.2).find? fun p => (inspect s p).isSome

def advance (s : State) : Option State :=
  (find s).bind fun p => (inspect s p).map fun g => (g,(partition s.2 p).2)

def Fixed (s : State) : Prop := ∀ p ∈ positions s.2, inspect s p = none

theorem positions_count (rows : CNF Nat) : (positions rows).length = rows.length*(rows.length-1) := by
  simp [positions,List.length_flatMap]

theorem mem_positions {rows : CNF Nat} {p : Position} :
    p ∈ positions rows ↔ p.1 < rows.length ∧ p.2 < rows.length-1 := by
  rcases p with ⟨i,j⟩
  simp [positions,List.mem_flatMap]

theorem partition_perm {rows : CNF Nat} {p : Position} (seen : p ∈ positions rows) :
    ((partition rows p).1 ++ (partition rows p).2).Perm rows := by
  obtain ⟨i, j⟩ := mem_positions.mp seen
  let once := eraseAt rows p.1
  have li : once.length = rows.length-1 := by
    simp only [once,eraseAt,← List.eraseIdx_eq_take_drop_succ,List.length_eraseIdx_of_lt i]
  have later : p.2 < once.length := li.symm ▸ j
  have first : (rows.getD p.1 [] :: once).Perm rows := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i,Option.getD_some]
    simpa only [once,eraseAt,← List.eraseIdx_eq_take_drop_succ] using List.getElem_cons_eraseIdx_perm i
  have second : (once.getD p.2 [] :: eraseAt once p.2).Perm once := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem later,Option.getD_some]
    simpa only [eraseAt,← List.eraseIdx_eq_take_drop_succ] using List.getElem_cons_eraseIdx_perm later
  exact (second.cons (rows.getD p.1 [])).trans first

theorem selected_mem {s : State} {p : Position} (seen : p ∈ positions s.2) :
    ∀ r ∈ (partition s.2 p).1, r ∈ s.2 := by
  intro r hr
  exact (partition_perm seen).mem_iff.mp (List.mem_append_left _ hr)

theorem remaining_mem {s : State} {p : Position} (seen : p ∈ positions s.2) :
    ∀ r ∈ (partition s.2 p).2, r ∈ s.2 := by
  intro r hr
  exact (partition_perm seen).mem_iff.mp (List.mem_append_right _ hr)

theorem find_iff_fixed (s : State) : find s = none ↔ Fixed s := by
  unfold find Fixed
  rw [List.find?_eq_none]
  constructor <;> intro h p seen
  · have absent := h p seen
    cases check : inspect s p <;> simp_all
  · simp [h p seen]

theorem advance_witness {s out : State} (move : advance s = some out) :
    ∃ p ∈ positions s.2, BatchBinary.run (s.1,(partition s.2 p).1) = some out.1 ∧
      (partition s.2 p).2 = out.2 := by
  cases h : find s with
  | none => simp [advance,h] at move
  | some p =>
    have seen : p ∈ positions s.2 := List.mem_of_find?_eq_some h
    cases g : inspect s p with
    | none => simp [advance,h,g] at move
    | some g' =>
      have eq : (g',(partition s.2 p).2) = out := by simpa [advance,h,g] using move
      subst out
      exact ⟨p,seen,g,rfl⟩

theorem advance_iff_fixed (s : State) : advance s = none ↔ Fixed s := by
  rw [← find_iff_fixed]
  cases h : find s with
  | none => simp [advance,h]
  | some p =>
    have good : (inspect s p).isSome = true :=
      List.find?_some (p := fun q : Position => (inspect s q).isSome) h
    cases check : inspect s p <;> simp_all [advance]

theorem eval_perm {f g : CNF Nat} (perm : f.Perm g) (x : Nat → Bool) : f.eval x = g.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun h r hr => h r (perm.mem_iff.mpr hr),fun h r hr => h r (perm.mem_iff.mp hr)⟩

theorem advance_spec {s out : State} (move : advance s = some out) :
    LocalBinary.Binary out.1 ∧ out.2.length + 2 = s.2.length ∧ out.2 ⊆ s.2 ∧
      ∀ x, (LocalBinary.output out).eval x = (LocalBinary.output s).eval x := by
  obtain ⟨p,seen,passed,rem⟩ := advance_witness move
  have binary := BatchBinary.run_sound passed
  have length := (partition_perm seen).length_eq
  have sorted : out.2.length + 2 = s.2.length := by
    simp only [List.length_append,partition,List.length_cons,List.length_nil,Nat.reduceAdd] at length
    change 2 + ((partition s.2 p).2).length = s.2.length at length
    rw [rem] at length
    omega
  refine ⟨binary.1,sorted,fun r hr => remaining_mem seen r (rem.symm ▸ hr),?_⟩
  intro x
  have point := BatchBinary.run_in_context passed (partition s.2 p).2 x
  rw [rem] at point
  unfold LocalBinary.output
  calc
    CNF.eval x (out.1 ++ out.2) = CNF.eval x ((s.1 ++ (partition s.2 p).1) ++ out.2) := point
    _ = CNF.eval x (s.1 ++ ((partition s.2 p).1 ++ (partition s.2 p).2)) := by rw [List.append_assoc,rem]
    _ = CNF.eval x (s.1 ++ s.2) := eval_perm ((partition_perm seen).append_left s.1) x

abbrev Flagged := Bool × State

def step (t : Flagged) : Flagged :=
  if t.1 then t else
    match advance t.2 with
    | none => (true,t.2)
    | some next => (false,next)

def saturate (s : State) : State := (step^[s.2.length+1] (false,s)).2

private theorem step_semantics (t : Flagged) (width : LocalBinary.Binary t.2.1) :
    LocalBinary.Binary (step t).2.1 ∧ (step t).2.2 ⊆ t.2.2 ∧
      ∀ x, (LocalBinary.output (step t).2).eval x = (LocalBinary.output t.2).eval x := by
  rcases t with ⟨done,s⟩
  cases done
  · cases move : advance s with
    | none => exact ⟨by simpa [step,move] using width,by simp [step,move],by simp [step,move]⟩
    | some out =>
      have ⟨safe,_,sub,exact_⟩ := advance_spec move
      simpa [step,move] using And.intro safe (And.intro sub exact_)
  · exact ⟨width,by simp [step],by simp [step]⟩

theorem saturate_preserves (s : State) (width : LocalBinary.Binary s.1) :
    LocalBinary.Binary (saturate s).1 ∧ (saturate s).2 ⊆ s.2 ∧
      ∀ x, (LocalBinary.output (saturate s)).eval x = (LocalBinary.output s).eval x := by
  have lift (k : Nat) : LocalBinary.Binary ((step^[k] (false,s)).2).1 ∧
      ((step^[k] (false,s)).2).2 ⊆ s.2 ∧
      ∀ x, (LocalBinary.output (step^[k] (false,s)).2).eval x = (LocalBinary.output s).eval x := by
    induction k with
    | zero => exact ⟨width,fun _ h => h,fun _ => rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have step' := step_semantics _ ih.1
      exact ⟨step'.1,fun _ used => ih.2.1 (step'.2.1 used),fun x => (step'.2.2 x).trans (ih.2.2 x)⟩
  exact lift _

theorem iterate_frozen (fuel : Nat) (s : State) : step^[fuel] (true,s) = (true,s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [Function.iterate_succ_apply',ih,step]

private theorem fixed_after (fuel : Nat) (s : State) (enough : s.2.length < fuel) :
    Fixed (step^[fuel] (false,s)).2 := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases found : advance s with
    | none =>
      have frozen : step (false,s) = (true,s) := by simp [step,found]
      rw [frozen,iterate_frozen]
      exact (advance_iff_fixed s).mp found
    | some out =>
      have next : step (false,s) = (false,out) := by simp [step,found]
      rw [next]
      exact ih out (by have d := (advance_spec found).2.1; omega)

theorem saturate_fixed (s : State) : Fixed (saturate s) := fixed_after _ _ (Nat.lt_succ_self _)

def chargedRounds : Nat → Flagged → Nat
  | 0, _ => 0
  | n+1, t => (if t.1 then 0 else 1) + chargedRounds n (step t)

theorem frozen_cost (s : State) (n : Nat) : chargedRounds n (true,s) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chargedRounds,step,ih]

theorem charged_rounds (s : State) (n : Nat) :
    chargedRounds n (false,s) ≤ s.2.length / 2 + 1 := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases found : advance s with
    | none => simp [chargedRounds,step,found,frozen_cost]
    | some out =>
      have remaining := ih out
      have len := (advance_spec found).2.1
      have divided : s.2.length / 2 = out.2.length / 2 + 1 := by omega
      simp [chargedRounds,step,found,divided]
      omega

end CanonicalResidual.BinaryPairScan

#print axioms CanonicalResidual.BinaryPairScan.advance_spec
#print axioms CanonicalResidual.BinaryPairScan.saturate_preserves
#print axioms CanonicalResidual.BinaryPairScan.saturate_fixed
#print axioms CanonicalResidual.BinaryPairScan.charged_rounds
