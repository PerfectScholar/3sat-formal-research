import ResidualCNFParityEliminationIsolatedTrianglesDecode

/-! Compile the ordered row merger to a bounded left-to-right buffer. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encObservedRow := encPair encBool BatchBinary.encRow
abbrev encObservedRows := encList encObservedRow

private abbrev Held := Clause Nat × Option (Clause Nat)
private abbrev Pending := Option Held
private abbrev State := Pending × CNF Nat

private def pushHeld (output : CNF Nat) (c : Clause Nat) (held : Held) : State :=
  held.2.elim (some (held.1,some c),output) fun b => (none,(held.1 ++ b ++ c) :: output)

private def push (state : State) (item : ObservedRow) : State :=
  state.1.elim (if item.1 then (some (item.2,none),state.2) else (none,item.2 :: state.2))
    (pushHeld state.2 item.2)

private def buffered (p : Pending) : List ObservedRow :=
  p.elim [] fun h => (true,h.1) :: h.2.elim [] (fun c => [(false,c)])

private def continuation (s : State) (rest : List ObservedRow) : CNF Nat :=
  s.2.reverse ++ merge (buffered s.1 ++ rest)

private theorem push_continuation (s : State) (r : ObservedRow) (rest : List ObservedRow) :
    continuation (push s r) rest = continuation s (r :: rest) := by
  rcases s with ⟨pend,out⟩
  rcases r with ⟨flag,row⟩
  cases pend with
  | none => cases flag <;> simp [push,continuation,buffered,merge,List.append_assoc]
  | some held =>
    rcases held with ⟨first,second⟩
    cases second with
    | none =>
      cases rest with
      | nil => cases flag <;> rfl
      | cons next tail => rcases next with ⟨bit,clause⟩; cases flag <;> cases bit <;> rfl
    | some last =>
      cases flag <;> simp [push,pushHeld,continuation,buffered,merge,List.append_assoc]

private theorem fold_continuation (rows : List ObservedRow) (s : State) (rest : List ObservedRow) :
    continuation (rows.foldl push s) rest = continuation s (rows ++ rest) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rows ih =>
    rw [List.foldl_cons,ih,push_continuation,List.cons_append]

private def pendingRows (p : Pending) : CNF Nat := p.elim [] fun h => h.1 :: h.2.toList

private def finish (s : State) : CNF Nat := s.2.reverse ++ pendingRows s.1

private theorem finish_continuation (s : State) : finish s = continuation s [] := by
  rcases s with ⟨p,out⟩
  cases p with
  | none => rfl
  | some h => rcases h with ⟨a,b⟩; cases b <;> rfl

private theorem merge_fold (rows : List ObservedRow) : finish (rows.foldl push (none,[])) = merge rows := by
  rw [finish_continuation,fold_continuation,List.append_nil]
  rfl

private abbrev encClause := BatchBinary.encRow
private abbrev encHeld := encPair encClause (encOption encClause)
private abbrev encPending := encOption encHeld
private abbrev encState := encPair encPending encCNF
private abbrev encStep := encPair encState encObservedRow
private abbrev encWithHeld := encPair (encPair encCNF encClause) encHeld

private theorem pushHeld_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Held => pushHeld p.1.1 p.1.2 p.2)
      encWithHeld encState := by
  let base := fst (encPair encCNF encClause) encHeld
  let held := snd (encPair encCNF encClause) encHeld
  have store := ((optionSome encHeld).comp (held.fst'.prod ((optionSome encClause).comp base.snd'))).prod base.fst'
  let saved := fst encWithHeld encClause
  let last := snd encWithHeld encClause
  have join := listAppend' (listAppend' saved.snd'.fst' last) saved.fst'.snd'
  have flush := (const (encOut := encPending) none).prod (cons' join saved.fst'.fst')
  exact optionElimWithInput (body := fun (p : (CNF Nat × Clause Nat) × Held) b =>
    (none,(p.2.1 ++ b ++ p.1.2) :: p.1.1)) held.snd' store flush

set_option maxHeartbeats 950000 in
private theorem push_poly :
    ComputableInPolyTime (fun p : State × ObservedRow => push p.1 p.2) encStep encState := by
  let state := fst encState encObservedRow
  let item := snd encState encObservedRow
  have hold := ((optionSome encHeld).comp (item.snd'.prod (const (encOut := encOption encClause) none))).prod state.snd'
  have emit := (const (encOut := encPending) none).prod (cons' item.snd' state.snd')
  let call := fst encStep encHeld
  let held := snd encStep encHeld
  have packed := (call.fst'.snd'.prod call.snd'.snd').prod held
  have resume := pushHeld_poly.comp packed
  exact optionElimWithInput (body := fun (p : State × ObservedRow) h => pushHeld p.1.2 p.2.2 h)
    state.fst' (item.fst'.ite hold emit) resume

private theorem row_append_size (a b : Clause Nat) :
    (encClause (a ++ b)).length = (encClause a).length + (encClause b).length := by
  simp [encClause, BatchBinary.encRow,encList_append]

private theorem formula_cons_size (r : Clause Nat) (f : CNF Nat) :
    (encCNF (r :: f)).length = 2 * (encClause r).length + 1 + (encCNF f).length := by
  change (encList encClause (r :: f)).length = _
  rw [encList_cons,List.length_append,length_frame]
  rfl

private theorem push_growth (s : State) (r : ObservedRow) :
    (encState (push s r)).length ≤ (encState s).length + 4 * (encObservedRow r).length + 6 := by
  rcases s with ⟨p,g⟩
  rcases r with ⟨flag,c⟩
  have read : (encClause c).length ≤ (encObservedRow (flag,c)).length := by
    simp only [encObservedRow,length_encPair,encClause]
    omega
  cases p with
  | none =>
    cases flag <;>
      simp only [push,Option.elim_none,Bool.false_eq_true,↓reduceIte,encState,encPending,encHeld,encObservedRow,
        length_encPair,encOption_none,encOption_some,List.length_cons,List.length_nil,formula_cons_size,encClause] at * <;> omega
  | some h =>
    rcases h with ⟨a,b⟩
    cases b <;>
      simp only [push,pushHeld,Option.elim_none,Option.elim_some,encState,encPending,encHeld,encObservedRow,length_encPair,
        encOption_none,encOption_some,List.length_cons,List.length_nil,formula_cons_size,row_append_size,encClause] at * <;> omega

attribute [local irreducible] push

set_option maxHeartbeats 1000000 in
private theorem fold_poly : ComputableInPolyTime (fun rows : List ObservedRow => rows.foldl push (none,[]))
    encObservedRows encState := by
  let ctx := encPair encObservedRows encState
  have args := (fst ctx encObservedRow).snd'.prod (snd ctx encObservedRow)
  have step := push_poly.comp args
  refine foldlWithInput_of_bounded_growth (encA := encObservedRow) (encL := encObservedRows) (encB := encState)
    (list := id) (step := fun (_ : List ObservedRow) => push)
    (growth := fun rows => 4 * (encObservedRows rows).length + 6) (const (none,[]))
    ⟨id',step,inferInstance,inferInstance⟩ ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 6),?_⟩
  intro rows state row used
  have one : (encObservedRow row).length ≤ (encObservedRows rows).length := length_le_encList_of_mem _ used
  have base := push_growth state row
  omega

private theorem pendingRows_poly : ComputableInPolyTime pendingRows encPending encCNF := by
  have pack := cons' (snd (encOption encClause) encClause) (const ([] : CNF Nat))
  have trailing : ComputableInPolyTime (Option.toList : Option (Clause Nat) → CNF Nat) (encOption encClause) encCNF := by
    have compiled := optionElimWithInput (body := fun (_ : Option (Clause Nat)) (c : Clause Nat) => [c]) id' (const []) pack
    exact compiled.of_enc_eq (fun o => by cases o <;> rfl)
  let held := snd encPending encHeld
  have both := cons' held.fst' (trailing.comp held.snd')
  exact optionElimWithInput (body := fun (_ : Pending) (h : Held) => h.1 :: h.2.toList) id' (const []) both

private theorem finish_poly : ComputableInPolyTime finish encState encCNF := by
  have reverse : ComputableInPolyTime (List.reverse : CNF Nat → CNF Nat) encCNF encCNF := by fun_prop
  exact listAppend' (reverse.comp (snd encPending encCNF)) (pendingRows_poly.comp (fst encPending encCNF))

theorem merge_poly : ComputableInPolyTime merge encObservedRows encCNF :=
  (finish_poly.comp fold_poly).of_enc_eq (fun rows => congrArg encCNF (merge_fold rows).symm)

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.merge_poly
