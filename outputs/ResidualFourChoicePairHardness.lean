import ResidualFourChoiceClauseInputSelection

/-! A pair of individually extendible occurrences can activate an arbitrary
    width-three formula. All output rows are linked to the activation row. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (actual)

def sourceName (x : Nat) : Nat := 2*x+6
def auxName (i : Nat) : Nat := 2*i+5

def liftLiteral (l : Literal Nat) : Literal Nat := (sourceName l.1,l.2)

def control : Clause Nat := [(1,false),(2,false),(0,true)]

def selectors : CNF Nat := [[(1,true),(3,true)],[(2,true),(4,true)],control]

def firstRow (q : Clause Nat × Nat) : Clause Nat :=
  (0,false)::(auxName q.2,true)::((q.1.take 1).map liftLiteral)

def secondRow (q : Clause Nat × Nat) : Clause Nat :=
  (auxName q.2,false)::((q.1.drop 1).map liftLiteral)

def guardRows (q : Clause Nat × Nat) : CNF Nat := [firstRow q,secondRow q]

def raw (f : CNF Nat) : CNF Nat := selectors ++ f.zipIdx.flatMap guardRows

theorem raw_length (f : CNF Nat) : (raw f).length = 2*f.length+3 := by
  have pack (qs : List (Clause Nat × Nat)) : (qs.flatMap guardRows).length = 2*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih => simp [guardRows,ih,Nat.mul_add,Nat.add_comm]; omega
  simp [raw,selectors,pack,Nat.add_comm]; omega

theorem raw_width (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ raw f, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with leading | suffix
  · simp [selectors,control] at leading
    rcases leading with rfl | rfl | rfl <;> decide
  · obtain ⟨⟨c,i⟩,loc,inRows⟩ := List.mem_flatMap.mp suffix
    have cap := width c (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp loc))
    simp only [guardRows,List.mem_cons,List.not_mem_nil,or_false] at inRows
    rcases inRows with rfl | rfl
    · simp [firstRow]; omega
    · simp [secondRow]; omega

def OppositeLink (r s : Clause Nat) : Prop :=
  ∃ x b, (x,b) ∈ r ∧ (x,!b) ∈ s

theorem raw_conflict_connected (f : CNF Nat) (r : Clause Nat) (used : r ∈ raw f) :
    r = control ∨ OppositeLink r control ∨
      ∃ s ∈ raw f, OppositeLink r s ∧ OppositeLink s control := by
  rcases List.mem_append.mp used with leading | suffix
  · simp [selectors] at leading
    rcases leading with rfl | rfl | rfl
    · exact .inr (.inl ⟨1,true,by simp,by simp [control]⟩)
    · exact .inr (.inl ⟨2,true,by simp,by simp [control]⟩)
    · exact .inl rfl
  · obtain ⟨q,atQ,inRows⟩ := List.mem_flatMap.mp suffix
    have linked : OppositeLink (firstRow q) control :=
      ⟨0,false,by simp [firstRow],by simp [control]⟩
    simp only [guardRows,List.mem_cons,List.not_mem_nil,or_false] at inRows
    rcases inRows with rfl | rfl
    · exact .inr (.inl linked)
    · refine .inr (.inr ⟨firstRow q,List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨q,atQ,by simp [guardRows]⟩)),?_,linked⟩)
      exact ⟨auxName q.2,false,by simp [secondRow],by simp [firstRow]⟩

private theorem eval_lift (b : Nat → Bool) (r : Clause Nat) :
    Clause.eval b (r.map liftLiteral) = r.eval (fun n => b (sourceName n)) := by
  induction r with
  | nil => rfl
  | cons l r ih => cases l; simp [Clause.eval_cons,Literal.eval,liftLiteral,ih]

private theorem eval_cut (a : Nat → Bool) (r : Clause Nat) :
    (Clause.eval a (r.take 1) || Clause.eval a (r.drop 1)) = r.eval a := by
  simp only [Clause.eval,← List.any_append,List.take_append_drop]

def extension (f : CNF Nat) (a : Nat → Bool) (u v : Bool) (n : Nat) : Bool :=
  if n = 0 then u && v else if n = 1 then u else if n = 2 then v
  else if n ≤ 4 then true
  else if n%2 = 0 then a ((n-6)/2)
  else (u && v) && !(Clause.eval a (((f[(n-5)/2]?).getD []).take 1))

private theorem extension_source (f : CNF Nat) (a : Nat → Bool) (u v : Bool) (x : Nat) :
    extension f a u v (sourceName x) = a x := by
  have parity : (2*x+6)%2 = 0 := by omega
  have index : (2*x+6-6)/2 = x := by omega
  simp only [extension,sourceName,ite_eq_right (show 2*x+6 ≠ 0 by omega),
    ite_eq_right (show 2*x+6 ≠ 1 by omega),ite_eq_right (show 2*x+6 ≠ 2 by omega),
    ite_eq_right (show ¬ 2*x+6 ≤ 4 by omega),ite_eq_left parity,index]

private theorem extension_aux (f : CNF Nat) (a : Nat → Bool) (u v : Bool)
    {q : Clause Nat × Nat} (loc : q ∈ f.zipIdx) :
    extension f a u v (auxName q.2) = ((u && v) && !(Clause.eval a (q.1.take 1))) := by
  have row : f[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.mp loc
  have parity : (2*q.2+5)%2 ≠ 0 := by omega
  have index : (2*q.2+5-5)/2 = q.2 := by omega
  simp only [extension,auxName,ite_eq_right (show 2*q.2+5 ≠ 0 by omega),
    ite_eq_right (show 2*q.2+5 ≠ 1 by omega),ite_eq_right (show 2*q.2+5 ≠ 2 by omega),
    ite_eq_right (show ¬ 2*q.2+5 ≤ 4 by omega),ite_eq_right parity,index,row,Option.getD_some]

theorem guarded_extension (f : CNF Nat) (a : Nat → Bool) (u v : Bool)
    (accepted : (u && v) = true → f.eval a = true) :
    (raw f).eval (extension f a u v) = true := by
  let b := extension f a u v
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with leading | suffix
  · simp [selectors] at leading
    rcases leading with rfl | rfl | rfl
    · cases u <;> simp [Clause.eval_cons,Literal.eval,extension]
    · cases v <;> simp [Clause.eval_cons,Literal.eval,extension]
    · cases u <;> cases v <;> simp [control,Clause.eval_cons,Literal.eval,extension]
  · obtain ⟨q,loc,inRows⟩ := List.mem_flatMap.mp suffix
    have hv : b (auxName q.2) = ((u && v) && !(Clause.eval a (q.1.take 1))) :=
      extension_aux f a u v loc
    have proj : (fun n => b (sourceName n)) = a := funext (extension_source f a u v)
    have sourceEval (c : Clause Nat) : Clause.eval b (c.map liftLiteral) = c.eval a := by
      rw [eval_lift,proj]
    simp only [guardRows,List.mem_cons,List.not_mem_nil,or_false] at inRows
    rcases inRows with rfl | rfl
    · have gate : b 0 = (u && v) := by simp [b,extension]
      change ((b 0 == false) || ((b (auxName q.2) == true) ||
        Clause.eval b ((q.1.take 1).map liftLiteral))) = true
      rw [gate,hv,sourceEval]
      cases h : u && v <;> cases h' : Clause.eval a (q.1.take 1) <;> rfl
    · change ((b (auxName q.2) == false) || Clause.eval b ((q.1.drop 1).map liftLiteral)) = true
      rw [hv,sourceEval]
      cases on : u && v with
      | false => rfl
      | true =>
          have row : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp loc)
          have sat := (CNF.eval_eq_true_iff ..).mp (accepted on) _ row
          have split := (eval_cut a q.1).trans sat
          cases t : Clause.eval a (q.1.take 1)
          · have tail : Clause.eval a (q.1.drop 1) = true := by simpa [t] using split
            simpa [t] using tail
          · simp

theorem guarded_activate {f : CNF Nat} {b : Nat → Bool}
    (model : (raw f).eval b = true) (one : b 1 = true) (two : b 2 = true) :
    f.eval (fun x => b (sourceName x)) = true := by
  have rows := (CNF.eval_eq_true_iff ..).mp model
  have base := rows control (List.mem_append.mpr (.inl (by simp [selectors])))
  have on : b 0 = true := by simpa [control,Clause.eval_cons,Literal.eval,one,two] using base
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp used
  let q : Clause Nat × Nat := (r,i)
  have atQ : q ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
  have left := rows (firstRow q) (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨q,atQ,by simp [guardRows]⟩)))
  have right := rows (secondRow q) (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨q,atQ,by simp [guardRows]⟩)))
  rw [← eval_cut (fun x => b (sourceName x)) r]
  cases lit : b (auxName i) with
  | false =>
      change ((b 0 == false) || ((b (auxName i) == true) ||
        Clause.eval b ((r.take 1).map liftLiteral))) = true at left
      rw [on,lit,eval_lift] at left
      rw [Bool.or_eq_true]
      exact .inl left
  | true =>
      change ((b (auxName i) == false) || Clause.eval b ((r.drop 1).map liftLiteral)) = true at right
      rw [lit,eval_lift] at right
      rw [Bool.or_eq_true]
      exact .inr right

def checked (f : CNF Nat) : CNF Nat := if widthCheck f then f else [[]]

theorem checked_width (f : CNF Nat) : ∀ r ∈ checked f, r.length ≤ 3 := by
  by_cases yes : widthCheck f = true
  · simpa [checked,yes] using (widthCheck_exact f).mp yes
  · simp [checked,yes]

theorem checked_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ (checked f).Satisfiable := by
  by_cases yes : widthCheck f = true
  · have width := (widthCheck_exact f).mp yes
    change (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable ↔ _
    rw [checked,ite_eq_left yes,and_iff_right width]
  · have bad : ¬ ∀ r ∈ f, r.length ≤ 3 := fun h => yes ((widthCheck_exact f).mpr h)
    simp [ThreeSAT,checked,yes,bad,CNF.Satisfiable,CNF.eval_cons]

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness
