import AffineConditionalSyndromeSharedTreeProgram

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

abbrev ProgramInput := Params × Tape

private abbrev U := encUnary
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev OS := encOption S
private abbrev L := encList OS
private abbrev P := encPair U W
private abbrev O := encInstruction
private abbrev Q := encPair P encTape
private abbrev M := encPair encTape L
private abbrev X := encPair P (encPair O L)
private abbrev Y := encPair X S
private abbrev Reply := encOption encBool

private abbrev pop := tail (encA := OS) (encL := L)
private abbrev peek := headD (encA := OS) (encL := L) none

attribute [local irreducible] limit in
private theorem merge_poly :
    ComputableInPolyTime (fun x : Params × Instruction × Stack =>
      Instruction.merge x.1 x.2.1.2 x.2.2) X OS := by
  let earlier := fst X S
  let stack := (snd P (encPair O L)).snd'
  let left := peek.comp (pop.comp stack)
  let right := peek.comp (stack.comp earlier)
  let base := (fst Y S).fst'
  let p := base.fst'
  let outside := base.snd'.fst'.snd'
  let args := p.fst'.prod (p.snd'.prod ((fst Y S).snd'.prod ((snd Y S).prod outside)))
  have inner := optionElimWithInput
    (body := fun (x : (Params × Instruction × Stack) × Options) r =>
      limit x.1.1.1 x.1.1.2 x.2 r x.1.2.1.2) right (const none) (limit_poly.comp args)
  have both := optionElimWithInput
    (body := fun (x : Params × Instruction × Stack) l =>
      (x.2.2.headD none).elim none (fun r => limit x.1.1 x.1.2 l r x.2.1.2))
    left (const none) inner
  apply both.of_enc_eq
  intro x
  change OS (Instruction.merge x.1 x.2.1.2 x.2.2) =
    OS ((x.2.2.tail.headD none).elim none fun l =>
      (x.2.2.headD none).elim none fun r => limit x.1.1 x.1.2 l r x.2.1.2)
  unfold Instruction.merge
  cases x.2.2.tail.headD none <;> cases x.2.2.headD none <;> rfl

attribute [local irreducible] Instruction.merge limit in
private theorem perform_poly :
    ComputableInPolyTime (fun x : Params × Instruction × Stack =>
      Instruction.perform x.1 x.2.2 x.2.1) X L := by
  let data := snd P (encPair O L)
  let stack := data.snd'
  let code := data.fst'.fst'
  let skip := cons' merge_poly (pop.comp (pop.comp stack))
  let env := fst X S
  let p := env.fst'
  let start := cons' ((bitsReplicate false).comp (length_bits.comp p.snd'))
    (const ([] : Options))
  let args := p.fst'.prod (p.snd'.prod (start.prod ((snd X S).prod env.snd'.fst'.snd')))
  let push := cons' (limit_poly.comp args) (stack.comp env)
  apply (optionElimWithInput
    (body := fun (x : Params × Instruction × Stack) row =>
      limit x.1.1 x.1.2 [zeroWord x.1.2] row x.2.1.2 :: x.2.2)
    code skip push).of_enc_eq
  intro x
  unfold Instruction.perform
  cases x.2.1.1 <;> rfl

def cycle (p : Params) (st : Tape × Stack) : Tape × Stack :=
  match st.1 with
  | [] => st
  | op :: rest => (rest,Instruction.perform p st.2 op)

attribute [local irreducible] Instruction.perform in
private theorem cycle_poly :
    ComputableInPolyTime (fun q : Params × (Tape × Stack) => cycle q.1 q.2) (encPair P M) M := by
  let input := encPair P M
  let env := fst input O
  let remain := env.snd'.fst'
  let stack := env.snd'.snd'
  let hd := (head? (encL := encTape) O).comp (snd P M).fst'
  let rest := (tail (encA := O) (encL := encTape)).comp remain
  let advance := perform_poly.comp (env.fst'.prod ((snd input O).prod stack))
  apply (optionElimWithInput (body := fun (q : Params × (Tape × Stack)) op =>
    (q.2.1.tail,Instruction.perform q.1 q.2.2 op))
    hd (snd P M) (rest.prod advance)).of_enc_eq
  rintro ⟨p,todo,stack⟩
  cases todo <;> rfl

private def GoodCell (p : Params) (cell : Option Options) : Prop :=
  ∀ rows, cell = some rows → rows.length ≤ p.1 ∧ ∀ w ∈ rows, w.length = p.2.length

private theorem goodLimit (p : Params) (left right : Options) (outside : Blocks) :
    GoodCell p (limit p.1 p.2 left right outside) := by
  intro rows eq
  obtain ⟨rfl,small⟩ := limit_some eq
  exact ⟨small,fun _ => advance_width⟩

private theorem goodMerge (p : Params) (outside : Blocks) (stack : Stack) :
    GoodCell p (Instruction.merge p outside stack) := by
  unfold Instruction.merge
  cases stack.tail.headD none with
  | none => simp [GoodCell]
  | some left =>
    cases stack.headD none with
    | none => simp [GoodCell]
    | some right => exact goodLimit p left right outside

private def valid (q : ProgramInput) (st : Tape × Stack) : Prop :=
  st.1.Sublist q.2 ∧ st.1.length + st.2.length ≤ q.2.length ∧
    ∀ cell ∈ st.2, GoodCell q.1 cell

private theorem valid_step {q : ProgramInput} {st : Tape × Stack} (ok : valid q st) :
    valid q (cycle q.1 st) := by
  obtain ⟨todo,stack⟩ := st
  cases todo with
  | nil => exact ok
  | cons op rest =>
    obtain ⟨remaining,size,good⟩ := ok
    change valid q (rest,Instruction.perform q.1 stack op)
    refine ⟨(List.sublist_cons_self _ _).trans remaining,?_,?_⟩
    · cases field : op.1 with
      | none =>
        have tailSize (s : Stack) : s.tail.length ≤ s.length := by
          cases s <;> simp
        have shrink : stack.tail.tail.length ≤ stack.length := (tailSize _).trans (tailSize _)
        simp only [Instruction.perform,field,List.length_cons]
        simp only [List.length_cons] at size
        omega
      | some row =>
        simp only [Instruction.perform,field,List.length_cons]
        simp only [List.length_cons] at size
        omega
    · intro cell used
      cases field : op.1 with
      | none =>
        simp only [Instruction.perform,field,List.mem_cons] at used
        rcases used with rfl | tailUsed
        · exact goodMerge q.1 op.2 stack
        · exact good _ (List.mem_of_mem_tail (List.mem_of_mem_tail tailUsed))
      | some row =>
        simp only [Instruction.perform,field,List.mem_cons] at used
        rcases used with rfl | old
        · exact goodLimit q.1 [zeroWord q.1.2] row op.2
        · exact good _ old

private theorem valid_run (q : ProgramInput) (i : Nat) :
    valid q ((cycle q.1)^[i] (q.2,[])) := by
  induction i with
  | zero => simp [valid]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact valid_step ih

private theorem stateSize (q : ProgramInput) (st : Tape × Stack) (ok : valid q st) :
    (M st).length ≤ 2 * (Q q).length + 1 +
      (Q q).length * (2 * ((Q q).length * (2 * (Q q).length + 1) + 1) + 1) := by
  let n := (Q q).length
  have input : (encTape q.2).length ≤ n := length_le_encPair_right P encTape q
  have left : (encTape st.1).length ≤ n :=
    (length_encList_sublist encInstruction ok.1).trans input
  have pSize := length_le_encPair_left P encTape q
  have cap : q.1.1 ≤ n := by
    have d := (length_le_encPair_left U W q.1).trans pSize
    simpa only [encUnary_apply,List.length_replicate] using d
  have word : q.1.2.length ≤ n := (length_le_encPair_right U W q.1).trans pSize
  have count : st.2.length ≤ n :=
    (show st.2.length ≤ q.2.length from by have := ok.2.1; omega).trans
      ((SizedListEncoding.length_le (encA := encInstruction) (encL := encTape) q.2).trans input)
  have cells : ∀ cell ∈ st.2, (OS cell).length ≤ n * (2*n+1) + 1 := by
    intro cell used
    cases h : cell with
    | none => simp
    | some rows =>
      obtain ⟨number,width⟩ := ok.2.2 cell used rows h
      have size := length_encList_le W rows (b := q.1.2.length) (fun x hx => by rw [encBits_apply,width x hx])
      have wideBound : 2*q.1.2.length+1 ≤ 2*n+1 := by omega
      have full := size.trans (Nat.mul_le_mul (number.trans cap) wideBound)
      simp only [encOption_some,List.length_cons]
      exact Nat.add_le_add_right full 1
  have total : (L st.2).length ≤ n*(2*(n*(2*n+1)+1)+1) := (length_encList_le OS _ cells).trans
    (Nat.mul_le_mul_right (2*(n*(2*n+1)+1)+1) count)
  rw [length_encPair]
  change 2*(encTape st.1).length+1+(L st.2).length ≤ 2*n+1+n*(2*(n*(2*n+1)+1)+1)
  omega

theorem cycle_fold (p : Params) (tape : Tape) (stack : Stack) :
    (((cycle p)^[tape.length]) (tape,stack)).2 = tape.foldl (Instruction.perform p) stack := by
  induction tape generalizing stack with
  | nil => rfl
  | cons op rest ih =>
    rw [List.length_cons,Function.iterate_succ_apply,cycle,List.foldl_cons,ih]

def execute (q : ProgramInput) : Option Bool :=
  ((q.2.foldl (Instruction.perform q.1) []).headD none).map (fun rows => rows.contains q.1.2)

theorem execute_tree (p : Params) (tree : Tree) :
    execute (p,tree.emit []) = tree.attempt p.1 p.2 := by
  simp only [execute,Tree.emit_fold,Tree.attempt,List.headD_cons]

theorem execute_poly : ComputableInPolyTime execute Q Reply := by
  let param := fst P encTape
  let tape := snd P encTape
  have size : PolyBounded (fun q : ProgramInput => (Q q).length)
      (fun q => 2*(Q q).length+1+(Q q).length*(2*((Q q).length*(2*(Q q).length+1)+1)+1)) := by
    let n : PolyBounded (fun q : ProgramInput => (Q q).length) (fun q => (Q q).length) := PolyBounded.self
    let a := ((PolyBounded.const 2).mul n).add (.const 1)
    exact a.add (n.mul (((PolyBounded.const 2).mul ((n.mul a).add (.const 1))).add (.const 1)))
  let run := iterateWith param ((length_list O).comp tape) (tape.prod (const ([] : Stack)))
    cycle_poly size (fun q i _ => stateSize q _ (valid_run q i))
  let ctx := fst Q S
  let decision := contains (snd Q S) (param.snd'.comp ctx)
  have yes : ComputableInPolyTime (fun p : ProgramInput × Options => some (p.2.contains p.1.1.2))
      (encPair Q S) Reply := (optionSome encBool).comp decision
  let finish := optionElimWithInput (body := fun (q : ProgramInput) rows => some (rows.contains q.1.2))
    (peek.comp run.snd') (const none) yes
  apply finish.of_enc_eq
  intro q
  apply congrArg Reply
  change Option.map (fun rows => rows.contains q.1.2) ((q.2.foldl (Instruction.perform q.1) []).headD none) =
    (((cycle q.1)^[q.2.length] (q.2,[])).2.headD none).elim none (fun rows => some (rows.contains q.1.2))
  rw [cycle_fold]
  cases (q.2.foldl (Instruction.perform q.1) []).headD none <;> rfl

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree
