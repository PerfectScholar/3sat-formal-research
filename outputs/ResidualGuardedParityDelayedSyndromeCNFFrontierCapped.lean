import ResidualGuardedParityDelayedSyndromeCNFFrontierNative

/-! A unary budget controls the retained frontier table in the native machine. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Table)

abbrev BudgetInput := Nat × CNF Nat
abbrev encBudgetInput := encPair encUnary encCNF
private abbrev encOptionTable := encOption encTable
private abbrev State := CNF Nat × CNF Nat × Option Table
private abbrev encState := encPair encCNF (encPair encCNF encOptionTable)

def limitAdvance (cap : Nat) (p : Stage) : Option Table :=
  if p.2.1.length ≤ 3 then
    let t := advanceWith 3 p.1 p.2.1 p.2.2.1 p.2.2.2
    if (encTable t).length ≤ cap then some t else none
  else none

theorem limitAdvance_some {cap : Nat} {p : Stage} {t : Table} (ok : limitAdvance cap p = some t) :
    t = advance p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (encTable t).length ≤ cap := by
  unfold limitAdvance at ok
  split at ok
  · rename_i ternary
    dsimp only at ok
    split at ok
    · rename_i fits
      obtain rfl := (Option.some.inj ok).symm
      exact ⟨advanceWith_eq 3 _ _ _ _ ((fresh_length_le ..).trans ternary),fits⟩
    · cases ok
  · cases ok

private theorem limitAdvance_poly :
    ComputableInPolyTime (fun p : Nat × Stage => limitAdvance p.1 p.2)
      (encPair encUnary encStage) encOptionTable := by
  let p := snd encUnary encStage
  have result := (advanceWith_poly 3).comp p
  have width := unary_le' ((length_list BatchBinary.encLit).comp p.snd'.fst') (const 3)
  have fits := unary_le' ((encoding_length encTable).comp result) (fst encUnary encStage)
  exact (width.ite (fits.ite ((optionSome encTable).comp result) (const none)) (const none)).of_enc_eq
    (fun _ => by simp only [limitAdvance,Function.comp_apply,decide_eq_true_eq])

private def step (cap : Nat) (s : State) : State :=
  match s.2.1 with
  | [] => s
  | row :: rest => (s.1 ++ [row],rest,s.2.2.bind (fun ts => limitAdvance cap (s.1,row,rest,ts)))

private theorem step_poly :
    ComputableInPolyTime (fun p : Nat × State => step p.1 p.2) (encPair encUnary encState) encState := by
  let input := encPair encUnary encState
  let rowInput := encPair input encRow
  let p := fst input encRow
  let row := snd input encRow
  have dropFirst : ComputableInPolyTime (fun f : CNF Nat => f.tail) encCNF encCNF :=
    tail (encA := encRow) (encL := encList encRow)
  let rest := dropFirst.comp p.snd'.snd'.fst'
  let left := p.snd'.fst'
  let states := p.snd'.snd'.snd'
  let fixed := fst rowInput encTable
  let args := fixed.fst'.fst'.prod ((left.comp fixed).prod
    ((row.comp fixed).prod ((rest.comp fixed).prod (snd rowInput encTable))))
  have advanced : ComputableInPolyTime (fun q : (Nat × State) × Clause Nat =>
      (q.1.2.2.2).bind (fun ts => limitAdvance q.1.1 (q.1.2.1,q.2,q.1.2.2.1.tail,ts)))
      rowInput encOptionTable :=
    (optionElimWithInput
      (body := fun (q : (Nat × State) × Clause Nat) ts => limitAdvance q.1.1 (q.1.2.1,q.2,q.1.2.2.1.tail,ts))
      states (const none) (limitAdvance_poly.comp args)).of_enc_eq (fun q => by cases q.1.2.2.2 <;> rfl)
  have entered := (listAppend' left (cons' row (const []))).prod (rest.prod advanced)
  have firstRow : ComputableInPolyTime (fun f : CNF Nat => f.head?) encCNF (encOption encRow) :=
    ComputableInPolyTime.head? (encL := encList encRow) encRow
  let head := firstRow.comp (snd encUnary encState).snd'.fst'
  refine (optionElimWithInput
    (body := fun (q : Nat × State) row =>
      (q.2.1 ++ [row],q.2.2.1.tail,q.2.2.2.bind (fun ts =>
        limitAdvance q.1 (q.2.1,row,q.2.2.1.tail,ts))))
    head (snd encUnary encState) entered).of_enc_eq ?_
  rintro ⟨cap,left,right,ts⟩
  cases right <;> rfl

private def initial (f : CNF Nat) : State := ([],f,some [[]])

private theorem state_size (cap : Nat) (f : CNF Nat) (i : Nat) :
    let s := (step cap)^[i] (initial f)
    s.1 ++ s.2.1 = f ∧ (encOptionTable s.2.2).length ≤ cap+2 := by
  induction i with
  | zero =>
    refine ⟨rfl,?_⟩
    change 2 ≤ cap+2
    omega
  | succ i ih =>
    let s := (step cap)^[i] (initial f)
    obtain ⟨rows,table⟩ : s.1 ++ s.2.1 = f ∧ (encOptionTable s.2.2).length ≤ cap+2 := ih
    rw [Function.iterate_succ_apply']
    change (step cap s).1 ++ (step cap s).2.1 = f ∧ (encOptionTable (step cap s).2.2).length ≤ cap+2
    rcases s with ⟨left,right,ts⟩
    cases right with
    | nil => exact ⟨rows,table⟩
    | cons row rest =>
      refine ⟨by simpa only [step,List.append_assoc,List.singleton_append] using rows,?_⟩
      change (encOptionTable (ts.bind (fun ls => limitAdvance cap (left,row,rest,ls)))).length ≤ cap+2
      cases ts with
      | none => simp [encOption_none]
      | some ls =>
        simp only [Option.bind_some]
        cases h : limitAdvance cap (left,row,rest,ls) with
        | none => simp [encOption_none]
        | some out =>
          have fits := (limitAdvance_some h).2
          simp only [encOption_some,List.length_cons]
          omega

def runCapped (cap : Nat) (left : CNF Nat) (states : Table) : CNF Nat → Option Table
  | [] => some states
  | row :: rest => (limitAdvance cap (left,row,rest,states)).bind fun ts =>
      runCapped cap (left ++ [row]) ts rest

private theorem iterate_eq_run (cap : Nat) (left right : CNF Nat) (states : Option Table) :
    ((step cap)^[right.length] (left,right,states)).2.2 = states.bind (fun ts => runCapped cap left ts right) := by
  induction right generalizing left states with
  | nil => cases states <;> rfl
  | cons row rest ih =>
    rw [List.length_cons,Function.iterate_succ_apply,step,ih]
    cases states <;> simp [runCapped]

theorem runCapped_poly :
    ComputableInPolyTime (fun q : BudgetInput => runCapped q.1 [] [[]] q.2)
      encBudgetInput encOptionTable := by
  let f := snd encUnary encCNF
  let b := fst encUnary encCNF
  have init : ComputableInPolyTime (fun q : BudgetInput => initial q.2) encBudgetInput encState :=
    (const ([] : CNF Nat) (encOut := encCNF)).prod (f.prod (const (some ([[]] : Table))))
  have bound : PolyBounded (fun q : BudgetInput => (encBudgetInput q).length)
      (fun q => 3 * (encBudgetInput q).length + 4) :=
    ((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 4)
  have loop := iterateWith b ((length_list encRow).comp f) init step_poly bound (by
    intro q i _
    let s := (step q.1)^[i] (initial q.2)
    obtain ⟨rows,table⟩ : s.1 ++ s.2.1 = q.2 ∧ (encOptionTable s.2.2).length ≤ q.1+2 :=
      state_size q.1 q.2 i
    have maxRows := length_le_encPair_right encUnary encCNF q
    have cap := length_le_encPair_left encUnary encCNF q
    simp only [encUnary_apply,List.length_replicate] at cap
    change (encCNF q.2).length ≤ (encBudgetInput q).length at maxRows
    change q.1 ≤ (encBudgetInput q).length at cap
    have split : (encCNF s.1).length + (encCNF s.2.1).length = (encCNF q.2).length := by
      rw [← rows]
      change (encList encRow s.1).length + (encList encRow s.2.1).length =
        (encList encRow (s.1 ++ s.2.1)).length
      rw [encList_append,List.length_append]
    have len : 2 * (encCNF s.1).length + 1 +
        (2 * (encCNF s.2.1).length + 1 + (encOptionTable s.2.2).length) ≤
        3 * (encBudgetInput q).length + 4 := by omega
    simpa only [encState,length_encPair] using len)
  refine loop.snd'.snd'.of_enc_eq ?_
  intro q
  have same := iterate_eq_run q.1 [] q.2 (some ([[]] : Table))
  exact congrArg encOptionTable same.symm

def decideCapped (q : BudgetInput) : Option Bool :=
  (runCapped q.1 [] [[]] q.2).map (fun ts => !ts.isEmpty)

theorem decideCapped_poly : ComputableInPolyTime decideCapped encBudgetInput (encOption encBool) := by
  let result := (optionSome encBool).comp (bool_not.comp (listIsEmpty' encNames))
  exact (optionElimWithInput (body := fun (_ : BudgetInput) (t : Table) => some (Bool.not t.isEmpty))
    runCapped_poly (const none) (result.comp (snd encBudgetInput encTable))).of_enc_eq
      (fun q => by unfold decideCapped; cases runCapped q.1 [] [[]] q.2 <;> rfl)

theorem runCapped_sound {cap : Nat} {left right : CNF Nat} {states out : Table}
    (ok : runCapped cap left states right = some out) : out = run left states right := by
  induction right generalizing left states with
  | nil => exact (Option.some.inj ok).symm
  | cons row rest ih =>
    cases accepted : limitAdvance cap (left,row,rest,states) with
    | none => simp [runCapped,accepted] at ok
    | some next =>
      have same := (limitAdvance_some accepted).1
      have tail : runCapped cap (left ++ [row]) next rest = some out := by simpa [runCapped,accepted] using ok
      simpa only [run,same] using ih tail

theorem decideCapped_exact {q : BudgetInput} {b : Bool} (ok : decideCapped q = some b) :
    b = true ↔ q.2.Satisfiable := by
  cases h : runCapped q.1 [] [[]] q.2 with
  | none => simp [decideCapped,h] at ok
  | some out =>
    have same := runCapped_sound h
    have result : (!out.isEmpty) = b := by simpa only [decideCapped,h,Option.map_some,Option.some.injEq] using ok
    rw [← result,same]
    exact decideCNF_exact q.2

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.decideCapped_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.decideCapped_exact
