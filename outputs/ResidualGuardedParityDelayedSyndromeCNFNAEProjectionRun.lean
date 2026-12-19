import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionAdvance

/-! An exact reachable-state table over a given sequence of fresh names. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

def decideByKey {A K : Type} [DecidableEq K] (key : A → K) (unique : Function.Injective key) : DecidableEq A :=
  fun a b => decidable_of_iff (key a = key b) ⟨fun eq => unique eq,congrArg key⟩

structure StageMachine where
  State : Finset Nat → Type
  state : (done : Finset Nat) → Assignment → State done
  good : Finset Nat → Assignment → Prop
  decideEqual : (done : Finset Nat) → DecidableEq (State done)
  advance : (done : Finset Nat) → State done → (x : Nat) → Bool → Option (State (insert x done))

structure StageCorrect (machine : StageMachine) : Prop where
  monotone : ∀ ⦃early late : Finset Nat⦄ ⦃a : Assignment⦄,
    early ⊆ late → machine.good late a → machine.good early a
  advance_exact : ∀ (done : Finset Nat) (a : Assignment) (x : Nat) (bit : Bool)
      (out : machine.State (insert x done)), x ∉ done → machine.good done a →
    (machine.advance done (machine.state done a) x bit = some out ↔
      machine.good (insert x done) (Function.update a x bit) ∧
        machine.state (insert x done) (Function.update a x bit) = out)

def ReachableTable (machine : StageMachine) (done : Finset Nat) (table : List (machine.State done)) : Prop :=
  ∀ s, s ∈ table ↔ ∃ a : Assignment, machine.good done a ∧ machine.state done a = s

def extendTable (machine : StageMachine) (done : Finset Nat) (table : List (machine.State done))
    (x : Nat) : List (machine.State (insert x done)) :=
  letI := machine.decideEqual (insert x done)
  (table.flatMap fun s => [false,true].filterMap (machine.advance done s x)).dedup

theorem extendTable_exact {machine : StageMachine} (correct : StageCorrect machine)
    {done : Finset Nat} {table : List (machine.State done)} (start : ReachableTable machine done table)
    {x : Nat} (fresh : x ∉ done) : ReachableTable machine (insert x done) (extendTable machine done table x) := by
  intro out
  simp only [extendTable,List.mem_dedup,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,bit,_,next⟩
    obtain ⟨a,good,rfl⟩ := (start s).mp hs
    exact ⟨Function.update a x bit,(correct.advance_exact done a x bit out fresh good).mp next⟩
  · rintro ⟨a,good,rfl⟩
    have before := correct.monotone (Finset.subset_insert x done) good
    have restores : Function.update a x (a x) = a := by
      funext y
      by_cases same : y = x
      · subst y
        exact Function.update_self ..
      · exact Function.update_of_ne same _ _
    refine ⟨machine.state done a,(start _).mpr ⟨a,before,rfl⟩,a x,by cases a x <;> simp,?_⟩
    exact (correct.advance_exact done a x (a x) _ fresh before).mpr (by rw [restores]; exact ⟨good,rfl⟩)

theorem extendTable_nodup (machine : StageMachine) (done : Finset Nat)
    (table : List (machine.State done)) (x : Nat) : (extendTable machine done table x).Nodup := by
  unfold extendTable
  exact @List.nodup_dedup _ (machine.decideEqual (insert x done)) _

def finish (done : Finset Nat) : List Nat → Finset Nat
  | [] => done
  | x :: xs => finish (insert x done) xs

theorem mem_finish {done : Finset Nat} {xs : List Nat} {v : Nat} :
    v ∈ finish done xs ↔ v ∈ done ∨ v ∈ xs := by
  induction xs generalizing done with
  | nil => simp [finish]
  | cons x xs ih =>
    simp only [finish,ih,Finset.mem_insert,List.mem_cons]
    tauto

def runTable (machine : StageMachine) (done : Finset Nat) (table : List (machine.State done)) :
    (order : List Nat) → List (machine.State (finish done order))
  | [] => table
  | x :: xs => runTable machine (insert x done) (extendTable machine done table x) xs

theorem runTable_exact {machine : StageMachine} (correct : StageCorrect machine)
    {done : Finset Nat} {table : List (machine.State done)} (start : ReachableTable machine done table)
    {order : List Nat} (unique : order.Nodup) (fresh : ∀ x ∈ order, x ∉ done) :
    ReachableTable machine (finish done order) (runTable machine done table order) := by
  induction order generalizing done with
  | nil => exact start
  | cons x xs ih =>
    obtain ⟨notAgain,rest⟩ := List.nodup_cons.mp unique
    apply ih (extendTable_exact correct start (fresh x List.mem_cons_self)) rest
    intro y hy occurs
    rcases Finset.mem_insert.mp occurs with equal | old
    · exact notAgain (equal ▸ hy)
    · exact fresh y (List.mem_cons_of_mem _ hy) old

theorem runTable_nodup (machine : StageMachine) (done : Finset Nat) (table : List (machine.State done))
    (order : List Nat) (unique : table.Nodup) : (runTable machine done table order).Nodup := by
  induction order generalizing done with
  | nil => exact unique
  | cons x xs ih => exact ih _ _ (extendTable_nodup ..)

theorem runTable_nonempty {machine : StageMachine} (correct : StageCorrect machine)
    {done : Finset Nat} {table : List (machine.State done)} (start : ReachableTable machine done table)
    {order : List Nat} (unique : order.Nodup) (fresh : ∀ x ∈ order, x ∉ done) :
    (!(runTable machine done table order).isEmpty) = true ↔ ∃ a : Assignment, machine.good (finish done order) a := by
  have result := runTable_exact correct start unique fresh
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.isEmpty_iff]
  constructor
  · intro nonempty
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨a,good,_⟩ := (result s).mp hs
    exact ⟨a,good⟩
  · rintro ⟨a,good⟩ empty
    have kept := (result _).mpr ⟨a,good,rfl⟩
    rw [empty] at kept
    exact List.not_mem_nil kept

def productMachine (left right : StageMachine) : StageMachine where
  State := fun done => left.State done × right.State done
  state := fun done a => (left.state done a,right.state done a)
  good := fun done a => left.good done a ∧ right.good done a
  decideEqual := fun done =>
    letI := left.decideEqual done
    letI := right.decideEqual done
    inferInstance
  advance := fun done s x bit =>
    (left.advance done s.1 x bit).bind fun nextL =>
      (right.advance done s.2 x bit).map fun nextR => (nextL,nextR)

theorem productMachine_correct {left right : StageMachine}
    (l : StageCorrect left) (r : StageCorrect right) : StageCorrect (productMachine left right) := by
  refine ⟨?_,?_⟩
  · intro early late a sub ok
    exact ⟨l.monotone sub ok.1,r.monotone sub ok.2⟩
  rintro done a x bit ⟨outL,outR⟩ fresh ⟨oldL,oldR⟩
  let s := left.advance done (left.state done a) x bit
  let t := right.advance done (right.state done a) x bit
  have both : s.bind (fun a => t.map fun b => (a,b)) = some (outL,outR) ↔
      s = some outL ∧ t = some outR := by
    cases s <;> cases t <;> simp [Prod.mk.injEq]
  change (s.bind (fun a => t.map fun b => (a,b)) = some (outL,outR)) ↔ _
  rw [both]
  unfold s t
  rw [l.advance_exact done a x bit outL fresh oldL,r.advance_exact done a x bit outR fresh oldR]
  simp only [productMachine,Prod.mk.injEq]
  tauto

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.runTable_exact
