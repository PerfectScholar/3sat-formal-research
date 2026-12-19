import ResidualTrieRup

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

open KernelRup (Holds Lit Row)
open PivotRup (Advances Step)

def checkStep (db : RupChunks.Database) (id : Nat) (step : Step) : Bool :=
  (step.refs.all fun j => j < id) &&
    verify (initial (db id)) (db step.conflict) (step.units.map fun (parent, pivot) => (db parent, pivot))

theorem checkStep_sound {db : RupChunks.Database} {id : Nat} {step : Step} {a : Nat → Bool}
    (checked : checkStep db id step = true) (prior : ∀ j < id, Holds a (db j)) : Holds a (db id) := by
  obtain ⟨order, passes⟩ := Bool.and_eq_true_iff.mp checked
  have known (j : Nat) (used : j ∈ step.refs) : Holds a (db j) :=
    prior j (of_decide_eq_true (List.all_eq_true.mp order j used))
  apply sound passes _ (known _ List.mem_cons_self)
  intro h used
  obtain ⟨p, earlier, rfl⟩ := List.mem_map.mp used
  exact known p.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem earlier))

def checkChunk (db : RupChunks.Database) (start : Nat) : List Step → Bool
  | [] => true
  | step :: rest => checkStep db start step && checkChunk db (start + 1) rest

theorem checkChunk_advances {db : RupChunks.Database} {start : Nat} {steps : List Step}
    (checked : checkChunk db start steps = true) : Advances db start (start + steps.length) := by
  intro a old
  induction steps generalizing start with
  | nil => simpa using old
  | cons step rest ih =>
    obtain ⟨localPass, restPass⟩ := Bool.and_eq_true_iff.mp checked
    have next := checkStep_sound localPass old
    have larger (j : Nat) (before : j < start + 1) : Holds a (db j) := by
      by_cases same : j = start
      · exact same ▸ next
      · exact old j (by omega)
    intro j before
    exact ih restPass larger j (by simp at before; omega)

structure UnitPacket where
  count : Nat
  code : Nat

private def unpackUnit (code : Nat) : Nat × Lit :=
  let tag := code / 262144
  (code % 262144, (tag / 2, tag % 2 == 1))

private def unpackUnits : Nat → Nat → List (Nat × Lit)
  | 0, _ => []
  | count + 1, code => unpackUnit (code % 2147483648) :: unpackUnits count (code / 2147483648)

structure PackedStep where
  packets : List UnitPacket
  conflict : Nat

def PackedStep.unpack (step : PackedStep) : Step :=
  ⟨step.packets.flatMap (fun p => unpackUnits p.count p.code), step.conflict⟩

def checkPacked (db : RupChunks.Database) (start : Nat) (steps : List PackedStep) : Bool :=
  checkChunk db start (steps.map PackedStep.unpack)

theorem checkPacked_advances {db : RupChunks.Database} {start : Nat} {steps : List PackedStep}
    (checked : checkPacked db start steps = true) : Advances db start (start + steps.length) := by
  simpa only [List.length_map] using checkChunk_advances checked

inductive RowTree where
  | empty
  | node (id : Nat) (row : Row) (left right : RowTree)

def RowTree.get (id : Nat) : RowTree → Row
  | .empty => []
  | .node key row left right => if id = key then row else if id < key then get id left else get id right

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.checkPacked_advances
