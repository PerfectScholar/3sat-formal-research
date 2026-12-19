import ResidualKernelRup

/-! RUP consequences can be checked on their ordered premises, and checked
intervals of consequences compose over a shared clause numbering. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupChunks

open Std.Sat

abbrev Database := Nat → KernelRup.Row

def premises (db : Database) (hints : List Nat) : List KernelRup.Row :=
  hints.map db

def checkLocal (db : Database) (conclusion : Nat) (hints : List Nat) : Bool :=
  KernelRup.check (db conclusion) (premises db hints)

theorem premises_size (db : Database) (hints : List Nat) :
    (premises db hints).length = hints.length := by
  simp [premises]

theorem checkLocal_sound {db : Database} {conclusion : Nat} {hints : List Nat}
    {a : Nat → Bool} (checked : checkLocal db conclusion hints = true)
    (known : ∀ j ∈ hints, KernelRup.Holds a (db j)) : KernelRup.Holds a (db conclusion) := by
  apply KernelRup.sound checked
  intro row used
  obtain ⟨j,listed,rfl⟩ := List.mem_map.mp used
  exact known j listed

def checkStep (db : Database) (conclusion : Nat) (hints : List Nat) : Bool :=
  hints.all (· < conclusion) && checkLocal db conclusion hints

theorem checkStep_congr {a b : Database} {conclusion : Nat} {hints : List Nat}
    (atConclusion : a conclusion = b conclusion)
    (atPremises : ∀ j ∈ hints, a j = b j) :
    checkStep a conclusion hints = checkStep b conclusion hints := by
  have same : premises a hints = premises b hints := List.map_congr_left atPremises
  simp only [checkStep,checkLocal,atConclusion,same]

theorem checkStep_sound {db : Database} {conclusion : Nat} {hints : List Nat}
    {a : Nat → Bool} (checked : checkStep db conclusion hints = true)
    (known : ∀ j < conclusion, KernelRup.Holds a (db j)) : KernelRup.Holds a (db conclusion) := by
  obtain ⟨order,localPass⟩ := Bool.and_eq_true_iff.mp checked
  exact checkLocal_sound localPass fun j present =>
    known j (of_decide_eq_true (List.all_eq_true.mp order j present))

def checkChunk (db : Database) (start : Nat) : List (List Nat) → Bool
  | [] => true
  | h :: rest => checkStep db start h && checkChunk db (start + 1) rest

theorem checkChunk_append (db : Database) (start : Nat) (a b : List (List Nat)) :
    checkChunk db start (a ++ b) =
      (checkChunk db start a && checkChunk db (start + a.length) b) := by
  induction a generalizing start with
  | nil => simp [checkChunk]
  | cons h rest ih =>
    have next : start + 1 + rest.length = start + (h :: rest).length := by simp; omega
    simp only [List.cons_append,checkChunk,ih,next,Bool.and_assoc]

theorem checkChunk_congr {a b : Database} {start : Nat} {chunk : List (List Nat)}
    (outputs : ∀ j, start ≤ j → j < start + chunk.length → a j = b j)
    (inputs : ∀ j ∈ chunk.flatten, a j = b j) :
    checkChunk a start chunk = checkChunk b start chunk := by
  induction chunk generalizing start with
  | nil => rfl
  | cons head rest ih =>
    simp only [checkChunk]
    rw [checkStep_congr (outputs start (Nat.le_refl _) (by simp)) (fun j used => inputs j (by simp [used]))]
    rw [ih (fun j lower upper => outputs j (by omega) (by simp; omega))
      (fun j used => inputs j (by simp [used]))]

theorem checkChunk_sound {db : Database} {start : Nat} {chunk : List (List Nat)}
    {a : Nat → Bool} (checked : checkChunk db start chunk = true)
    (known : ∀ j < start, KernelRup.Holds a (db j)) :
    ∀ j < start + chunk.length, KernelRup.Holds a (db j) := by
  induction chunk generalizing start with
  | nil => simpa using known
  | cons h rest ih =>
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp checked
    have current := checkStep_sound step known
    have knownNext (j : Nat) (bound : j < start + 1) : KernelRup.Holds a (db j) := by
      by_cases same : j = start
      · exact same ▸ current
      · exact known j (by omega)
    intro j bound
    exact ih tail knownNext j (by simp at bound; omega)

theorem checkChunk_sound_on_imports {db : Database} {start : Nat} {chunk : List (List Nat)}
    {a : Nat → Bool} (checked : checkChunk db start chunk = true)
    (imported : ∀ j < start, j ∈ chunk.flatten → KernelRup.Holds a (db j)) :
    ∀ j, start ≤ j → j < start + chunk.length → KernelRup.Holds a (db j) := by
  induction chunk generalizing start with
  | nil =>
    intro j lower upper
    simp at upper
    omega
  | cons head rest ih =>
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨ordered,localCheck⟩ := Bool.and_eq_true_iff.mp step
    have current : KernelRup.Holds a (db start) := checkLocal_sound localCheck fun j used =>
      imported j (of_decide_eq_true (List.all_eq_true.mp ordered j used)) (by simp [used])
    have importsNext (j : Nat) (before : j < start + 1) (used : j ∈ rest.flatten) :
        KernelRup.Holds a (db j) := by
      by_cases same : j = start
      · exact same ▸ current
      · exact imported j (by omega) (by simp [used])
    intro j lower upper
    by_cases same : j = start
    · exact same ▸ current
    · exact ih tail importsNext j (by omega) (by simp at upper; omega)

def checkChunks (db : Database) (start : Nat) : List (List (List Nat)) → Bool
  | [] => true
  | chunk :: rest =>
      checkChunk db start chunk && checkChunks db (start + chunk.length) rest

theorem checkChunks_flatten (db : Database) (start : Nat) (chunks : List (List (List Nat))) :
    checkChunks db start chunks = checkChunk db start chunks.flatten := by
  induction chunks generalizing start with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [checkChunks,List.flatten_cons,checkChunk_append,ih]

theorem unsat_of_checked_chunks {input : CNF Nat} {db : Database}
    {chunks : List (List (List Nat))} {last : Nat}
    (basis : ∀ j (h : j < input.clauses.size), db j = input.clauses[j].literals)
    (verified : checkChunks db input.clauses.size chunks = true)
    (inRange : last < input.clauses.size + chunks.flatten.length)
    (empty : db last = []) : input.Unsat := by
  apply CNF.unsat_iff_not_sat.mpr
  intro a model
  have known (j : Nat) (h : j < input.clauses.size) : KernelRup.Holds a (db j) := by
    rw [basis j h]
    apply KernelRup.holds_literals_iff.mpr
    apply (CNF.sat_iff_all_mem_sat.mp model)
    exact CNF.Internal.mem_iff.mpr (Array.getElem_mem h)
  rw [checkChunks_flatten] at verified
  have impossible := checkChunk_sound verified known last inRange
  simp [empty,KernelRup.Holds] at impossible

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupChunks

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.RupChunks.unsat_of_checked_chunks
