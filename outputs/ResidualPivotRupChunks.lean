import ResidualPivotRup
import ResidualRupChunks

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

structure Step where
  units : List (Nat × KernelRup.Lit)
  conflict : Nat

abbrev Database := Nat → Mask

def Step.refs (step : Step) : List Nat := step.conflict :: step.units.map Prod.fst

def imports (steps : List Step) : List Nat := steps.flatMap Step.refs

def checkStep (db : Database) (id : Nat) (step : Step) : Bool :=
  (step.refs.all fun parent => parent < id) &&
    verify (db id) (db step.conflict) (step.units.map fun (parent, pivot) => (db parent, pivot))

def checkChunk (db : Database) (start : Nat) : List Step → Bool
  | [] => true
  | step :: rest => checkStep db start step && checkChunk db (start + 1) rest

theorem checkStep_sound {db : Database} {id : Nat} {step : Step} {a : Nat → Bool}
    (checked : checkStep db id step = true)
    (prior : ∀ j < id, j ∈ step.refs → Holds a (db j)) : Holds a (db id) := by
  obtain ⟨ordered, localPass⟩ := Bool.and_eq_true_iff.mp checked
  have known (j : Nat) (inStep : j ∈ step.refs) : Holds a (db j) :=
    prior j (of_decide_eq_true (List.all_eq_true.mp ordered j inStep)) inStep
  apply sound localPass _ (known _ List.mem_cons_self)
  intro h other
  obtain ⟨p, original, rfl⟩ := List.mem_map.mp other
  exact known p.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem original))

theorem checkChunk_sound_on_imports {db : Database} {start : Nat} {steps : List Step}
    {a : Nat → Bool} (checked : checkChunk db start steps = true)
    (known : ∀ j < start, j ∈ imports steps → Holds a (db j)) :
    ∀ j, start ≤ j → j < start + steps.length → Holds a (db j) := by
  induction steps generalizing start with
  | nil => simp; omega
  | cons s tail ih =>
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp checked
    have current := checkStep_sound first (fun j early used =>
      known j early (List.mem_flatMap.mpr ⟨s, List.mem_cons_self, used⟩))
    have next (j : Nat) (early : j < start + 1) (used : j ∈ imports tail) : Holds a (db j) := by
      by_cases here : j = start
      · exact here ▸ current
      · exact known j (by omega) (List.mem_append_right _ used)
    intro j lower upper
    by_cases here : j = start
    · exact here ▸ current
    · exact ih later next j (by omega) (by simp at upper; omega)

def rename (names : Nat → Nat) (l : KernelRup.Lit) : KernelRup.Lit := (names l.1, l.2)

def Restores (names : Nat → Nat) (mask : Mask) (row : KernelRup.Row) : Prop :=
  ∀ l, l ∈ row ↔ ∃ p, contains mask p ∧ rename names p = l

theorem restores_of_inverse (encode decode : Nat → Nat) (r : KernelRup.Row)
    (inverse : ∀ l ∈ r, decode (encode l.1) = l.1) :
    Restores decode (ofRow (r.map (rename encode))) r := by
  intro l
  constructor
  · intro used
    exact ⟨rename encode l, contains_ofRow.mpr (List.mem_map_of_mem used), Prod.ext (inverse l used) rfl⟩
  · rintro ⟨p, seen, back⟩
    obtain ⟨source, used, rfl⟩ := List.mem_map.mp (contains_ofRow.mp seen)
    have same : rename decode (rename encode source) = source := Prod.ext (inverse source used) rfl
    exact (same.symm.trans back) ▸ used

theorem holds_restored {names : Nat → Nat} {m : Mask} {row : KernelRup.Row}
    (alignment : Restores names m row) (a : Nat → Bool) :
    Holds (a ∘ names) m ↔ KernelRup.Holds a row := by
  constructor
  · rintro ⟨l, used, on⟩
    exact ⟨rename names l, (alignment _).mpr ⟨l, used, rfl⟩, on⟩
  · rintro ⟨l, used, on⟩
    obtain ⟨p, seen, rfl⟩ := (alignment l).mp used
    exact ⟨p, seen, on⟩

def Advances (original : RupChunks.Database) (start stop : Nat) : Prop :=
  ∀ a : Nat → Bool, (∀ j < start, KernelRup.Holds a (original j)) →
    ∀ j < stop, KernelRup.Holds a (original j)

theorem advances_trans {original : RupChunks.Database} {a b c : Nat}
    (first : Advances original a b) (second : Advances original b c) : Advances original a c :=
  fun model known => second model (first model known)

theorem prefix_sound_of_subrows {input : Std.Sat.CNF Nat} {original : RupChunks.Database} {start last : Nat}
    (basis : ∀ j < start, ∃ r ∈ input.clauses, r.literals ⊆ original j)
    (advances : Advances original start (last + 1))
    (empty : original last = []) : input.Unsat := by
  apply Std.Sat.CNF.unsat_iff_not_sat.mpr
  intro a model
  have known (j : Nat) (less : j < start) : KernelRup.Holds a (original j) := by
    obtain ⟨r, used, subset⟩ := basis j less
    have holds := (Std.Sat.CNF.sat_iff_all_mem_sat.mp model) r (Std.Sat.CNF.Internal.mem_iff.mpr used)
    obtain ⟨literal, seen, value⟩ := KernelRup.holds_literals_iff.mpr holds
    exact ⟨literal, subset seen, value⟩
  have impossible := advances a known last (by omega)
  simp [empty, KernelRup.Holds] at impossible

theorem prefix_sound {input : Std.Sat.CNF Nat} {original : RupChunks.Database} {last : Nat}
    (basis : ∀ j (h : j < input.clauses.size), original j = input.clauses[j].literals)
    (advances : Advances original input.clauses.size (last + 1))
    (empty : original last = []) : input.Unsat := by
  apply prefix_sound_of_subrows _ advances empty
  intro j less
  exact ⟨input.clauses[j], Array.getElem_mem less, fun _ member => (basis j less).symm ▸ member⟩

theorem packedChunk_advances {db : Database} {original : RupChunks.Database} {names : Nat → Nat}
    {start : Nat} {steps : List Step} (checked : checkChunk db start steps = true)
    (basis : ∀ j < start, j ∈ imports steps → Restores names (db j) (original j))
    (results : ∀ j, start ≤ j → j < start + steps.length → Restores names (db j) (original j)) :
    Advances original start (start + steps.length) := by
  intro a known j less
  by_cases before : j < start
  · exact known j before
  · apply (holds_restored (results j (by omega) less) a).mp
    exact checkChunk_sound_on_imports checked
      (fun i earlier used => (holds_restored (basis i earlier used) a).mpr (known i earlier)) j (by omega) less

theorem checkChunk_append (db : Database) (start : Nat) (left right : List Step) :
    checkChunk db start (left ++ right) =
      (checkChunk db start left && checkChunk db (start + left.length) right) := by
  induction left generalizing start with
  | nil => simp [checkChunk]
  | cons s rest ih =>
    have next : start + 1 + rest.length = start + (s :: rest).length := by simp; omega
    simp only [List.cons_append, checkChunk, ih, next, Bool.and_assoc]

def checkChunks (db : Database) (start : Nat) : List (List Step) → Bool
  | [] => true
  | steps :: rest => checkChunk db start steps && checkChunks db (start + steps.length) rest

theorem checkChunks_flatten (db : Database) (start : Nat) (chunks : List (List Step)) :
    checkChunks db start chunks = checkChunk db start chunks.flatten := by
  induction chunks generalizing start with
  | nil => rfl
  | cons s tail ih => simp only [checkChunks, List.flatten_cons, checkChunk_append, ih]

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup.packedChunk_advances
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup.prefix_sound_of_subrows
