import ResidualMaskRup
import ResidualRupChunks

/-! Packed and literal-list RUP chunks have the same semantics at the same indices. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup

abbrev Database := Nat → Mask

def checkStep (db : Database) (index : Nat) (refs : List Nat) : Bool :=
  refs.all (· < index) && check (db index) (refs.map db)

def checkChunk (db : Database) (start : Nat) : List (List Nat) → Bool
  | [] => true
  | h :: tail => checkStep db start h && checkChunk db (start + 1) tail

theorem checkChunk_eq (db : RupChunks.Database) (start : Nat) (chunk : List (List Nat)) :
    checkChunk (fun j => ofRow (db j)) start chunk = RupChunks.checkChunk db start chunk := by
  induction chunk generalizing start with
  | nil => rfl
  | cons h tail ih =>
    have mapped : h.map (fun j => ofRow (db j)) = (h.map db).map ofRow := by simp [List.map_map]
    simp only [checkChunk,RupChunks.checkChunk,checkStep,RupChunks.checkStep,RupChunks.checkLocal,
      RupChunks.premises,mapped,check_eq,ih]

theorem checkChunk_sound_on_imports {db : Database} {start : Nat} {chunk : List (List Nat)}
    {a : Nat → Bool} (verified : checkChunk db start chunk = true)
    (imported : ∀ j < start, j ∈ chunk.flatten → Holds a (db j)) :
    ∀ j, start ≤ j → j < start + chunk.length → Holds a (db j) := by
  induction chunk generalizing start with
  | nil =>
    intro j lower upper
    simp at upper
    omega
  | cons refs tail ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp verified
    obtain ⟨ordered,accepted⟩ := Bool.and_eq_true_iff.mp step
    have current : Holds a (db start) := by
      apply sound accepted
      intro r used
      obtain ⟨j,listed,rfl⟩ := List.mem_map.mp used
      exact imported j (of_decide_eq_true (List.all_eq_true.mp ordered j listed)) (by simp [listed])
    have importsNext (j : Nat) (before : j < start + 1) (used : j ∈ tail.flatten) :
        Holds a (db j) := by
      by_cases same : j = start
      · exact same ▸ current
      · exact imported j (by omega) (by simp [used])
    intro j lower upper
    by_cases same : j = start
    · exact same ▸ current
    · exact ih rest importsNext j (by omega) (by simp at upper; omega)

def rename (names : Nat → Nat) (l : KernelRup.Lit) : KernelRup.Lit := (names l.1,l.2)

def Restores (names : Nat → Nat) (packed : Mask) (original : KernelRup.Row) : Prop :=
  ∀ l, l ∈ original ↔ ∃ p, contains packed p ∧ rename names p = l

theorem restores_of_inverse (encode decode : Nat → Nat) (r : KernelRup.Row)
    (inverse : ∀ l ∈ r, decode (encode l.1) = l.1) :
    Restores decode (ofRow (r.map (rename encode))) r := by
  intro l
  constructor
  · intro used
    refine ⟨rename encode l,contains_ofRow.mpr (List.mem_map_of_mem used),?_⟩
    exact Prod.ext (inverse l used) rfl
  · rintro ⟨p,seen,restored⟩
    obtain ⟨s,used,rfl⟩ := List.mem_map.mp (contains_ofRow.mp seen)
    have same : rename decode (rename encode s) = s := Prod.ext (inverse s used) rfl
    exact (same.symm.trans restored) ▸ used

theorem holds_restored {names : Nat → Nat} {m : Mask} {r : KernelRup.Row}
    (alignment : Restores names m r) (a : Nat → Bool) :
    Holds (a ∘ names) m ↔ KernelRup.Holds a r := by
  constructor
  · rintro ⟨l,used,on⟩
    exact ⟨rename names l,(alignment _).mpr ⟨l,used,rfl⟩,on⟩
  · rintro ⟨l,used,on⟩
    obtain ⟨p,seen,rfl⟩ := (alignment l).mp used
    exact ⟨p,seen,on⟩

theorem checkChunk_sound_restored {db : Database} {original : RupChunks.Database}
    {names : Nat → Nat} {start : Nat} {chunk : List (List Nat)} {a : Nat → Bool}
    (verified : checkChunk db start chunk = true)
    (basis : ∀ j < start, j ∈ chunk.flatten → Restores names (db j) (original j))
    (results : ∀ j, start ≤ j → j < start + chunk.length → Restores names (db j) (original j))
    (imported : ∀ j < start, j ∈ chunk.flatten → KernelRup.Holds a (original j)) :
    ∀ j, start ≤ j → j < start + chunk.length → KernelRup.Holds a (original j) := by
  intro j after before
  have localTruth := checkChunk_sound_on_imports verified
    (fun k smaller used => (holds_restored (basis k smaller used) a).mpr (imported k smaller used))
    j after before
  exact (holds_restored (results j after before) a).mp localTruth

theorem checkChunk_append (db : Database) (start : Nat) (x y : List (List Nat)) :
    checkChunk db start (x ++ y) =
      (checkChunk db start x && checkChunk db (start + x.length) y) := by
  induction x generalizing start with
  | nil => simp [checkChunk]
  | cons h tail ih =>
    have next : start + 1 + tail.length = start + (h :: tail).length := by simp; omega
    simp only [List.cons_append,checkChunk,ih,next,Bool.and_assoc]

def checkChunks (db : Database) (start : Nat) : List (List (List Nat)) → Bool
  | [] => true
  | chunk :: tail => checkChunk db start chunk && checkChunks db (start + chunk.length) tail

theorem checkChunks_flatten (db : Database) (start : Nat) (chunks : List (List (List Nat))) :
    checkChunks db start chunks = checkChunk db start chunks.flatten := by
  induction chunks generalizing start with
  | nil => rfl
  | cons chunk tail ih => simp only [checkChunks,List.flatten_cons,checkChunk_append,ih]

theorem unsat_of_checked_chunks {input : Std.Sat.CNF Nat} {db : Database}
    {chunks : List (List (List Nat))} {conclusion : Nat}
    (basis : ∀ j (h : j < input.clauses.size), j ∈ chunks.flatten.flatten →
      db j = ofRow input.clauses[j].literals)
    (verified : checkChunks db input.clauses.size chunks = true)
    (lower : input.clauses.size ≤ conclusion)
    (upper : conclusion < input.clauses.size + chunks.flatten.length)
    (empty : db conclusion = zero) : input.Unsat := by
  apply Std.Sat.CNF.unsat_iff_not_sat.mpr
  intro a model
  have imported (j : Nat) (h : j < input.clauses.size) (used : j ∈ chunks.flatten.flatten) :
      Holds a (db j) := by
    rw [basis j h used,holds_ofRow,KernelRup.holds_literals_iff]
    exact (Std.Sat.CNF.sat_iff_all_mem_sat.mp model) _ (Std.Sat.CNF.Internal.mem_iff.mpr (Array.getElem_mem h))
  rw [checkChunks_flatten] at verified
  obtain ⟨l,seen,_⟩ := checkChunk_sound_on_imports verified imported conclusion lower upper
  rw [empty] at seen
  exact not_contains_zero l seen

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup.checkChunk_eq
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup.checkChunk_sound_restored
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.MaskRup.unsat_of_checked_chunks
