import ResidualPivotRupRestore

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

inductive RowIndex where
  | leaf
  | node (id : Nat) (left right : RowIndex)

def RowIndex.keys : RowIndex → List Nat
  | .leaf => []
  | .node id left right => left.keys ++ id :: right.keys

def RowIndex.contains (query : Nat) : RowIndex → Bool
  | .leaf => false
  | .node id left right =>
    if query = id then true else if query < id then left.contains query else right.contains query

theorem RowIndex.mem_keys_of_contains {query : Nat} {index : RowIndex} (found : index.contains query = true) :
    query ∈ index.keys := by
  induction index with
  | leaf => simp [RowIndex.contains] at found
  | node id left right leftIH rightIH =>
    by_cases equal : query = id
    · subst query
      exact List.mem_append_right _ List.mem_cons_self
    · by_cases smaller : query < id
      · exact List.mem_append_left _ (leftIH (by simpa [RowIndex.contains, equal, smaller] using found))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (rightIH (by simpa [RowIndex.contains, equal, smaller] using found)))

def neededRows (start : Nat) (steps : List Step) : List Nat :=
  List.range' start steps.length ++ imports steps

def covered (index : RowIndex) (start : Nat) (steps : List Step) : Bool :=
  (neededRows start steps).all fun j => index.contains j

def checkRows (encode decode : Nat → Nat) (db : Database) (original : RupChunks.Database) (rows : List Nat) : Bool :=
  rows.all fun j => checkRestore encode decode (db j) (original j)

def checkRowGroups (encode decode : Nat → Nat) (db : Database) (original : RupChunks.Database)
    (groups : List (List Nat)) : Bool := groups.all (checkRows encode decode db original)

theorem rowGroups_restore {encode decode : Nat → Nat} {db : Database} {original : RupChunks.Database}
    {groups : List (List Nat)} {index : RowIndex} {j : Nat} (keys : groups.flatten = index.keys)
    (checks : checkRowGroups encode decode db original groups = true) (found : index.contains j = true) :
    Restores decode (db j) (original j) := by
  have listed := RowIndex.mem_keys_of_contains found
  rw [← keys] at listed
  obtain ⟨group, inGroups, inGroup⟩ := List.mem_flatten.mp listed
  exact checkRestore_sound (List.all_eq_true.mp (List.all_eq_true.mp checks group inGroups) j inGroup)

theorem indexedChunk_advances {encode decode : Nat → Nat} {db : Database} {original : RupChunks.Database}
    {start : Nat} {steps : List Step} {groups : List (List Nat)} {index : RowIndex}
    (localPass : checkChunk db start steps = true) (coverage : covered index start steps = true)
    (keys : groups.flatten = index.keys) (rowsChecked : checkRowGroups encode decode db original groups = true) :
    Advances original start (start + steps.length) := by
  have align (j : Nat) (used : j ∈ neededRows start steps) : Restores decode (db j) (original j) :=
    rowGroups_restore keys rowsChecked (List.all_eq_true.mp coverage j used)
  apply packedChunk_advances localPass
  · intro j _ used
    exact align j (List.mem_append_right _ used)
  · intro j lower upper
    exact align j (List.mem_append_left _ (List.mem_range'_1.mpr ⟨lower, upper⟩))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.PivotRup.indexedChunk_advances
