import ResidualCNFParityEliminationIsolatedTrianglesTwoReads

/-! Recover the full source clause list from the ordered compiled triangle image. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

abbrev ObservedRow := Bool × Clause Nat

def readOriginal (v : Nat) : Nat := v / 4

def readImage (v : Nat) : Nat := (v - 6) / 8

def readTest (read : Nat → Nat) (l : ParityLiteral) : Clause Nat :=
  if l.1.length = 1 then [(read (l.1.headD 0),l.2)] else []

def observe (read : Nat → Nat) (row : List ParityLiteral) : ObservedRow :=
  (row.any fun l => l.1.length == 2, row.flatMap (readTest read))

private theorem image_source_read (v : Nat) : readImage (freeName v) = readOriginal v := by
  unfold readImage freeName readOriginal
  omega

@[simp] private theorem readOriginal_source (v : Nat) : readOriginal (sourceName v) = v := by
  unfold readOriginal sourceName
  omega

private theorem readTest_perm {before after : List Nat} (perm : after.Perm (before.map freeName)) (bit : Bool) :
    readTest readImage (after,bit) = readTest readOriginal (before,bit) := by
  have equal : after.length = before.length := by simpa only [List.length_map] using perm.length_eq
  by_cases one : before.length = 1
  · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (equal.trans one)
    obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp one
    subst after
    subst before
    have key : a = freeName b := by simpa using perm.subset (List.mem_singleton_self a)
    simp [readTest,key,image_source_read]
  · simp [readTest,equal,one]

theorem observed_recompile {f : ParityCNF} (shape : Shape f) :
    (recompile f).map (observe readImage) = f.map (observe readOriginal) := by
  rw [recompile_eq shape,materialize_compiled_rows shape,List.map_map]
  apply List.map_congr_left
  intro row used
  let conv := fun l : ParityLiteral => (supportAt (compileSupports (imageDefinitions f)) (materialName l.1),l.2)
  change observe readImage (row.map conv) = observe readOriginal row
  apply Prod.ext
  · have flags : (row.map conv).map (fun l => l.1.length == 2) = row.map (fun l => l.1.length == 2) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro l seen
      have equal := (materialize_support_perm shape used seen).length_eq
      simpa only [List.length_map,Function.comp_def,conv] using congrArg (fun n : Nat => n == 2) equal
    simpa only [observe,List.any_map,Function.comp_def,id_eq] using congrArg (fun xs : List Bool => xs.any id) flags
  · simp only [observe,List.flatMap_map]
    exact List.flatMap_congr (fun l seen => readTest_perm (materialize_support_perm shape used seen) l.2)

def observeClause (r : Clause Nat) : List ObservedRow :=
  if r.length = 3 then r.map (fun l => (true,[l])) else [(false,r)]

private theorem observe_singles (r : Clause Nat) : observe readOriginal (r.map single) = (false,r) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    have tag := congrArg Prod.fst ih
    have reads := congrArg Prod.snd ih
    change (false || (observe readOriginal (r.map single)).1,
      [(readOriginal (sourceName l.1),l.2)] ++ (observe readOriginal (r.map single)).2) = _
    simp [tag,reads]

private theorem observed_emit (p : Clause Nat × Nat) :
    (emit p).map (observe readOriginal) = observeClause p.1 := by
  rcases p with ⟨r,i⟩
  by_cases three : r.length = 3
  · have shape : ∃ x y z, r = [x,y,z] := by
      match r with
      | [x,y,z] => exact ⟨x,y,z,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at three
    obtain ⟨x,y,z,rfl⟩ := shape
    change (triple i x y z).map (observe readOriginal) = _
    simp [triple,observe,readTest,single,observeClause]
  · have emitted : emit (r,i) = [r.map single] := by simp [emit,three]
    simp [emitted,observe_singles,observeClause,three]

theorem observed_encode (f : CNF Nat) : (encode f).map (observe readOriginal) = f.flatMap observeClause := by
  rw [encode,List.map_flatMap]
  have equal : (f.zipIdx.map Prod.fst).flatMap observeClause = f.flatMap observeClause := by rw [List.zipIdx_map_fst]
  rw [List.flatMap_map] at equal
  rw [← equal]
  exact List.flatMap_congr (fun p _ => observed_emit p)

def merge : List ObservedRow → CNF Nat
  | [] => []
  | (false,r) :: rest => r :: merge rest
  | (true,r) :: (_,s) :: (_,t) :: rest => (r ++ s ++ t) :: merge rest
  | (true,r) :: rest => r :: merge rest

private theorem merge_clause (c : Clause Nat) (rest : List ObservedRow) :
    merge (observeClause c ++ rest) = c :: merge rest := by
  match c with
  | [x,y,z] => rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [observeClause,merge]

def decodeImage (f : ParityCNF) : CNF Nat := merge (f.map (observe readImage))

theorem decodeImage_exact (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    decodeImage (recompile (encode f)) = f := by
  rw [decodeImage,observed_recompile (encode_shape f width),observed_encode]
  clear width
  induction f with
  | nil => rfl
  | cons r rest ih => rw [List.flatMap_cons,merge_clause,ih]

theorem decodeImage_sat (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (decodeImage (recompile (encode f))).Satisfiable ↔ ∃ a : Assignment, parityEval (recompile (encode f)) a = true := by
  rw [decodeImage_exact f width]
  exact ((recompile_sat (encode_shape f width)).trans (encode_sat f)).symm

def checkDecoded (g : ParityCNF) (f : CNF Nat) : Bool :=
  (f.all fun r => decide (r.length ≤ 3)) &&
  (recompile (encode f) == g) &&
  (f.vars.all fun v => decide (f.vars.count v ≤ 2))

theorem checkDecoded_exact (g : ParityCNF) (f : CNF Nat) : checkDecoded g f = true ↔
    (∀ r ∈ f, r.length ≤ 3) ∧ recompile (encode f) = g ∧ (∀ v, f.vars.count v ≤ 2) := by
  simp only [checkDecoded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨width,same⟩,inside⟩
    refine ⟨width,same,?_⟩
    intro v
    by_cases read : v ∈ f.vars
    · exact inside v read
    · simp only [List.count_eq_zero.mpr read,Nat.zero_le]
  · rintro ⟨width,same,cap⟩
    exact ⟨⟨width,same⟩,fun v _ => cap v⟩

def solveDecoded (g : ParityCNF) : Option Bool :=
  let f := decodeImage g
  if checkDecoded g f then some (solveTwoReads f) else none

theorem solveDecoded_exact {g : ParityCNF} {b : Bool} (hit : solveDecoded g = some b) :
    b = true ↔ ∃ a : Assignment, parityEval g a = true := by
  let source := decodeImage g
  change (if checkDecoded g source then some (solveTwoReads source) else none) = some b at hit
  by_cases accepted : checkDecoded g source = true
  · rw [ite_eq_left accepted] at hit
    obtain ⟨width,same,cap⟩ := (checkDecoded_exact g source).mp accepted
    have transfer := (recompile_sat (encode_shape source width)).trans (encode_sat source)
    have correct : (∃ a : Assignment, parityEval g a = true) ↔ source.Satisfiable := by
      simpa only [same] using transfer
    rw [← Option.some.inj hit]
    exact (solveTwoReads_exact source cap).trans correct.symm
  · rw [ite_eq_right accepted] at hit
    cases hit

theorem solveDecoded_reached (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (cap : ∀ v, f.vars.count v ≤ 2) :
    solveDecoded (recompile (encode f)) = some (solveTwoReads f) := by
  simp only [solveDecoded,decodeImage_exact f width]
  rw [ite_eq_left ((checkDecoded_exact ..).mpr ⟨width,rfl,cap⟩)]

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.decodeImage_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.decodeImage_sat
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveDecoded_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveDecoded_reached
