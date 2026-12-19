import ResidualCNFParityEliminationIsolatedTrianglesSourceClosure
import ResidualCNFParityEliminationIsolatedTrianglesDecodeNative

/-! Apply exact source closure to the verified compiler image, with no initial occurrence cap. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)

private def finishSource (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else if f.isEmpty then some true else none

private theorem finishSource_exact {f : CNF Nat} {b : Bool} (hit : finishSource f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold finishSource at hit
  by_cases emptyClause : f.contains [] = true
  · rw [ite_eq_left emptyClause] at hit
    have bit : b = false := (Option.some.inj hit).symm
    have impossible : ¬ f.Satisfiable := by
      rintro ⟨a,yes⟩
      have rejects := (CNF.eval_eq_true_iff ..).mp yes [] (List.contains_iff_mem.mp emptyClause)
      simp at rejects
    simp [bit,impossible]
  · rw [ite_eq_right emptyClause] at hit
    by_cases emptyFormula : f.isEmpty = true
    · rw [ite_eq_left emptyFormula] at hit
      have bit : b = true := (Option.some.inj hit).symm
      have nil : f = [] := List.isEmpty_iff.mp emptyFormula
      simp [bit,nil,CNF.Satisfiable]
    · rw [ite_eq_right emptyFormula] at hit
      cases hit

private theorem finishSource_complete {f : CNF Nat} (closed : f.vars = []) : (finishSource f).isSome = true := by
  cases f with
  | nil => rfl
  | cons r rs =>
    cases r with
    | nil => simp [finishSource]
    | cons l ls =>
      have seen : l.1 ∈ (CNF.vars ((l :: ls) :: rs)) :=
        CNF.mem_vars.mpr ⟨_,List.mem_cons_self,l.2,List.mem_cons_self⟩
      simp [closed] at seen

private theorem finishSource_poly : ComputableInPolyTime finishSource encCNF (encOption encBool) := by
  let row := BatchBinary.encRow
  have bad := contains (id' (encIn := encCNF)) (const (encOut := row) ([] : Clause Nat))
  have empty : ComputableInPolyTime (List.isEmpty : CNF Nat → Bool) encCNF encBool :=
    (decide_eq' (length_list row) (const 0)).of_enc_eq (fun f => by cases f <;> rfl)
  exact bad.ite (const (some false)) (empty.ite (const (some true)) (const none))

def solveSettled (f : CNF Nat) : Option Bool := finishSource (settleSource f)

theorem solveSettled_exact {f : CNF Nat} {b : Bool} (hit : solveSettled f = some b) : b = true ↔ f.Satisfiable :=
  (finishSource_exact hit).trans (settleSource_sat f)

theorem solveSettled_covers_two (f : CNF Nat) (cap : ∀ v, f.vars.count v ≤ 2) : (solveSettled f).isSome = true :=
  finishSource_complete (settleSource_closes_two f cap)

theorem solveSettled_poly : ComputableInPolyTime solveSettled encCNF (encOption encBool) :=
  finishSource_poly.comp settleSource_poly

def matchesEncoding (g : ParityCNF) (f : CNF Nat) : Bool := sourceWidthCheck f && (recompile (encode f) == g)

theorem matchesEncoding_exact (g : ParityCNF) (f : CNF Nat) : matchesEncoding g f = true ↔
    (∀ r ∈ f, r.length ≤ 3) ∧ recompile (encode f) = g := by
  simp only [matchesEncoding,Bool.and_eq_true,sourceWidthCheck_exact,beq_iff_eq]

theorem matchesEncoding_poly : ComputableInPolyTime (fun p : ParityCNF × CNF Nat => matchesEncoding p.1 p.2)
    (encPair encParityCNF encCNF) encBool := by
  let g := fst encParityCNF encCNF
  let f := snd encParityCNF encCNF
  have compiled := recompile_poly.comp (encode_poly.comp f)
  exact bool_and' (sourceWidthCheck_poly.comp f) (beq compiled g)

def solveEncodedSettled (g : ParityCNF) : Option Bool :=
  let source := decodeImage g
  if matchesEncoding g source then solveSettled source else none

theorem solveEncodedSettled_exact {g : ParityCNF} {b : Bool} (hit : solveEncodedSettled g = some b) :
    b = true ↔ ∃ a : Assignment, parityEval g a = true := by
  let f := decodeImage g
  change (if matchesEncoding g f then solveSettled f else none) = some b at hit
  by_cases accepted : matchesEncoding g f = true
  · rw [ite_eq_left accepted] at hit
    obtain ⟨width,same⟩ := (matchesEncoding_exact g f).mp accepted
    have transfer := (recompile_sat (encode_shape f width)).trans (encode_sat f)
    have holds : (∃ a : Assignment, parityEval g a = true) ↔ f.Satisfiable := by simpa only [same] using transfer
    exact (solveSettled_exact hit).trans holds.symm
  · rw [ite_eq_right accepted] at hit
    cases hit

theorem solveEncodedSettled_reached (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    solveEncodedSettled (recompile (encode f)) = solveSettled f := by
  simp only [solveEncodedSettled,decodeImage_exact f width]
  rw [ite_eq_left ((matchesEncoding_exact ..).mpr ⟨width,rfl⟩)]

theorem solveEncodedSettled_poly : ComputableInPolyTime solveEncodedSettled encParityCNF (encOption encBool) := by
  have check := matchesEncoding_poly.comp ((id' (encIn := encParityCNF)).prod decodeImage_poly)
  exact check.ite (solveSettled_poly.comp decodeImage_poly) (const none)

def solveRawSettled (f : CNF Nat) : Option Bool := (compileVisible f).bind solveEncodedSettled

theorem solveRawSettled_exact {f : CNF Nat} {b : Bool} (hit : solveRawSettled f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveRawSettled at hit
  cases compiled : compileVisible f with
  | none => simp [compiled] at hit
  | some g =>
    have solved : solveEncodedSettled g = some b := by simpa [compiled] using hit
    rw [solveEncodedSettled_exact solved]
    constructor
    · rintro ⟨a,sat⟩
      obtain ⟨model,yes,_⟩ := (compileVisible_exact f compiled a).mp sat
      exact ⟨model,yes⟩
    · rintro ⟨a,sat⟩
      exact ⟨a,(compileVisible_exact f compiled a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem solveRawSettled_reached (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    solveRawSettled (materialize (encode f)) = solveSettled f := by
  rw [solveRawSettled,recompile_reached (encode_shape f width),Option.bind_some,solveEncodedSettled_reached f width]

theorem solveRawSettled_poly : ComputableInPolyTime solveRawSettled encCNF (encOption encBool) := by
  have compiled := optionElimWithInput (body := fun (_ : CNF Nat) g => solveEncodedSettled g)
    compileVisible_poly (const none) (solveEncodedSettled_poly.comp (snd encCNF encParityCNF))
  exact compiled.of_enc_eq (fun f => by unfold solveRawSettled; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveSettled_covers_two
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveRawSettled_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveRawSettled_reached
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveRawSettled_poly
