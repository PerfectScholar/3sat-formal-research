import ResidualCNFParityEliminationSupportProjectionNative

/-! Replace only the provably constant outputs before removing now-unobserved definitions. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)

def zeroSupport (table : SupportTable) (v : Nat) : Bool := (supportAt table v).isEmpty

def knownTrue (table : SupportTable) (l : Literal Nat) : Bool :=
  zeroSupport table l.1 && !l.2

def foldConstantRow (table : SupportTable) (row : Clause Nat) : CNF Nat :=
  if row.any (knownTrue table) then [] else [row.filter fun l => !zeroSupport table l.1]

theorem foldConstantRow_eval (table : SupportTable) (row : Clause Nat) (a : Assignment)
    (sound : ∀ v, zeroSupport table v = true → a v = false) :
    (foldConstantRow table row).eval a = row.eval a := by
  by_cases known : row.any (knownTrue table) = true
  · have satisfied : row.eval a = true := by
      obtain ⟨l,used,hit⟩ := List.any_eq_true.mp known
      have checked := Bool.and_eq_true_iff.mp hit
      have polarity : l.2 = false := by simpa using checked.2
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(sound l.1 checked.1).trans polarity.symm⟩
    simp [foldConstantRow,known,satisfied]
  · apply Bool.eq_iff_iff.mpr
    simp only [foldConstantRow,ite_eq_right known,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
      Clause.eval_eq_true_iff,List.mem_filter]
    constructor
    · rintro ⟨l,⟨fromRow,_⟩,yes⟩
      exact ⟨l,fromRow,yes⟩
    · rintro ⟨l,used,yes⟩
      refine ⟨l,⟨used,?_⟩,yes⟩
      by_cases fixed : zeroSupport table l.1 = true
      · have polarity : l.2 = false := yes.symm.trans (sound l.1 fixed)
        exact (known (List.any_eq_true.mpr ⟨l,used,by simp [knownTrue,fixed,polarity]⟩)).elim
      · simp [fixed]

def foldConstants (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  let rows := header defs
  let table := compileSupports defs
  f.flatMap fun row => if rows.contains row then [row] else foldConstantRow table row

theorem foldConstants_eval {defs : List Binding} (ports : PortsEarlier defs) (unique : UniqueOutputs defs)
    (f : CNF Nat) (a : Assignment) (model : (header defs).eval a = true) :
    (foldConstants defs f).eval a = f.eval a := by
  have same : restoreAcyclic defs a = a := restoreAcyclic_unique ports model (fun _ _ => rfl)
  have sound (v : Nat) (hit : zeroSupport (compileSupports defs) v = true) : a v = false := by
    have empty : supportAt (compileSupports defs) v = [] := List.isEmpty_iff.mp hit
    have eval := (compileSupports_correct defs ports unique v).1 a
    rw [same,empty] at eval
    exact eval.symm
  apply Bool.eq_iff_iff.mpr
  rw [foldConstants,CNF.eval_flatMap_eq_true_iff,CNF.eval_eq_true_iff]
  have localEval (r : Clause Nat) :
      CNF.eval a (if (header defs).contains r then [r] else foldConstantRow (compileSupports defs) r) = r.eval a := by
    split
    · simp
    · exact foldConstantRow_eval _ _ _ sound
  simp only [localEval]

theorem foldConstants_retains_header (defs : List Binding) (f : CNF Nat) (present : header defs ⊆ f) :
    header defs ⊆ foldConstants defs f := by
  intro r seen
  apply List.mem_flatMap.mpr
  refine ⟨r,present seen,?_⟩
  simp [seen]

def simplifyConstants (f : CNF Nat) : CNF Nat :=
  let defs := discover f
  if checkAcyclic defs then foldConstants defs f else f

theorem simplifyConstants_sat (f : CNF Nat) : (simplifyConstants f).Satisfiable ↔ f.Satisfiable := by
  unfold simplifyConstants
  dsimp only
  split
  · rename_i ok
    obtain ⟨ports,unique⟩ := (checkAcyclic_exact ..).mp ok
    have included := discovered_present f
    constructor
    · rintro ⟨a,yes⟩
      have model := (CNF.eval_eq_true_iff ..).mpr fun r inHeader =>
        (CNF.eval_eq_true_iff ..).mp yes r (foldConstants_retains_header _ _ included inHeader)
      exact ⟨a,by rwa [← foldConstants_eval ports unique f a model]⟩
    · rintro ⟨a,yes⟩
      have model := (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp yes r (included used)
      exact ⟨a,by rwa [foldConstants_eval ports unique f a model]⟩
  · rfl

def simplifyAndDrop (f : CNF Nat) : CNF Nat := dropUnused (simplifyConstants f)

theorem simplifyAndDrop_sat (f : CNF Nat) : (simplifyAndDrop f).Satisfiable ↔ f.Satisfiable :=
  (dropUnused_sat _).trans (simplifyConstants_sat _)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

private theorem zeroSupport_poly :
    ComputableInPolyTime (fun p : SupportTable × Nat => zeroSupport p.1 p.2)
      (encPair encSupportTable encNat) encBool :=
  (listIsEmpty' encNat).comp supportAt_poly

private theorem knownTrue_poly :
    ComputableInPolyTime (fun p : SupportTable × Literal Nat => knownTrue p.1 p.2)
      (encPair encSupportTable encLit) encBool := by
  let lit := snd encSupportTable encLit
  have bits := zeroSupport_poly.comp ((fst encSupportTable encLit).prod lit.fst')
  exact bool_and' bits (bool_not.comp lit.snd')

set_option maxHeartbeats 740000 in
private theorem foldConstantRow_poly :
    ComputableInPolyTime (fun p : SupportTable × Clause Nat => foldConstantRow p.1 p.2)
      (encPair encSupportTable encRow) encCNF := by
  let table := fst encSupportTable encRow
  let row := snd encSupportTable encRow
  let v := snd encSupportTable encLit
  have found := anyWith
    (test := fun p : SupportTable × Literal Nat => knownTrue p.1 p.2) knownTrue_poly table row
  have keepLit := bool_not.comp (zeroSupport_poly.comp ((fst encSupportTable encLit).prod v.fst'))
  have keep := filterWith keepLit table row
  exact found.ite (const []) (cons' keep (const []))

set_option maxHeartbeats 850000 in
theorem foldConstants_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => foldConstants p.1 p.2) encProject encCNF := by
  let defs := fst encDefinitions encCNF
  let data := encPair encCNF encSupportTable
  let ctx := fst data encRow
  let row := snd data encRow
  have information := (header_poly.comp defs).prod (compileSupports_poly.comp defs)
  have hasClause : ComputableInPolyTime (fun q : CNF Nat × Clause Nat => q.1.contains q.2)
      (encPair (encList encRow) encRow) encBool :=
    contains (fst (encList encRow) encRow) (snd (encList encRow) encRow)
  have defining := hasClause.comp (ctx.fst'.prod row)
  have ordinary := foldConstantRow_poly.comp (ctx.snd'.prod row)
  exact flatMapWith (encP := data) (encA := encRow) (encB := encRow)
    (defining.ite (cons' row (const [])) ordinary) information (snd encDefinitions encCNF)

set_option maxHeartbeats 850000 in
theorem simplifyConstants_poly : ComputableInPolyTime simplifyConstants encCNF encCNF := by
  have test := checkAcyclic_poly.comp discover_poly
  let raw := id' (encIn := encCNF)
  have run := foldConstants_poly.comp (discover_poly.prod raw)
  exact (test.ite run raw).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 850000 in
theorem simplifyAndDrop_poly : ComputableInPolyTime simplifyAndDrop encCNF encCNF :=
  dropUnused_poly.comp simplifyConstants_poly

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.simplifyAndDrop_sat
#print axioms CanonicalResidual.ParityElimination.simplifyAndDrop_poly
