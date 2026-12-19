import ResidualPhaseGuardCoverQueries

namespace CanonicalResidual.ProjectionWidth.GuardCover.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineCertificate (assumptions_poly)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := BinarySubstitution.encCNF
private abbrev K := encList encNat
private abbrev P := encPair C C
private abbrev Q := encList C

private theorem inside_poly :
    ComputableInPolyTime (fun p : Cut × Clause Nat => inside p.1 p.2) (encPair K R) R := by
  let E := encPair K R
  exact filterWithInput (snd K R) (contains (fst E L).fst' (snd E L).fst')

private theorem outside_poly :
    ComputableInPolyTime (fun p : Cut × Clause Nat => outside p.1 p.2) (encPair K R) R := by
  let E := encPair K R
  exact filterWithInput (snd K R) (bool_not.comp (contains (fst E L).fst' (snd E L).fst'))

private theorem allContained_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains) (encPair R R) encBool := by
  let E := encPair R R
  exact allWithInput (fst R R) (contains (fst E L).snd' (snd E L))

theorem selected_poly :
    ComputableInPolyTime (fun p : Cut × Clause Nat × CNF Nat => selected p.1 p.2.1 p.2.2)
      (encPair K (encPair R C)) C := by
  let E := encPair K (encPair R C)
  let params := fst E R
  let row := snd E R
  let exterior := outside_poly.comp (params.fst'.prod row)
  have test := allContained_poly.comp (exterior.prod params.snd'.fst')
  have filtered := filterWithInput (test := fun (p : Cut × Clause Nat × CNF Nat) c =>
    (outside p.1 c).all p.2.1.contains) (snd K (encPair R C)).snd' test
  exact mapWithInput (f := fun (p : Cut × Clause Nat × CNF Nat) c => inside p.1 c)
    filtered (inside_poly.comp (params.fst'.prod row))

private theorem removeLiteral_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => removeLiteral p.1 p.2) (encPair R L) R := by
  let E := encPair R L
  exact filterWithInput (fst R L) (bool_not.comp (beq (snd E L) (fst E L).snd'))

private theorem side_poly :
    ComputableInPolyTime (fun p : Unate.Phases × Bool => side p.1 p.2) (encPair P encBool) C := by
  let sides := fst P encBool
  exact (snd P encBool).ite sides.snd' sides.fst'

abbrev Recipe := Cut × Unate.Phases × Clause Nat
private abbrev ERecipe := encPair K (encPair P R)

private theorem repairFormula_poly (bits : List Bool) :
    ComputableInPolyTime (fun p : Recipe => repairFormula p.1 p.2.1 p.2.2 p.2.2 bits) ERecipe C := by
  let pair := encPair L encBool
  let recipe := fst ERecipe pair
  let literal := (snd ERecipe pair).fst'
  let flag := (snd ERecipe pair).snd'
  have schedule := (zip L encBool).comp (((snd K (encPair P R)).snd').prod (const bits))
  have shortened := removeLiteral_poly.comp (recipe.snd'.snd'.prod literal)
  have source := side_poly.comp (recipe.snd'.fst'.prod flag)
  exact flatMapWithInput
    (f := fun (p : Recipe) (choice : Literal Nat × Bool) =>
      selected p.1 (removeLiteral p.2.2 choice.1) (side p.2.1 choice.2))
    schedule (selected_poly.comp (recipe.fst'.prod (shortened.prod source)))

private theorem repairOptions_poly :
    ComputableInPolyTime (fun p : Recipe => repairOptions p.1 p.2.1 p.2.2) ERecipe Q :=
  mapConst (codes 4) (fun bits _ => repairFormula_poly bits)

private theorem selectedSide_poly (phase : Bool) :
    ComputableInPolyTime (fun p : Recipe => selected p.1 p.2.2 (side p.2.1 phase)) ERecipe C := by
  let fields := snd K (encPair P R)
  let source := side_poly.comp (fields.fst'.prod (const phase))
  exact selected_poly.comp ((fst K (encPair P R)).prod (fields.snd'.prod source))

abbrev Query := Recipe × CNF Nat
def encQuery : Query ↪ List Bool := encPair ERecipe C

private theorem appendQuery_poly :
    ComputableInPolyTime
      (fun p : ((Query × Clause Nat) × Clause Nat) × CNF Nat =>
        AffineCertificate.assumptions p.1.1.2 ++ AffineCertificate.assumptions p.1.2 ++ p.2 ++ p.1.1.1.2)
      (encPair (encPair (encPair encQuery R) R) C) C := by
  let base := encPair (encPair encQuery R) R
  let source := fst base C
  let left := assumptions_poly.comp source.fst'.snd'
  let right := assumptions_poly.comp source.snd'
  exact listAppend' (listAppend' (listAppend' left right) (snd base C)) source.fst'.fst'.snd'

theorem queries_poly :
    ComputableInPolyTime (fun p : Query => queries p.1.1 p.1.2.1 p.1.2.2 p.2) encQuery Q := by
  have mapRepairs :
      ComputableInPolyTime
        (fun p : (Query × Clause Nat) × Clause Nat =>
          (repairOptions p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2).map fun repair =>
            AffineCertificate.assumptions p.1.2 ++ AffineCertificate.assumptions p.2 ++ repair ++ p.1.1.2)
        (encPair (encPair encQuery R) R) Q :=
    mapWithInput (repairOptions_poly.comp (fst (encPair encQuery R) R).fst'.fst') appendQuery_poly
  have scanRight :
      ComputableInPolyTime
        (fun p : Query × Clause Nat =>
          (selected p.1.1.1 p.1.1.2.2 p.1.1.2.1.2).flatMap fun v =>
            (repairOptions p.1.1.1 p.1.1.2.1 p.1.1.2.2).map fun repair =>
              AffineCertificate.assumptions p.2 ++ AffineCertificate.assumptions v ++ repair ++ p.1.2)
        (encPair encQuery R) Q :=
    flatMapWithInput (selectedSide_poly true |>.comp (fst encQuery R).fst') mapRepairs
  exact flatMapWithInput (selectedSide_poly false |>.comp (fst ERecipe C)) scanRight

theorem hasMiss_poly :
    ComputableInPolyTime (fun p : Query => hasMiss p.1.1 p.1.2.1 p.1.2.2 p.2) encQuery encBool :=
  anyWithInput (test := fun (_ : Query) q => TwoSAT.solve q) queries_poly
    (TwoSAT.computableInPolyTime_solve.comp (snd encQuery C))

theorem legalCheck_poly :
    ComputableInPolyTime (fun p : Recipe × Clause Nat => legalCheck p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair ERecipe R) encBool := by
  let request := fst ERecipe R
  have target := cons' (snd ERecipe R) (const (encOut := C) [])
  have one (b : Bool) := JointPivot.implies_poly.comp
    (((selectedSide_poly b).comp request).prod target)
  exact bool_and' (one false) (one true)

theorem bodyOptions_poly :
    ComputableInPolyTime (fun p : Cut × Unate.Phases => bodyOptions p.1 p.2) (encPair K P) C := by
  let source := encPair K P
  let one := encPair source R
  have union : ComputableInPolyTime (fun p : (Cut × Unate.Phases) × Clause Nat × Clause Nat =>
      ((outside p.1.1 p.2.1) ++ (outside p.1.1 p.2.2)).dedup)
      (encPair source (encPair R R)) R := by
    let cut := (fst source (encPair R R)).fst'
    let both := snd source (encPair R R)
    exact (AutarkyProfile.dedup_poly L).comp (listAppend'
      (outside_poly.comp (cut.prod both.fst')) (outside_poly.comp (cut.prod both.snd')))
  have reorganize : ComputableInPolyTime
      (fun p : ((Cut × Unate.Phases) × Clause Nat) × Clause Nat => (p.1.1,(p.1.2,p.2)))
      (encPair one R) (encPair source (encPair R R)) := by fun_prop
  have right := mapWithInput (f := fun (p : (Cut × Unate.Phases) × Clause Nat) v =>
      ((outside p.1.1 p.2) ++ (outside p.1.1 v)).dedup)
    ((snd K P).snd'.comp (fst source R)) (union.comp reorganize)
  exact flatMapWithInput
    (f := fun (p : Cut × Unate.Phases) u => p.2.2.map fun v => ((outside p.1 u) ++ (outside p.1 v)).dedup)
    (snd K P).fst' right

end CanonicalResidual.ProjectionWidth.GuardCover.Symbolic
