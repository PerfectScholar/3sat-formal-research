import ResidualBinaryFrameSharedProjection

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)
open PinSummary.ExteriorScope

private abbrev G := XORSAT.encoding
private abbrev V := encNames
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev Q := GuardImplicationTable.encOracle
private abbrev O := encOption encBool
private abbrev I := encPair encUnary S

theorem interface_poly : ComputableInPolyTime interface S V := by
  let names := CNF.computableInPolyTime_distinctVars encNat
  let frameNames := names.comp (snd G C)
  let used := PhaseJoin.AffineRows.labels_poly.comp (fst G C)
  let arg := fst (encPair V V) encNat
  let v := snd (encPair V V) encNat
  have filter := filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v)
    (fst V V) (contains arg.snd' v)
  exact filter.comp (frameNames.prod used)

theorem clauseCheck_poly :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Clause Nat => clauseCheck p.1 p.2)
      (encPair Q R) encBool := by
  let oracle := fst Q R
  let row := snd Q R
  have empty := (listIsEmpty' L).comp row
  have first := (headD (encA := L) (encL := R) (0,false)).comp row
  have second := listHeadDWithInput ((listTail L).comp row) first
  have negate : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  have pair := (negate.comp first).prod second
  have check := GuardImplicationTable.precedes_poly.comp (oracle.prod pair)
  exact empty.ite oracle.fst' check

private def projectWith (p : GuardImplicationTable.Oracle × List Nat) : CNF Nat :=
  (BinaryCoreSummary.catalog p.2).filter (clauseCheck p.1)

private theorem projectWith_poly : ComputableInPolyTime projectWith (encPair Q V) C := by
  let p := fst (encPair Q V) R
  let r := snd (encPair Q V) R
  exact filterWithInput (test := fun (p : GuardImplicationTable.Oracle × List Nat) r => clauseCheck p.1 r)
    (GuardPrivate.catalog_poly.comp (snd Q V)) (clauseCheck_poly.comp (p.fst'.prod r))

private def projectInput (s : State) : GuardImplicationTable.Oracle × List Nat :=
  (GuardImplicationTable.build s.2, interface s)

private theorem projectInput_poly : ComputableInPolyTime projectInput S (encPair Q V) :=
  (GuardImplicationTable.build_poly.comp (snd G C)).prod interface_poly

theorem project_poly : ComputableInPolyTime project S C := by
  change ComputableInPolyTime (projectWith ∘ projectInput) S C
  exact ComputableInPolyTime.comp (encIn := S) (encMid := encPair Q V) (encOut := C)
    (f := projectWith) (g := projectInput) projectWith_poly projectInput_poly

theorem trim_poly : ComputableInPolyTime trim S S :=
  (fst G C).prod (AffineAbsorption.retain_poly.comp ((fst G C).prod project_poly))

theorem solveTrimmed_poly :
    ComputableInPolyTime (fun p : Nat × State => solveTrimmed p.1 p.2) I O := by
  let state := snd encUnary S
  have empty := (listIsEmpty' R).comp state.snd'
  have affine := (optionSome encBool).comp (XORSAT.computableInPolyTime_solve.comp state.fst')
  exact empty.ite affine Rolling.solve_poly

private def prepare (p : Nat × State) : Nat × State := (p.1,trim p.2)

private theorem prepare_poly : ComputableInPolyTime prepare I I :=
  (fst encUnary S).prod (trim_poly.comp (snd encUnary S))

theorem solve_poly : ComputableInPolyTime (fun p : Nat × State => solve p.1 p.2) I O := by
  let state := snd encUnary S
  have narrow : ComputableInPolyTime (fun p : Nat × State => p.2.2.all binary) I encBool :=
    allWithInput (test := fun (_ : Nat × State) r => binary r) state.snd'
      (unary_le' ((length_list L).comp (snd I R)) (const (encOut := encUnary) 2))
  have attempt := ComputableInPolyTime.comp (encIn := I) (encMid := I) (encOut := O)
    (f := fun p : Nat × State => solveTrimmed p.1 p.2) (g := prepare) solveTrimmed_poly prepare_poly
  exact narrow.ite attempt (const (encOut := O) none)

theorem decideCNF_poly (fallbackCap : Nat) : ComputableInPolyTime (decideCNF fallbackCap) C O := by
  have state := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := V) []))
  have limit : ComputableInPolyTime (fun f : CNF Nat => f.length) C encUnary := length_list R
  have attempt := ComputableInPolyTime.comp (encIn := C) (encMid := I) (encOut := O)
    (f := fun p : Nat × State => solve p.1 p.2) solve_poly (limit.prod state)
  have dispatch := optionElimWithInput (encC := O) (body := fun (_ : CNF Nat) b => some b)
    attempt (PrivateCover.decideCNF_poly fallbackCap) ((optionSome encBool).comp (snd C encBool))
  exact dispatch.of_enc_eq
    (fun f => by cases answer : solve f.length (AffineAbsorption.reduce (f,[])) <;> simp [decideCNF,answer])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection
