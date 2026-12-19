import ResidualAffineHorn
import ResidualHornOrientationNative
import ResidualPhaseAffineMixedNative

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem encEqn encNames)
open TernaryTable (assignment Sample)

private abbrev encData := encPair encSystem encCNF
abbrev encQuery := encPair encData encNames
abbrev encPoint := encPair encQuery encNames
private abbrev encPart := encPair (encPair encNames encNames) encEqn

private theorem names_poly (visible : Bool) :
    ComputableInPolyTime (fun p : List Nat × Eqn =>
      p.2.vars.filter fun v => if visible then !p.1.contains v else p.1.contains v)
      (encPair encNames encEqn) encNames := by
  let arg := encPair encNames encEqn
  let source := encAffineEquation_vars_polyTime encNat (snd encNames encEqn)
  let saw := contains (fst arg encNat).fst' (snd arg encNat)
  cases visible
  · exact filterWithInput source saw
  · exact filterWithInput source (bool_not.comp saw)

theorem linkRows_poly : ComputableInPolyTime (fun p : List Nat × Bool => linkRows p.1 p.2)
    (encPair encNames encBool) encCNF := by
  let arg := encPair encNames encBool
  let xs := fst encNames encBool
  let b := snd encNames encBool
  let len := (length_list encNat).comp xs
  let x := (headD (encA := encNat) (encL := encNames) 0).comp xs
  let y := listGetDWithInput xs (const 1) 0
  let endRow := const (encIn := arg) (encOut := BatchBinary.encRow) ([] : Clause Nat)
  let endCNF := const (encIn := arg) (encOut := encCNF) ([] : CNF Nat)
  have zero := b.ite (const ([[]] : CNF Nat)) endCNF
  have one := cons' (cons' (x.prod b) endRow) endCNF
  have left := cons' (x.prod (const false)) (cons' (y.prod (bool_not.comp b)) endRow)
  have right := cons' (x.prod (const true)) (cons' (y.prod b) endRow)
  have two := cons' left (cons' right endCNF)
  have machine := (decide_eq' len (const 0)).ite zero
    ((decide_eq' len (const 1)).ite one ((decide_eq' len (const 2)).ite two endCNF))
  exact machine.of_enc_eq (fun ⟨vs,b⟩ => by
    rcases vs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> cases b <;> rfl)

private theorem conditionData_poly : ComputableInPolyTime
    (fun p : (List Nat × Sample) × Eqn => (inside p.1.1 p.2,offset p.1.1 (assignment p.1.2) p.2))
      encPart (encPair encNames encBool) := by
  let pair := fst (encPair encNames encNames) encEqn
  let row := snd (encPair encNames encNames) encEqn
  let args := pair.fst'.prod row
  have visible := (names_poly true).comp args
  have hidden := (names_poly false).comp args
  let data := (fst encPart encNat).fst'.snd'
  have bits := mapToBitsWithInput (f := fun (p : (List Nat × Sample) × Eqn) v => p.1.2.contains v)
    visible (contains data (snd encPart encNat))
  have parity := XORSAT.computableInPolyTime_sum.comp bits
  have rhs := encAffineEquation_rhs_polyTime encNat row
  exact hidden.prod (bool_xor.comp (rhs.prod parity))

theorem conditionEquation_poly : ComputableInPolyTime
    (fun p : (List Nat × Sample) × Eqn => conditionEquation p.1.1 (assignment p.1.2) p.2) encPart encEqn := by
  have make : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
      (encPair encNames encBool) encEqn := by fun_prop
  exact make.comp conditionData_poly

private theorem affinePart_poly : ComputableInPolyTime
    (fun p : (List Nat × Sample) × Eqn => affinePart p.1.1 (assignment p.1.2) p.2) encPart encCNF := by
  exact linkRows_poly.comp conditionData_poly

theorem fits_poly : ComputableInPolyTime fits encQuery encBool := by
  let ctx := fst encQuery encEqn
  have vars := (names_poly false).comp (ctx.snd'.prod (snd encQuery encEqn))
  exact allWithInput (fst encData encNames).fst' (unary_le' ((length_list encNat).comp vars) (const 2))

theorem combined_poly : ComputableInPolyTime (fun p : Query × Sample => combined p.1 (assignment p.2))
    encPoint encCNF := by
  let q := fst encQuery encNames
  let b := snd encQuery encNames
  let rows := q.fst'.fst'
  let ctx := fst encPoint encEqn
  let aff := flatMapWithInput (encB := BatchBinary.encRow)
    (f := fun (p : Query × Sample) e => affinePart p.1.2 (assignment p.2) e)
    rows (affinePart_poly.comp ((ctx.fst'.snd'.prod ctx.snd').prod (snd encPoint encEqn)))
  let cnf := HornBlock.residual_poly.comp ((q.fst'.snd'.prod q.snd').prod b)
  exact listAppend' cnf aff

theorem evaluate_poly : ComputableInPolyTime evaluate encPoint (encOption encBool) :=
  (fits_poly.comp (fst encQuery encNames)).ite (HornBlock.Orientation.decideHorn_poly.comp combined_poly) (const none)

def extract (q : HornBlock.Query) : Query :=
  let mixed := Neighbourhood.MixedAffine.detach (Neighbourhood.MixedAffine.fromCNF q.1)
  ((AffineRows.normalize (XORSAT.labels mixed.1) mixed.1,mixed.2.1.1),q.2)

theorem extract_exact (q : HornBlock.Query) (a : Assignment) : original (extract q) a = q.1.eval a := by
  let split := Neighbourhood.MixedAffine.fromCNF q.1
  have old := Neighbourhood.MixedAffine.detach_exact split a
  have h : AffineRows.test (extract q).1.1 a = true ↔ (Neighbourhood.MixedAffine.detach split).1.Holds a := by
    rw [AffineRows.test_exact]
    exact AffineRows.normalize_eval _ _
  apply Bool.eq_iff_iff.mpr
  rw [original,Bool.and_eq_true,h]
  simpa [split,Neighbourhood.MixedAffine.Valid,Neighbourhood.MixedAffine.detach,Neighbourhood.MixedAffine.fromCNF,
    Neighbourhood.eval,Neighbourhood.evalGroup,Neighbourhood.MixedAffine.common,extract] using old

theorem extract_poly : ComputableInPolyTime extract HornBlock.encQuery encQuery := by
  let f := fst encCNF encNames
  let found := Neighbourhood.MixedAffine.detach_poly.comp (Neighbourhood.MixedAffine.fromCNF_poly.comp f)
  let rows := found.fst'
  let vars := AffineRows.labels_poly.comp rows
  let norm := AffineRows.normalize_poly.comp (vars.prod rows)
  exact (norm.prod found.snd'.fst'.fst').prod (snd encCNF encNames)

def evaluateCNF (p : HornBlock.Query × Sample) : Option Bool := evaluate (extract p.1,p.2)

theorem evaluateCNF_exact {q : HornBlock.Query} {xs : Sample} {b : Bool} (h : evaluateCNF (q,xs) = some b) :
    b = project q.1.eval q.2 (assignment xs) := by
  have got := ((evaluate_spec (extract q) xs b).mp h).2.2
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using got

theorem evaluateCNF_poly : ComputableInPolyTime evaluateCNF HornBlock.encPoint (encOption encBool) :=
  evaluate_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluate_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNF_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNF_poly
