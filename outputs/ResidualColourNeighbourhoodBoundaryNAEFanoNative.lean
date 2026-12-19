import ResidualColourNeighbourhoodBoundaryNAEFanoRead

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient (Triple)

set_option maxRecDepth 19000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev I := encPair N (encPair N E)
private abbrev O := encPair N E
private abbrev S := encPair O I
private abbrev Q := encPair C S
private abbrev T := encPair L (encPair L L)
private abbrev TS := encList T
private abbrev TT := encPair T T
private abbrev FTT := encPair C TT

theorem private_names_poly : ComputableInPolyTime privateNames S V := by
  let i := snd O I
  exact cons' i.fst' (cons' i.snd'.fst'
    (cons' i.snd'.snd'.fst' (cons' i.snd'.snd'.snd' (const []))))

private theorem names_poly : ComputableInPolyTime names S V := by
  let p := fst O I
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd' private_names_poly))

private theorem boundary_safe_poly : ComputableInPolyTime boundarySafe S B := by
  let p := fst O I
  have exposed : ComputableInPolyTime boundaryNames S V :=
    cons' p.fst' (cons' p.snd'.snd' private_names_poly)
  let size := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp exposed)
  let distinct := beq size (const (encOut := encUnary) 6)
  exact bool_and' distinct
    (bool_or' (beq p.snd'.fst' p.fst') (bool_not.comp (contains exposed p.snd'.fst')))

private theorem label_poly :
    ComputableInPolyTime (fun p : Site × Nat => label p.1 p.2) (encPair S N) L := by
  let i := snd S N
  exact (listGetD_binary 0 (names_poly.comp (fst S N)) i).prod (beq i (const 2))

private theorem rename_row_poly {A : Type} {encA : A ↪ List Bool}
    {p : A → Nat → Nat × Bool}
    (read : ComputableInPolyTime (fun q : A × Nat => p q.1 q.2) (encPair encA N) L) :
    ComputableInPolyTime (fun q : A × Row => q.2.map (SignedPropagationSubstitution.rename (p q.1)))
      (encPair encA R) R := by
  let scope := fst (encPair encA R) L
  let lit := snd (encPair encA R) L
  let rep := read.comp (scope.fst'.prod lit.fst')
  let sign := rep.snd'.ite (bool_not.comp lit.snd') lit.snd'
  exact mapWithInput
    (f := fun (q : A × Row) l => SignedPropagationSubstitution.rename (p q.1) l)
    (snd encA R) (rep.fst'.prod sign)

theorem body_poly : ComputableInPolyTime body S C :=
  mapWithInput (f := fun s r => r.map (SignedPropagationSubstitution.rename (label s)))
    (const (encOut := C) template) (rename_row_poly label_poly)

theorem touches_poly :
    ComputableInPolyTime (fun p : Site × Row => touches p.1 p.2) (encPair S R) B := by
  let ctx := fst (encPair S R) L
  let l := snd (encPair S R) L
  exact anyWithInput (test := fun (p : Site × Row) l => (privateNames p.1).contains l.1)
    (snd S R) (contains (private_names_poly.comp ctx.fst') l.fst')

theorem ready_poly :
    ComputableInPolyTime (fun p : Formula × Site => ready p.1 p.2) Q B := by
  let f := fst C S
  let s := snd C S
  let src := fst Q R
  let row := snd Q R
  let bodyRows := body_poly.comp s
  have matched := allWithInput (test := fun (p : Formula × Site) r => Quotient.hasMatch p.1 r)
    bodyRows (Quotient.has_match_poly.comp (src.fst'.prod row))
  have safe := allWithInput
    (test := fun (p : Formula × Site) r => !touches p.2 r || Quotient.hasMatch (body p.2) r) f
    (bool_or' (bool_not.comp (touches_poly.comp (src.snd'.prod row)))
      (Quotient.has_match_poly.comp ((body_poly.comp src.snd').prod row)))
  exact bool_and' (bool_and' (boundary_safe_poly.comp s) matched) safe

private theorem collapse_poly :
    ComputableInPolyTime (fun p : Site × Nat => collapse p.1 p.2) (encPair S N) L := by
  let s := fst S N
  let x := snd S N
  let ports := s.fst'
  let equal := beq x ports.snd'.fst'
  let other := bool_or' (beq x ports.snd'.snd') (contains (private_names_poly.comp s) x)
  exact equal.ite (ports.fst'.prod (const false))
    (other.ite (ports.fst'.prod (const true)) (x.prod (const false)))

theorem contract_poly :
    ComputableInPolyTime (fun p : Formula × Site => contract p.1 p.2) Q C := by
  let src := fst Q R
  let row := snd Q R
  let s := src.snd'
  have remaining := filterWithInput (test := fun (p : Formula × Site) r => !touches p.2 r)
    (fst C S) (bool_not.comp (touches_poly.comp (s.prod row)))
  have changed := mapWithInput
    (f := fun (p : Formula × Site) r => r.map (SignedPropagationSubstitution.rename (collapse p.2)))
    remaining ((rename_row_poly collapse_poly).comp (s.prod row))
  exact (filter (bool_not.comp HornPair.tautology_poly)).comp changed

private theorem turns_poly : ComputableInPolyTime turns R TS := by
  let t := id' (encIn := T)
  have flip : ComputableInPolyTime reverseTail T T := t.fst'.prod (t.snd'.snd'.prod t.snd'.fst')
  exact listAppend' Quotient.views_poly ((map flip).comp Quotient.views_poly)

theorem all_turns_poly : ComputableInPolyTime allTurns C TS :=
  flatMapWithInput (f := fun (_ : Formula) r => turns r) id' (turns_poly.comp (snd C R))

private theorem seeds_poly : ComputableInPolyTime seeds C TS := by
  let t := id' (encIn := T)
  let pair := t.snd'
  let middle := bool_not.comp (beq t.fst'.snd' pair.fst'.snd')
  let end' := bool_not.comp (beq t.fst'.snd' pair.snd'.snd')
  have good : ComputableInPolyTime seed T B := bool_and' middle end'
  exact (filter good).comp all_turns_poly

private theorem ports_poly :
    ComputableInPolyTime (fun p : Formula × (Nat × Nat) => portChoices p.1 p.2.1 p.2.2)
      (encPair C E) V := by
  let p := fst (encPair C E) T
  let t := snd (encPair C E) T
  let u := t.snd'.fst'
  let v := t.snd'.snd'
  let tailTest := bool_and' (beq u.fst' p.snd'.fst') (beq v.fst' p.snd'.snd')
  let signTest := bool_and' (beq t.fst'.snd' u.snd') (beq t.fst'.snd' v.snd')
  have filtered := filterWithInput (test := fun (p : Formula × (Nat × Nat)) t => portMatch p.2.1 p.2.2 t)
    (all_turns_poly.comp (fst C E)) (bool_and' tailTest signTest)
  exact (map ((fst L (encPair L L)).fst')).comp filtered

private theorem paired_poly :
    ComputableInPolyTime (fun p : Formula × Triple × Triple => paired p.1 p.2.1 p.2.2)
      FTT (encList S) := by
  let f := fst C TT
  let tu := snd C TT
  let t := tu.fst'
  let u := tu.snd'
  let k3 := t.snd'.fst'.fst'
  let k4 := u.snd'.fst'.fst'
  let k5 := u.snd'.snd'.fst'
  let k6 := t.snd'.snd'.fst'
  let interior := k3.prod (k4.prod (k5.prod k6))
  let left := ports_poly.comp (f.prod (k3.prod k4))
  let right := ports_poly.comp (f.prod (k3.prod k5))
  let p := fst FTT N
  let q := fst (encPair FTT N) N
  let r := snd (encPair FTT N) N
  let spare := t.fst'.fst'.comp q.fst'
  let assemble := (q.snd'.prod (r.prod spare)).prod (interior.comp q.fst')
  have options := mapWithInput
    (f := fun (p : (Formula × Triple × Triple) × Nat) r =>
      ((p.2,r,p.1.2.1.1.1),innerFrom p.1.2.1 p.1.2.2))
    (right.comp p) assemble
  have both := flatMapWithInput (f := fun (p : Formula × Triple × Triple) l =>
      let i := innerFrom p.2.1 p.2.2
      (portChoices p.1 i.1 i.2.2.1).map (fun r => ((l,r,p.2.1.1.1),i)))
    left options
  exact (beq t.fst'.fst' u.fst'.fst').ite both (const [])

theorem candidates_poly : ComputableInPolyTime candidates C (encList S) := by
  let ctx := fst (encPair C T) T
  let u := snd (encPair C T) T
  have pairings := flatMapWithInput (f := fun (p : Formula × Triple) u => paired p.1 p.2 u)
    (seeds_poly.comp (fst C T)) (paired_poly.comp (ctx.fst'.prod (ctx.snd'.prod u)))
  exact flatMapWithInput (f := fun (f : Formula) t => (seeds f).flatMap (paired f t))
    seeds_poly pairings

theorem pick_poly : ComputableInPolyTime pick C (encOption S) :=
  findWithInput (test := ready) candidates_poly ready_poly

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := contract) pick_poly id' contract_poly

#print axioms ready_poly
#print axioms contract_poly
#print axioms candidates_poly
#print axioms pick_poly
#print axioms step_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract
