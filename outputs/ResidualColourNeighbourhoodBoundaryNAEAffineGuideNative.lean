import ResidualColourNeighbourhoodBoundaryNAEAffineGuideScope

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineClauseLearning (pin pin_poly)
open CanonicalResidual.BinaryTorsoPath.Articulation (regions regions_poly)

set_option maxRecDepth 21700
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev W := encList B
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Q := encPair C K

private theorem word_sum_poly : ComputableInPolyTime (List.sum : List Bool → Bool) W B := by
  have parity : ComputableInPolyTime wordParity W B := by
    unfold wordParity
    simp only [List.foldr_eq_foldl]
    apply foldl_of_bounded_growth (encA := B) (encL := W) (encB := B)
      (id' (encIn := W)) (const false) bool_xor (growth := 0)
    intro state word
    cases state <;> cases word <;> decide
  exact parity.of_enc_eq (fun x => congrArg B (wordParity_eq_sum x))

theorem equation_poly : ComputableInPolyTime rowEquation R E := by
  let labels := map (fst N B)
  let negated := map ((bool_not).comp (snd N B))
  let bits := word_sum_poly.comp negated
  let two := beq (length_list L) (const (encOut := encUnary) 2)
  exact (encAffineEquation_mk_polyTime N labels (bool_xor.comp (bits.prod two))).of_enc_eq (fun r => by
    simp [rowEquation,Function.comp_def,Bool.add_eq_xor]
    exact Bool.eq_iff_iff.mpr (by simp))

theorem chart_poly : ComputableInPolyTime chart C G := map equation_poly

theorem reported_poly : ComputableInPolyTime reported M B := by
  let possible := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let rest := (listIsEmpty' R).comp AffineSubsumption.trim_poly.snd'
  exact bool_and' possible rest

theorem undecided_rows_poly : ComputableInPolyTime undecidedRows C C :=
  AffineSubsumption.trim_poly.snd'.comp (chart_poly.prod id')

theorem accepts_poly : ComputableInPolyTime accepts C B := by
  let empty := (listIsEmpty' R).comp undecided_rows_poly
  let base := XORSAT.computableInPolyTime_solve.comp chart_poly
  let head := listHeadDWithInput undecided_rows_poly (const ([] : Row))
  let sys := cons' (pin_poly.comp (snd C L)) (chart_poly.comp (fst C L))
  have trial : ComputableInPolyTime (fun p : Formula × Lit => reported (pin p.2 :: chart p.1,p.1))
      (encPair C L) B := reported_poly.comp (sys.prod (fst C L))
  have offers := anyWithInput (test := fun (f : Formula) l => reported (pin l :: chart f,f)) head trial
  exact (empty.ite base offers).of_enc_eq (fun f => by cases rest : undecidedRows f <;> simp [accepts,rest])

private theorem body_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => localBody p.1 p.2) Q C := by
  let ctx := (fst Q R).snd'
  let rows := TwoTerminal.localRows_poly
  exact mapWithInput (f := fun (p : Formula × List Nat) r => GuidedAutarky.project p.2 r)
    rows (RetainedBoundary.interior_poly.comp (ctx.prod (snd Q R)))

theorem scopes_poly : ComputableInPolyTime scopes C Ks := by
  let live := CNF.computableInPolyTime_distinctVars N
  let arms := flatMapWithInput (f := fun f p => regions (f,p)) live regions_poly
  exact cons' live arms

theorem mask_poly : ComputableInPolyTime mask C K :=
  (flatten N).comp (filterWithInput (test := acceptsScope) scopes_poly (accepts_poly.comp body_poly))

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod mask_poly)

#print axioms chart_poly
#print axioms accepts_poly
#print axioms scopes_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
