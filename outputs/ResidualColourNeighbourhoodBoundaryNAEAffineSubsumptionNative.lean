import ResidualColourNeighbourhoodBoundaryNAEAffineSubsumptionSchedule

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open FourBoundary.Affine (Board)

set_option maxRecDepth 22500
set_option maxHeartbeats 3900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev X := XORSAT.encoding
private abbrev M := encPair X C
private abbrev O := encOption M
private abbrev FactsType := Bool × XORSAT.System
private abbrev Facts := encPair B X
private abbrev Bits := encList B

private theorem unequal_poly :
    ComputableInPolyTime (fun p : Literal Nat × Literal Nat => unequal p.1 p.2) (encPair L L) E := by
  let l := fst L L
  let r := snd L L
  let lower := binary_le' l.fst' r.fst'
  let a := lower.ite l.fst' r.fst'
  let b := lower.ite r.fst' l.fst'
  let vars := cons' a (cons' b (const []))
  let code := encAffineEquation_mk_polyTime N vars (beq l.snd' r.snd')
  exact code.of_enc_eq (fun d => by
    by_cases ordered : d.1.1 ≤ d.2.1
    · simp [unequal,ordered]
    · have reverse : d.2.1 ≤ d.1.1 := by omega
      simp [unequal,ordered,Nat.min_eq_right reverse,Nat.max_eq_left reverse])

private theorem equal_poly :
    ComputableInPolyTime (fun p : Literal Nat × Literal Nat => equal p.1 p.2) (encPair L L) E := by
  let l := fst L L
  let r := snd L L
  let vars := cons' l.fst' (cons' r.fst' (const []))
  exact encAffineEquation_mk_polyTime N vars (bool_not.comp (beq l.snd' r.snd'))

private theorem atIndex_poly (i : Nat) :
    ComputableInPolyTime (fun r : Row => r[i]?.getD (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))

private theorem pairs_poly : ComputableInPolyTime pairs R X := by
  let x := atIndex_poly 0
  let y := atIndex_poly 1
  let z := atIndex_poly 2
  let xy := unequal_poly.comp (x.prod y)
  let xz := unequal_poly.comp (x.prod z)
  let yz := unequal_poly.comp (y.prod z)
  let len := length_list L
  let two := beq len (const 2)
  let three := beq len (const 3)
  let nil := const (encIn := R) (encOut := X) []
  let code := two.ite (cons' xy nil) (three.ite (cons' xy (cons' xz (cons' yz nil))) nil)
  exact code.of_enc_eq (fun r => by
    obtain _ | ⟨l,_ | ⟨m,_ | ⟨n,_ | ⟨k,tail⟩⟩⟩⟩ := r <;> rfl)

private theorem short_poly : ComputableInPolyTime short R B := unary_le' (length_list L) (const 3)

private theorem requests_poly : ComputableInPolyTime requests C X := by
  have row : ComputableInPolyTime requestsFor R X := short_poly.ite pairs_poly (const [])
  exact (AutarkyProfile.dedup_poly E).comp
    (flatMapWithInput (f := fun (_ : Formula) r => requestsFor r) id' (row.comp (snd C R)))

private theorem report_poly : ComputableInPolyTime report M Facts := by
  let select : ComputableInPolyTime AffineClauseBatch.selected (encPair X Bits) X :=
    (map (fst E B)).comp ((filter (snd E B)).comp (zip E B))
  let joined := (fst X C).prod (requests_poly.comp (snd X C))
  let tmp := encPair X (encPair B Bits)
  let answer := snd X (encPair B Bits)
  let result := answer.fst'.prod (select.comp ((fst X (encPair B Bits)).prod answer.snd'))
  exact (result.comp (((snd X X).prod AffineSharedElimination.run_poly).comp joined)).of_enc_eq (fun _ => rfl)

private theorem denial_poly : ComputableInPolyTime denial R X := by
  let ctx := fst R L
  let l := snd R L
  let anchor := (atIndex_poly 0).comp ctx
  let code := mapWithInput (f := fun (r : Row) l => equal (r.headD (0,false)) l)
    (listTail L) (equal_poly.comp
      ((anchor.of_enc_eq (fun d => by rcases d with ⟨r,l⟩; cases r <;> rfl)).prod l))
  exact code

private theorem direct_poly :
    ComputableInPolyTime (fun d : XORSAT.System × Row => direct d.1 d.2) (encPair X R) B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (listAppend' (fst X R) (denial_poly.comp (snd X R))))

private theorem discharged_poly :
    ComputableInPolyTime (fun d : (XORSAT.System × FactsType) × Row => discharged d.1.1 d.1.2 d.2)
      (encPair (encPair X Facts) R) B := by
  let frame := encPair X Facts
  let input := encPair frame R
  let base := fst frame R
  let row := snd frame R
  let facts := (fst input E).fst'.snd'.snd'
  let query := snd input E
  let lookup := anyWithInput (test := fun (d : (XORSAT.System × FactsType) × Row) e => d.1.2.2.contains e)
    (pairs_poly.comp row) (contains facts query)
  let above := direct_poly.comp (base.fst'.prod row)
  exact base.snd'.fst'.ite ((short_poly.comp row).ite lookup above) (const true)

theorem trim_poly : ComputableInPolyTime trim M M := by
  let both := encPair M Facts
  let ctx := fst both R
  let row := snd both R
  let test := bool_not.comp (discharged_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod row))
  let filtered := filterWithInput
    (test := fun (d : Board × FactsType) r => !discharged d.1.1 d.2 r) (fst M Facts).snd' test
  exact (((fst M Facts).fst'.prod filtered).comp (id'.prod report_poly)).of_enc_eq (fun _ => rfl)

theorem seed_poly : ComputableInPolyTime seed M M := by
  let added := (NeutralWires.Quotient.parity_system_poly.comp NeutralWires.ParityClosure.edges_poly).comp (snd X C)
  exact (listAppend' (fst X C) added).prod (snd X C)

theorem step_poly : ComputableInPolyTime step M O := by
  let shrink := trim_poly.comp FourBoundary.Affine.Joint.normalize_poly
  let core := fst M M
  let pruned := snd M M
  let sizes := length_list R
  let less := unary_lt' (sizes.comp pruned.snd') (sizes.comp core.snd')
  let rewritten := (optionSome M).comp pruned
  let next := FiveBoundary.step_poly.comp core
  exact ((less.ite rewritten next).comp (id'.prod shrink)).of_enc_eq (fun s => by
    by_cases smaller : (trim (FourBoundary.Affine.Joint.normalize s)).2.length < s.2.length <;>
      simp [step,pruneNormalized,smaller])

theorem close_poly : ComputableInPolyTime close M M :=
  (FourBoundary.Affine.Joint.Mixed.closeWith_poly step_poly (fun h => step_bounds h)).of_enc_eq
    (fun s => congrArg M (run_agrees s.2.length s))

theorem solveBoard_poly : ComputableInPolyTime solveBoard M (encOption B) := by
  have finishCode : ComputableInPolyTime FiveBoundary.finish M (encOption B) :=
    FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (FourBoundary.Affine.Joint.Mixed.boundedVerdict_poly 7)
      FourBoundary.Affine.verdict_poly
  exact FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly
    (finishCode.comp (close_poly.comp seed_poly)) FiveBoundary.solveBoard_poly

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (solveBoard_poly.comp ((const []).prod id'))
    FiveBoundary.solve_poly

def decision (f : Formula) : Bool := FiveBoundary.widthCheck f && (solve f).getD false

theorem decision_poly : ComputableInPolyTime decision C B :=
  bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput solve_poly (const false))

theorem P_eq_NP_of_total_ternary
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision,decision_poly,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have check := (FiveBoundary.widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,check,found] using (solve_exact found).symm
  · have check : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,check]

#print axioms trim_poly
#print axioms seed_poly
#print axioms close_poly
#print axioms solveBoard_poly
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption
