import ResidualCyclicWindowImplicationProbeBarrier
import ResidualCyclicWindowDegreeGuidanceNative
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open ThreeSATThree (numberCopy computableInPolyTime_numberCopy)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev R := encClause N
private abbrev Ns := encList N
private abbrev Groups := encList Ns
private abbrev I := encPair N (encPair U U)
private abbrev Is := encList I

abbrev encCopyQuery : CopyQuery ↪ List Bool := encPair C (encPair Ns Groups)

theorem copyCore_poly : ComputableInPolyTime copyCore C C :=
  (CNF.computableInPolyTime_relabel computableInPolyTime_numberCopy).comp (CNF.computableInPolyTime_occurrenceClauses N)

private theorem copy_occurrences_poly : ComputableInPolyTime (fun p : Formula × Nat =>
    (p.1.occurrenceCopies p.2).map numberCopy) (encPair C N) Ns := by
  let A := encPair C N
  let allCopies := (CNF.computableInPolyTime_vars I).comp
    ((CNF.computableInPolyTime_occurrenceClauses N).comp (fst C N))
  let belongs := beq (snd A I).fst' (fst A I).snd'
  let keep := filterWithInput (test := fun (p : Formula × Nat) x => x.1 == p.2) allCopies belongs
  exact (map computableInPolyTime_numberCopy).comp keep

theorem copyCycleLists_poly : ComputableInPolyTime copyCycleLists C Groups :=
  mapWithInput (f := fun (f : Formula) u => (f.occurrenceCopies u).map numberCopy)
    (CNF.computableInPolyTime_distinctVars N) copy_occurrences_poly

theorem copyOrder_poly : ComputableInPolyTime copyOrder C Ns := by
  let labels := (CNF.computableInPolyTime_vars N).comp copyCore_poly
  let rowCount := (length_list R).comp (fst C U)
  let padName := computableInPolyTime_numberCopy.comp ((const (0 : Nat)).prod (rowCount.prod (snd C U)))
  let pad := mapWithInput (f := fun (f : Formula) j => numberCopy (0,f.length,j))
    (const (encOut := encList U) (List.range 4)) padName
  exact listAppend' labels pad

theorem presentCopies_poly : ComputableInPolyTime presentCopies C encCopyQuery :=
  copyCore_poly.prod (copyOrder_poly.prod copyCycleLists_poly)

theorem cycleWires_poly : ComputableInPolyTime cycleWires Groups C :=
  flatMapWithInput (f := fun (_ : List (List Nat)) group => CNF.implicationCycle group) id'
    ((CNF.computableInPolyTime_implicationCycle N).comp (snd Groups Ns))

theorem wiredFormula_poly : ComputableInPolyTime wiredFormula encCopyQuery C :=
  listAppend' (fst C (encPair Ns Groups)) (cycleWires_poly.comp (snd C (encPair Ns Groups)).snd')

theorem copyCertificate_poly : ComputableInPolyTime copyCertificate encCopyQuery B := by
  let q := id' (encIn := encCopyQuery)
  let width := FiveBoundary.widthCheck_poly.comp q.fst'
  let localCheck := valid_poly.comp (q.fst'.prod q.snd'.fst')
  let used := (flatten N).comp q.snd'.snd'
  let distinct := beq ((AutarkyProfile.dedup_poly N).comp used) used
  let vars := (CNF.computableInPolyTime_distinctVars N).comp wiredFormula_poly
  let work := wiredFormula_poly.comp (fst encCopyQuery N)
  let degree := (length_list N).comp (neighbor_names_poly.comp (work.prod (snd encCopyQuery N)))
  let degreeCheck := allWithInput
    (test := fun (q : CopyQuery) v => decide ((neighborNames (wiredFormula q) v).length ≤ 4))
    vars (unary_le' degree (const 4))
  exact bool_and' (bool_and' (bool_and' width localCheck) distinct) degreeCheck

theorem keptSource_poly : ComputableInPolyTime keptSource C C :=
  (bool_and' FiveBoundary.widthCheck_poly (bool_not.comp Probe.emptyRow_poly)).ite id'
    (const ([[(0,false)],[(0,true)]] : Formula))

theorem presentForReduction_poly : ComputableInPolyTime presentForReduction C encCopyQuery :=
  presentCopies_poly.comp keptSource_poly

theorem copy_reduction_exact (f : Formula) : presentForReduction f ∈ cyclicWiredSAT ↔ f ∈ ThreeSAT := by
  change copyCertificate (presentCopies (keptSource f)) = true ∧
    (wiredFormula (presentCopies (keptSource f))).Satisfiable ↔ _
  rw [and_iff_right (copies_certificate (keptSource_wide f)),copies_exact,keptSource_exact]

private def forgetCertificate (q : CopyQuery) : Formula :=
  if copyCertificate q then wiredFormula q else [[]]

private theorem forget_certificate_poly : ComputableInPolyTime forgetCertificate encCopyQuery C :=
  copyCertificate_poly.ite wiredFormula_poly (const [[]])

private theorem forget_certificate_exact (q : CopyQuery) :
    q ∈ cyclicWiredSAT ↔ forgetCertificate q ∈ ThreeSAT := by
  change (copyCertificate q = true ∧ (wiredFormula q).Satisfiable) ↔
    ((∀ r ∈ forgetCertificate q,r.length ≤ 3) ∧ (forgetCertificate q).Satisfiable)
  by_cases ok : copyCertificate q = true
  · have coreWide : ∀ r ∈ q.1,r.length ≤ 3 := by
      have initial := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
      exact fun r used => of_decide_eq_true (List.all_eq_true.mp initial r used)
    simp only [ok,true_and,forgetCertificate,ite_true]
    exact (and_iff_right (wired_width coreWide)).symm
  · simp [ok,forgetCertificate,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]

theorem cyclicWiredSAT_npComplete : NPComplete encCopyQuery cyclicWiredSAT := by
  have into : PolyTimeReducible C encCopyQuery ThreeSAT cyclicWiredSAT :=
    ⟨presentForReduction,presentForReduction_poly,(fun f => (copy_reduction_exact f).symm)⟩
  have back : PolyTimeReducible encCopyQuery C cyclicWiredSAT ThreeSAT :=
    ⟨forgetCertificate,forget_certificate_poly,forget_certificate_exact⟩
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans into⟩

theorem P_eq_NP_of_certified_cycle_wires (run : CopyQuery → Bool)
    (time : ComputableInPolyTime run encCopyQuery B)
    (exactness : ∀ q, run q = true ↔ q ∈ cyclicWiredSAT)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  cyclicWiredSAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr ⟨run,time,fun q => (exactness q).symm⟩) enc

#print axioms presentCopies_poly
#print axioms copyCertificate_poly
#print axioms presentForReduction_poly
#print axioms copy_reduction_exact
#print axioms cyclicWiredSAT_npComplete
#print axioms P_eq_NP_of_certified_cycle_wires

end CanonicalResidual.SettledCutBarriers.CyclicWindow
