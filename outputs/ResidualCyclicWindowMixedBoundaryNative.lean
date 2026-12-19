import ResidualCyclicWindowMixedBoundary
import ResidualCyclicWindowLogBoundaryNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CommonNeighbors (proposed_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev Ns := encList N
private abbrev W := encBits
private abbrev J := encPair Ns (encPair C C)
private abbrev Q := encPair N (encPair N (encPair N N))
private abbrev S := encPair B (encPair B B)
private abbrev T := encList (encPair S S)
private abbrev BankCode := encList (encPair Q T)
private abbrev O := encOption B

private theorem shared_names_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => sharedNames p.1 p.2) (encPair Ns R) Ns := by
  let A := encPair Ns R
  let raw := (map (fst N B)).comp (snd Ns R)
  let clean := (AutarkyProfile.dedup_poly N).comp raw
  let picked := contains (fst A N).fst' (snd A N)
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) v => p.1.contains v) clean picked

private theorem mixed_row_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => mixedRow p.1 p.2)
    (encPair Ns R) B :=
  bool_or' supported_by_poly (unary_le' (const 2) ((length_list N).comp shared_names_poly))

theorem mixedSplit_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => mixedSplit p.1 p.2) (encPair C Ns) J := by
  let A := encPair C Ns
  let row := snd A R
  let test := mixed_row_poly.comp ((fst A R).snd'.prod row)
  let marked := filterWithInput (test := fun (p : Formula × List Nat) r => mixedRow p.2 r) (fst C Ns) test
  let core := filterWithInput (test := fun (p : Formula × List Nat) r => !(mixedRow p.2 r))
    (fst C Ns) (bool_not.comp test)
  exact (snd C Ns).prod (marked.prod core)

theorem wordPlan_poly :
    ComputableInPolyTime (fun p : BoundaryJob × List Bool => wordPlan p.1 p.2) (encPair J W) C := by
  let job := fst J W
  let bits := snd J W
  let pins := boundary_pins_poly.comp (job.fst'.prod bits)
  let left := job.snd'.fst'
  let remainder := SemanticSupport.FloodClosure.restrictList_poly.comp (left.prod pins)
  let accumulated := listAppend' pins ((flatten L).comp remainder)
  let safe := bool_and' (bool_not.comp (Probe.emptyRow_poly.comp remainder))
    (FourCube.ComponentFrames.consistent_poly.comp accumulated)
  exact safe.ite (cons' accumulated (const [])) (const [])

theorem mixedPlans_poly : ComputableInPolyTime (fun p : Formula × BoundaryJob => mixedPlans p.1 p.2)
    (encPair C J) C := by
  let A := encPair C J
  let wordInput := (fst C J).prod (snd C J).fst'
  let cert := wordPlan_poly.comp ((fst A W).snd'.prod (snd A W))
  exact flatMapWithInput (f := fun (p : Formula × BoundaryJob) bits => wordPlan p.2 bits)
    (boundedWords_poly.comp wordInput) cert

private theorem plans_test_poly :
    ComputableInPolyTime (fun p : Bank × Formula => p.2.any (acceptsPins p.1)) (encPair BankCode C) B := by
  let A := encPair BankCode C
  exact anyWithInput (test := fun (p : Bank × Formula) pins => acceptsPins p.1 pins) (snd BankCode C)
    (acceptsPins_poly.comp ((fst A R).fst'.prod (snd A R)))

theorem inspectUnitWork_poly :
    ComputableInPolyTime (fun p : UnitWork × List Nat => inspectUnitWork p.1 p.2)
      (encPair (encPair C C) Ns) O := by
  let job := fst (encPair C C) Ns
  let coreOrder := job.fst'.prod (snd (encPair C C) Ns)
  let bank := prepare_poly.comp coreOrder
  let test := plans_test_poly.comp (bank.prod job.snd')
  exact (valid_poly.comp coreOrder).ite ((optionSome B).comp test) (const none)

theorem runUnitWork_poly : ComputableInPolyTime runUnitWork (encPair C C) O := by
  have empty : ComputableInPolyTime (fun p : UnitWork => p.2.isEmpty) (encPair C C) B :=
    (beq (snd C C) (const (encOut := C) [])).of_enc_eq (fun ⟨_,ys⟩ => by cases ys <;> rfl)
  exact empty.ite (const (some false)) (findSome_poly (proposed_poly.comp (fst C C)) inspectUnitWork_poly)

theorem runMixed_poly :
    ComputableInPolyTime (fun p : Formula × BoundaryJob => runMixed p.1 p.2) (encPair C J) O := by
  let job := snd C J
  let size := (length_list N).comp job.fst'
  let cap := log_limit_poly.comp (fst C J)
  let work := job.snd'.snd'.prod mixedPlans_poly
  exact ((unary_le' size cap).ite (runUnitWork_poly.comp work) (const none)).of_enc_eq
    (fun _ => by simp only [runMixed,decide_eq_true_eq,Function.comp_apply])

theorem mixedProbe_poly : ComputableInPolyTime mixedProbe C O := by
  let job := mixedSplit_poly.comp (id'.prod mandatoryScope_poly)
  let solve := runMixed_poly.comp (id'.prod job)
  exact FiveBoundary.widthCheck_poly.ite solve (const none)

def mixedSolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (logBoundarySolve tailCap f).orElse (fun _ => mixedProbe f)

theorem mixedSolve_exact {tailCap : Nat} {f : Formula} {b : Bool} (found : mixedSolve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : logBoundarySolve tailCap f with
  | none => exact mixedProbe_exact (by simpa [mixedSolve,old] using found)
  | some v => exact logBoundarySolve_exact (old.trans (by simpa [mixedSolve,old] using found))

theorem mixedSolve_poly (tailCap : Nat) : ComputableInPolyTime (mixedSolve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (logBoundarySolve_poly tailCap) mixedProbe_poly

theorem mixedSolve_preserves {tailCap : Nat} {f : Formula} {b : Bool} (old : logBoundarySolve tailCap f = some b) :
    mixedSolve tailCap f = some b := by simp [mixedSolve,old]

def mixedDecision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (mixedSolve tailCap f).getD false

theorem mixed_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,mixedSolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (mixedDecision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (mixedSolve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨mixedDecision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ mixedDecision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [mixedDecision,(FiveBoundary.widthCheck_exact f).mpr valid,found]
      using (mixedSolve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [mixedDecision,valid,bad]

#print axioms mixedSplit_poly
#print axioms wordPlan_poly
#print axioms mixedPlans_poly
#print axioms inspectUnitWork_poly
#print axioms runUnitWork_poly
#print axioms mixedProbe_poly
#print axioms mixedSolve_exact
#print axioms mixedSolve_poly
#print axioms mixedSolve_preserves
#print axioms mixed_P_eq_NP_of_total_ternary

end CanonicalResidual.SettledCutBarriers.CyclicWindow
