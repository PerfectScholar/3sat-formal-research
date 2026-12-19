import ResidualCyclicWindowLogBoundary
import ResidualCyclicWindowDegreeGuidanceNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SameScopeTrim (value value_poly)
open CommonNeighbors (proposed_poly)

local notation "rowBudget_poly" =>
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.budget_poly

set_option maxRecDepth 22500
set_option maxHeartbeats 8000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev Ns := encList N
private abbrev W := encBits
private abbrev Ws := encList W
private abbrev J := encPair Ns (encPair C C)
private abbrev Ready := encPair Ns (encPair C Ws)
private abbrev Q := encPair N (encPair N (encPair N N))
private abbrev S := encPair B (encPair B B)
private abbrev T := encList (encPair S S)
private abbrev Entry := encPair Q T
private abbrev BankCode := encList Entry
private abbrev O := encOption B

theorem mandatoryScope_poly : ComputableInPolyTime mandatoryScope C Ns :=
  (map (fst N Ns)).comp highDegrees_poly

theorem supported_by_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => supportedBy p.1 p.2) (encPair Ns R) B := by
  let A := encPair Ns R
  let names := (fst A L).fst'
  let v := (snd A L).fst'
  exact allWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd Ns R) (contains names v)

theorem boundarySplit_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => boundarySplit p.1 p.2) (encPair C Ns) J := by
  let A := encPair C Ns
  let test := supported_by_poly.comp ((fst A R).snd'.prod (snd A R))
  let yes := filterWithInput (test := fun (p : Formula × List Nat) r => supportedBy p.2 r) (fst C Ns) test
  let no := filterWithInput (test := fun (p : Formula × List Nat) r => !(supportedBy p.2 r))
    (fst C Ns) (bool_not.comp test)
  exact (snd C Ns).prod (yes.prod no)

theorem log_limit_poly : ComputableInPolyTime logLimit C U :=
  unary_mul' (const 2) rowBudget_poly

theorem boundedWords_poly : ComputableInPolyTime
    (fun p : Formula × List Nat => boundedWords p.1 p.2) (encPair C Ns) Ws := by
  let cap := unary_min' ((length_list N).comp (snd C Ns)) (log_limit_poly.comp (fst C Ns))
  apply bitsEnumList_of_polyBounded cap
  have count : ComputableInPolyTime (fun p : Formula × List Nat => p.1.length + 1) (encPair C Ns) U :=
    unary_add' ((length_list R).comp (fst C Ns)) (const 1)
  have length : PolyBounded (fun p : Formula × List Nat => (encPair C Ns p).length)
      (fun p => p.1.length + 1) := by
    simpa only [encUnary_apply,List.length_replicate] using count.polyBounded_length
  exact (length.mul length).mono (fun p => by
    simpa only [boundedWords,Cslib.BitString.length_enumList,pow_two,Function.comp_apply] using boundedWords_count p.1 p.2)

private theorem value_bits_poly : ComputableInPolyTime
    (fun p : (List Nat × List Bool) × Nat => value p.1.1 p.1.2 p.2) (encPair (encPair Ns W) N) B := by
  let A := encPair Ns W
  let ctx := fst A N
  let bits := bitsToList.comp ctx.snd'
  exact value_poly.comp ((ctx.fst'.prod bits).prod (snd A N))

theorem admissible_poly : ComputableInPolyTime (fun p : Formula × BoundaryJob => admissible p.1 p.2)
    (encPair C J) Ws := by
  let A := encPair C J
  let args := (fst C J).prod (snd C J).fst'
  let ctx := fst (encPair A W) N
  let named := ctx.fst'.snd'.fst'.prod ctx.snd'
  let readValue (p : (Formula × BoundaryJob) × List Bool) (v : Nat) := value p.1.2.1 p.2 v
  have evalValue : ComputableInPolyTime (fun p => readValue p.1 p.2) (encPair (encPair A W) N) B :=
    value_bits_poly.comp (named.prod (snd (encPair A W) N))
  have eval : ComputableInPolyTime (fun p : (Formula × BoundaryJob) × List Bool =>
      p.1.2.2.1.eval (value p.1.2.1 p.2)) (encPair A W) B :=
    CNF.computableInPolyTime_eval (encV := N) (σ := readValue) (fst A W).snd'.snd'.fst' evalValue
  exact filterWithInput (test := fun (p : Formula × BoundaryJob) bits => p.2.2.1.eval (value p.2.1 bits))
    (boundedWords_poly.comp args) eval

theorem boundary_pins_poly : ComputableInPolyTime
    (fun p : List Nat × List Bool => boundaryPins p.1 p.2) (encPair Ns W) R := by
  let A := encPair Ns W
  let output := (snd A N).prod value_bits_poly
  exact mapWithInput (f := fun (p : List Nat × List Bool) v => (v,value p.1 p.2 v)) (fst Ns W) output

theorem restrictBank_storage (bank : Bank) (l : Literal Nat) :
    (BankCode (restrictBank l bank)).length ≤ (BankCode bank).length := by
  unfold restrictBank
  apply length_encList_map_le Entry Entry
  intro e _
  have sub : (filterUnit l e).Sublist e.2 := by
    unfold filterUnit
    split
    · exact List.filter_sublist
    · exact List.Sublist.refl _
  have le := length_encList_sublist (encPair S S) sub
  change (encPair Q T (e.1,filterUnit l e)).length ≤ (encPair Q T e).length
  rw [length_encPair (enc₁ := Q) (enc₂ := T) (e.1,filterUnit l e),length_encPair (enc₁ := Q) (enc₂ := T) e]
  dsimp only
  change (T (filterUnit l e)).length ≤ (T e.2).length at le
  omega

theorem acceptsPins_poly : ComputableInPolyTime
    (fun p : Bank × Clause Nat => acceptsPins p.1 p.2) (encPair BankCode R) B := by
  let input := encPair BankCode R
  have folded : ComputableInPolyTime (fun p : Bank × Clause Nat => p.2.foldr restrictBank p.1) input BankCode := by
    simp only [List.foldr_eq_foldl_reverse]
    apply foldl_of_bounded_growth (growth := 0) (listReverseWithInput (snd BankCode R))
      (fst BankCode R) (restrict_bank_poly.comp ((snd BankCode L).prod (fst BankCode L)))
    intro bank l
    simpa only [Nat.add_zero] using restrictBank_storage bank l
  exact exhaust_code_poly.comp ((map (snd Q T)).comp folded)

private theorem check_word_poly : ComputableInPolyTime
    (fun p : (List Nat × Bank) × List Bool => acceptsPins p.1.2 (boundaryPins p.1.1 p.2))
    (encPair (encPair Ns BankCode) W) B := by
  let A := encPair Ns BankCode
  let args := (fst A W).fst'.prod (snd A W)
  exact acceptsPins_poly.comp ((fst A W).snd'.prod (boundary_pins_poly.comp args))

private theorem log_body_poly : ComputableInPolyTime
    (fun p : (List Nat × Bank) × List (List Bool) =>
      p.2.any (fun bits => acceptsPins p.1.2 (boundaryPins p.1.1 bits)))
    (encPair (encPair Ns BankCode) Ws) B := by
  let A := encPair Ns BankCode
  let D := encPair A Ws
  exact anyWithInput (test := fun (p : (List Nat × Bank) × List (List Bool)) bits =>
    acceptsPins p.1.2 (boundaryPins p.1.1 bits)) (snd A Ws)
    (check_word_poly.comp ((fst D W).fst'.prod (snd D W)))

theorem inspectLog_poly : ComputableInPolyTime
    (fun p : ReadyBoundary × List Nat => inspectLog p.1 p.2) (encPair Ready Ns) O := by
  let job := fst Ready Ns
  let coreOrder := job.snd'.fst'.prod (snd Ready Ns)
  let bank := prepare_poly.comp coreOrder
  let ready := (job.fst'.prod bank).prod job.snd'.snd'
  exact (valid_poly.comp coreOrder).ite ((optionSome B).comp (log_body_poly.comp ready)) (const none)

theorem runAllowed_poly : ComputableInPolyTime runAllowed Ready O := by
  let words := (snd Ns (encPair C Ws)).snd'
  let core := (snd Ns (encPair C Ws)).fst'
  have empty : ComputableInPolyTime (fun p : ReadyBoundary => p.2.2.isEmpty) Ready B :=
    (beq words (const (encOut := Ws) [])).of_enc_eq (fun ⟨_,_,rows⟩ => by cases rows <;> rfl)
  let recovery := findSome_poly (proposed_poly.comp core) inspectLog_poly
  exact empty.ite (const (some false)) recovery

theorem runBoundary_poly : ComputableInPolyTime (fun p : Formula × BoundaryJob => runBoundary p.1 p.2)
    (encPair C J) O := by
  let selected := snd C J
  let within := unary_le' ((length_list N).comp selected.fst') (log_limit_poly.comp (fst C J))
  let input := selected.fst'.prod (selected.snd'.snd'.prod admissible_poly)
  exact (within.ite (runAllowed_poly.comp input) (const none)).of_enc_eq
    (fun _ => by simp only [runBoundary,decide_eq_true_eq,Function.comp_apply])

theorem logBoundaryProbe_poly : ComputableInPolyTime logBoundaryProbe C O :=
  runBoundary_poly.comp (id'.prod (boundarySplit_poly.comp (id'.prod mandatoryScope_poly)))

def logBoundarySolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (degreeSolve tailCap f).orElse (fun _ => logBoundaryProbe f)

theorem logBoundarySolve_exact {tailCap : Nat} {f : Formula} {b : Bool} (found : logBoundarySolve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : degreeSolve tailCap f with
  | none => exact logBoundaryProbe_exact (by simpa [logBoundarySolve,old] using found)
  | some v => exact degreeSolve_exact (old.trans (by simpa [logBoundarySolve,old] using found))

theorem logBoundarySolve_poly (tailCap : Nat) : ComputableInPolyTime (logBoundarySolve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (degreeSolve_poly tailCap) logBoundaryProbe_poly

theorem logBoundarySolve_preserves {tailCap : Nat} {f : Formula} {b : Bool} (old : degreeSolve tailCap f = some b) :
    logBoundarySolve tailCap f = some b := by simp [logBoundarySolve,old]

def logBoundaryDecision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (logBoundarySolve tailCap f).getD false

theorem logBoundary_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,logBoundarySolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (logBoundaryDecision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (logBoundarySolve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨logBoundaryDecision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ logBoundaryDecision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [logBoundaryDecision,(FiveBoundary.widthCheck_exact f).mpr valid,found]
      using (logBoundarySolve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [logBoundaryDecision,valid,bad]

#print axioms mandatoryScope_poly
#print axioms boundedWords_poly
#print axioms admissible_poly
#print axioms restrictBank_storage
#print axioms acceptsPins_poly
#print axioms logBoundaryProbe_poly
#print axioms logBoundarySolve_exact
#print axioms logBoundarySolve_poly
#print axioms logBoundarySolve_preserves
#print axioms logBoundary_P_eq_NP_of_total_ternary

end CanonicalResidual.SettledCutBarriers.CyclicWindow
