import ResidualCommonPivot
import ResidualBinaryBatchNative
import ResidualBinarySaturationNative

/-! Native complexity of discovery, conditioning, decision and exact summary. -/
namespace CanonicalResidual.CommonPivot

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encBatch := BatchBinary.encBatch
private abbrev encAt := encPair encBatch encNat

private theorem label_poly :
    ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => p.2.1 == p.1.1)
      (encPair (encPair encNat encRow) encLit) encBool :=
  beq (snd _ encLit).fst' (fst (encPair encNat encRow) encLit).fst'

private theorem touches_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => touches p.1 p.2)
      (encPair encNat encRow) encBool :=
  anyWithInput (snd encNat encRow) label_poly

private theorem common_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => common p.1 p.2)
      (encPair encCNF encNat) encBool := by
  let input := encPair encCNF encNat
  exact allWithInput (fst encCNF encNat) (touches_poly.comp
    ((fst input encRow).snd'.prod (snd input encRow)))

theorem find_poly : ComputableInPolyTime find encCNF (encOption encLit) := by
  have read : ComputableInPolyTime (fun f : CNF Nat => f.getD 0 []) encCNF encRow := by
    change ComputableInPolyTime _ (encList encRow) encRow
    simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const 0) ([] : Clause Nat))
  exact findWithInput read (common_poly.comp ((fst encCNF encLit).prod (snd encCNF encLit).fst'))

private theorem erase_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => erase p.1 p.2)
      (encPair encNat encRow) encRow := by
  exact filterWithInput (snd encNat encRow) (bool_not.comp label_poly)

private theorem hasSign_poly (b : Bool) :
    ComputableInPolyTime (fun p : Nat × Clause Nat => hasSign p.1 b p.2)
      (encPair encNat encRow) encBool := by
  let input := encPair encNat encRow
  have sign : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => p.2.2 == b)
      (encPair input encLit) encBool := beq (snd input encLit).snd' (const b)
  exact anyWithInput (snd encNat encRow) (bool_and' label_poly sign)

theorem branch_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => branch p.1 p.2 b)
      (encPair encCNF encNat) encCNF := by
  let input := encPair encCNF encNat
  have fields : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => (p.1.2,p.2))
      (encPair input encRow) (encPair encNat encRow) := (fst input encRow).snd'.prod (snd input encRow)
  have kept : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.filter (fun r => !hasSign p.2 b r))
      input (encList encRow) := filterWithInput (fst encCNF encNat) (bool_not.comp ((hasSign_poly b).comp fields))
  have eraseRow : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => erase p.1.2 p.2)
      (encPair input encRow) encRow := erase_poly.comp fields
  have tail := mapWithInput (f := fun p r => erase p.2 r) kept eraseRow
  have lit : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.2,b)) input encLit :=
    (snd encCNF encNat).prod (const b)
  change ComputableInPolyTime _ input (encList encRow)
  exact cons' (cons' lit (const [])) tail

private theorem pending_poly :
    ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => (p.1.2,p.2)) encAt (encPair encCNF encNat) :=
  (fst encBatch encNat).snd'.prod (snd encBatch encNat)

private theorem phaseAt_poly (b : Bool) :
    ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => branch p.1.2 p.2 b)
      encAt encCNF := by
  have h := (branch_poly b).comp pending_poly
  exact h.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 800000 in
private theorem solvePhase_poly (b : Bool) :
    ComputableInPolyTime (fun p : BatchBinary.Batch × Nat =>
      TwoSAT.solve (p.1.1 ++ branch p.1.2 p.2 b)) encAt encBool := by
  have base : ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => p.1.1) encAt encCNF :=
    (fst encBatch encNat).fst'
  have conditioned := phaseAt_poly b
  unfold encCNF at base conditioned
  have query : ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => p.1.1 ++ branch p.1.2 p.2 b)
      encAt encCNF := by
    change ComputableInPolyTime _ encAt (encList encRow)
    exact listAppend' base conditioned
  exact TwoSAT.computableInPolyTime_solve.comp query

theorem solveAt_poly :
    ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => solveAt p.1 p.2) encAt encBool :=
  bool_or.comp ((solvePhase_poly false).prod (solvePhase_poly true))

set_option maxHeartbeats 800000 in
theorem collectAt_poly :
    ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => BatchBinary.collect p.1 (pool p.1.2 p.2))
      encAt (encOption encCNF) := by
  have branches : ComputableInPolyTime (fun p : BatchBinary.Batch × Nat => pool p.1.2 p.2)
      encAt BatchBinary.encPool := by
    change ComputableInPolyTime _ encAt (encList encCNF)
    exact cons' (phaseAt_poly false) (cons' (phaseAt_poly true) (const []))
  exact BatchBinary.collect_poly.comp ((fst encBatch encNat).prod branches)

def tryPivot (q : BatchBinary.Batch) : Option Bool :=
  if BatchBinary.shape q then (find q.2).map (fun l => solveAt q l.1) else none

private theorem shape_poly : ComputableInPolyTime BatchBinary.shape encBatch encBool := by
  unfold BatchBinary.shape
  fun_prop

private theorem search_poly : ComputableInPolyTime (fun q : BatchBinary.Batch => find q.2)
    encBatch (encOption encLit) := by
  have h := find_poly.comp (snd encCNF encCNF)
  exact h.of_enc_eq (fun _ => rfl)

private def onFound (q : BatchBinary.Batch) : Option Bool :=
  if (find q.2).isSome then some (solveAt q ((find q.2).getD (0,false)).1) else none

private theorem onFound_poly : ComputableInPolyTime onFound encBatch (encOption encBool) := by
  have picked : ComputableInPolyTime (fun q : BatchBinary.Batch => (find q.2).getD (0,false))
      encBatch encLit := optionGetDWithInput search_poly (const (0,false))
  have view := (id' (encIn := encBatch)).prod picked.fst'
  have solve := solveAt_poly.comp view
  have encoded := (optionSome encBool).comp solve
  have result := (optionIsSome search_poly).ite encoded (const none)
  exact result.of_enc_eq (fun _ => rfl)

theorem tryPivot_poly : ComputableInPolyTime tryPivot encBatch (encOption encBool) := by
  have machine := shape_poly.ite onFound_poly (const none)
  apply machine.of_enc_eq
  intro q
  cases shape : BatchBinary.shape q <;> cases found : find q.2 <;>
    simp [tryPivot,onFound,shape,found]

theorem tryPivot_sound {q : BatchBinary.Batch} {b : Bool} (h : tryPivot q = some b) :
    BatchBinary.shape q = true ∧ (b = true ↔ (q.1 ++ q.2 : CNF Nat).Satisfiable) := by
  cases shaped : BatchBinary.shape q
  · simp [tryPivot,shaped] at h
  · refine ⟨rfl,?_⟩
    have valid := (BatchBinary.shape_iff q).mp shaped
    cases got : find q.2 with
    | none => simp [tryPivot,shaped,got] at h
    | some l =>
      have value : solveAt q l.1 = b := by simpa [tryPivot,shaped,got] using h
      rw [← value]
      exact solveAt_correct valid.1 (find_sound got) (fun r hr => (valid.2 r hr).le)

def tryCommon (f : CNF Nat) : Option Bool := tryPivot (LocalBinary.start f)

theorem tryCommon_poly : ComputableInPolyTime tryCommon encCNF (encOption encBool) :=
  tryPivot_poly.comp LocalBinary.start_poly

theorem tryCommon_sound {f : CNF Nat} {b : Bool} (h : tryCommon f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have spec := tryPivot_sound h
  have pass := ((BatchBinary.shape_iff _).mp spec.1).2
  have width : ∀ r ∈ f, r.length ≤ 3 := by
    intro r hr
    by_cases small : r.length ≤ 2
    · omega
    · exact (pass r (List.mem_filter.mpr ⟨hr,by simp [LocalBinary.isBinary,small]⟩)).le
  rw [spec.2]
  refine (exists_congr (fun a => ?_)).trans (and_iff_right width).symm
  exact Bool.eq_iff_iff.mp (LocalBinary.start_eval f a)

def decideWithPivot (k cap : Nat) (f : CNF Nat) : Bool :=
  match tryCommon f with
  | some b => b
  | none => BinaryPairScan.decideWithPairs k cap f

theorem decideWithPivot_correct (k cap : Nat) (f : CNF Nat) :
    decideWithPivot k cap f = true ↔ f ∈ ThreeSAT := by
  cases h : tryCommon f with
  | none => simpa [decideWithPivot,h] using BinaryPairScan.decideWithPairs_correct k cap f
  | some b => simpa [decideWithPivot,h] using tryCommon_sound h

end CanonicalResidual.CommonPivot

#print axioms CanonicalResidual.CommonPivot.collectAt_poly
#print axioms CanonicalResidual.CommonPivot.tryCommon_poly
#print axioms CanonicalResidual.CommonPivot.decideWithPivot_correct
