import ResidualLiteralSelectorRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.LiteralSelector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := encPair encCNF encNat
private abbrev encCheck := encPair encInput encLit

private theorem withFrame_poly (b : Bool) :
    ComputableInPolyTime (fun p : Input => ContextualBinaryPivot.withFrame p b) encInput encCNF := by
  let head := headD (encA := encCNF) (encL := encList encCNF) ([] : CNF Nat)
  let read := ContextualBinaryPivot.phases_poly
  cases b
  · exact head.comp read
  · exact head.comp ((tail (encA := encCNF)).comp read)

theorem test_poly (b : Bool) : ComputableInPolyTime (fun p : Input × Literal Nat => test p.1 p.2 b)
    encCheck encBool := by
  let p := fst encInput encLit
  let s := snd encInput encLit
  have g : ComputableInPolyTime (fun p : Input × Literal Nat => guard p.2 b) encCheck encLit :=
    s.fst'.prod (beq (const b) s.snd')
  have source := cons' (cons' g (const [])) ((withFrame_poly (!b)).comp p)
  exact JointPivot.implies_poly.comp (source.prod ((BoundedPivot.phase_poly b).comp p))

theorem accepts_poly : ComputableInPolyTime (fun p : Input × Literal Nat => accepts p.1 p.2) encCheck encBool :=
  bool_and' (bool_not.comp (beq (snd encInput encLit).fst' (fst encInput encLit).snd'))
    (bool_and' (test_poly false) (test_poly true))

theorem alternatives_poly : ComputableInPolyTime alternatives encCNF (encList encLit) := by
  let n := snd encCNF encNat
  exact flatMapWithInput (f := fun (_ : CNF Nat) v => [(v,false),(v,true)])
    (CNF.computableInPolyTime_distinctVars encNat)
    (cons' (n.prod (const false)) (cons' (n.prod (const true)) (const [])))

theorem pickSelector_poly : ComputableInPolyTime pickSelector encInput (encOption encLit) :=
  findWithInput (test := accepts) (alternatives_poly.comp (fst encCNF encNat)) accepts_poly

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  (computableInPolyTime_all_length_le 3).ite
    (findWithInput (test := fun (f : CNF Nat) v => (pickSelector (f,v)).isSome)
      (CNF.computableInPolyTime_distinctVars encNat) (optionIsSome pickSelector_poly)) (const none)

private abbrev encRename := encPair encNat encLit

private theorem localRewrite_poly : ComputableInPolyTime
    (fun p : (Nat × Literal Nat) × Literal Nat => localRewrite p.1.1 p.1.2 p.2)
    (encPair encRename encLit) encLit := by
  let ctx := fst encRename encLit
  let l := snd encRename encLit
  let s := ctx.snd'
  exact (beq l.fst' ctx.fst').ite (s.fst'.prod (beq l.snd' s.snd')) l

set_option maxHeartbeats 850000 in
theorem output_poly : ComputableInPolyTime (fun p : Input × Literal Nat => output p.1 p.2) encCheck encCNF := by
  let rows := encList encRow
  have mapRow := mapWith (encIn := encPair encRename encRow) (encP := encRename) (encA := encLit) (encB := encLit)
    localRewrite_poly (fst encRename encRow) (snd encRename encRow)
  have mapRows := mapWith (encIn := encPair encRename rows) (encP := encRename) (encA := encRow) (encB := encRow)
    mapRow (fst encRename rows) (snd encRename rows)
  let input := fst encInput encLit
  have prepared := (input.snd'.prod (snd encInput encLit)).prod input.fst'
  have assembled : ComputableInPolyTime (fun p : Input × Literal Nat => substituted p.1 p.2) encCheck encCNF :=
    (mapRows.comp prepared).of_enc_eq (fun _ => rfl)
  exact ((AutarkyProfile.dedup_poly encRow).comp GuardSupport.SourceProjection.tidy_poly).comp assembled

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have atPivot : ComputableInPolyTime rewriteAt encInput encCNF :=
    optionElimWithInput (body := output) pickSelector_poly (fst encCNF encNat) output_poly
  exact optionElimWithInput (body := fun f v => rewriteAt (f,v)) pick_poly id' atPivot

private def storageLimit (n : Nat) : Nat := n*(4*n+2)+n

private theorem storageLimit_poly : PolyBounded (fun f : CNF Nat => (encCNF f).length)
    (fun f => storageLimit (encCNF f).length) := by
  let n : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := .self
  exact (n.mul (((PolyBounded.const 4).mul n).add (.const 2))).add n

theorem rounds_storage (f : CNF Nat) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ storageLimit (encCNF f).length := by
  let n := (encCNF f).length
  obtain ⟨rows,slots,names⟩ := rounds_shape f k
  have sizes (l : Literal Nat) (hl : l ∈ (step^[k] f).flatten) : (encLit l).length ≤ n := by
    obtain ⟨r,hr,inside⟩ := List.mem_flatten.mp hl
    have used : l.1 ∈ (step^[k] f).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using inside⟩
    obtain ⟨q,hq,sign,seen⟩ := CNF.mem_vars.mp (names used)
    have old : (encLit (l.1,sign)).length ≤ n :=
      (length_le_encList_of_mem encLit seen).trans (length_le_encList_of_mem encRow hq)
    have same : (encLit l).length = (encLit (l.1,sign)).length := by
      rcases l with ⟨v,b⟩
      simp [encLit,encBool_apply]
    exact same.trans_le old
  exact (GuardSupport.Folding.cnf_bytes _ n sizes).trans (Nat.add_le_add
    (Nat.mul_le_mul_right (4*n+2) (slots.trans (GuardSupport.Folding.slots_le_bytes f)))
    (rows.trans (length_le_length_encList encRow f)))

theorem close_poly : ComputableInPolyTime close encCNF encCNF :=
  iterate ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat))
    id' step_poly storageLimit_poly (fun f k _ => rounds_storage f k)

def after (p : CNF Nat × CNF Nat) : Option Bool :=
  if p.2 = p.1 then PhaseSubclause.probeThree p.1
  else (PhaseSubclause.probeThree p.2).elim (PhaseSubclause.probeThree p.1) some

def probeThree (f : CNF Nat) : Option Bool := after (f,close f)

theorem probeThree_exact {f : CNF Nat} {b : Bool} (found : probeThree f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold probeThree after at found
  split at found
  · exact PhaseSubclause.probeThree_exact found
  · cases reduced : PhaseSubclause.probeThree (close f) with
    | none => exact PhaseSubclause.probeThree_exact (by simpa [reduced] using found)
    | some c =>
      have h : c = b := by simpa [reduced] using found
      subst c
      exact (PhaseSubclause.probeThree_exact reduced).trans (close_memThreeSAT f)

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) := by
  let both := encPair encCNF encCNF
  let original := PhaseSubclause.probeThree_poly.comp (fst encCNF encCNF)
  let reduced := PhaseSubclause.probeThree_poly.comp (snd encCNF encCNF)
  have fall := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b) reduced original
    ((optionSome encBool).comp (snd both encBool))
  have run : ComputableInPolyTime after both (encOption encBool) := by
    apply ((decide_eq' (snd encCNF encCNF) (fst encCNF encCNF)).ite original fall).of_enc_eq
    intro p
    simp [after,Function.comp_apply,decide_eq_true_eq]
  exact run.comp (id'.prod close_poly)

end CanonicalResidual.LiteralSelector

#print axioms CanonicalResidual.LiteralSelector.test_poly
#print axioms CanonicalResidual.LiteralSelector.probeThree_exact
#print axioms CanonicalResidual.LiteralSelector.probeThree_poly
