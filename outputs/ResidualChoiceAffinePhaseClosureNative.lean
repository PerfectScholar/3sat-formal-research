import ResidualChoiceAffinePhaseClosure
import ResidualPhaseBinaryAffineNative
import ResidualTwoTerminalNative
import ResidualChoiceBundleAnchorCapacityNative

namespace CanonicalResidual.ProjectionWidth.AffinePhaseClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev A := encPair C L
private abbrev S := encPair encBool C

theorem refutes_poly : ComputableInPolyTime refutes C encBool := by
  have machine := (Probe.emptyRow_poly.ite (const true) NarrowAffine.reject_poly).comp Probe.unit_poly
  refine machine.of_enc_eq (fun f => congrArg encBool ?_)
  simp only [refutes,Function.comp_apply]
  cases Probe.emptyRow f.unitPropagate <;> rfl

theorem failed_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => failed p.1 p.2) A encBool :=
  refutes_poly.comp TwoTerminal.restrict_poly

theorem findFailed_poly : ComputableInPolyTime findFailed C (encOption L) :=
  findWithInput BinaryAffine.boundary_poly failed_poly

private theorem advance_poly : ComputableInPolyTime advance S S := by
  let base := snd encBool C
  let p := fst C L
  let l := snd C L
  have flip : ComputableInPolyTime Unate.flip L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  have keep : ComputableInPolyTime (fun f : CNF Nat => (true,f)) C S := (const true).prod id'
  have next := (const (encOut := encBool) false).prod
    (TwoTerminal.restrict_poly.comp (p.prod (flip.comp l)))
  have run := optionElimWithInput
    (body := fun (f : CNF Nat) (l : Lit) => (false,cofactor f (Unate.flip l)))
    findFailed_poly keep next
  have runExact : ComputableInPolyTime
      (fun f : CNF Nat => (findFailed f).elim (true,f) (fun l => (false,cofactor f (Unate.flip l)))) C S :=
    run
  have scan := refutes_poly.ite keep runExact
  apply ((fst encBool C).ite id' (scan.comp base)).of_enc_eq
  intro s
  cases done : s.1 <;> cases root : refutes s.2 <;> cases found : findFailed s.2 <;>
    simp [advance,done,root,found]

private theorem cofactor_size (f : CNF Nat) (l : Lit) :
    (C (cofactor f l)).length ≤ (C f).length := by
  unfold cofactor CNF.restrict
  exact (length_encList_map_le _ _ fun _ _ =>
    length_encList_sublist _ List.filter_sublist).trans
    (length_encList_sublist _ List.filter_sublist)

theorem advance_size (s : State) : (C (advance s).2).length ≤ (C s.2).length := by
  cases h : s.1
  · cases root : refutes s.2 with
    | true => simp [advance,h,root]
    | false =>
      cases pick : findFailed s.2 with
      | none => simp [advance,h,root,pick]
      | some l => simpa only [advance,h,root,Bool.false_eq_true,ite_false,pick] using
          cofactor_size s.2 (Unate.flip l)
  · simp [advance,h]

private theorem state_storage (f : CNF Nat) (n : Nat) :
    (S (advance^[n] (false,f))).length ≤ (C f).length + 3 := by
  have size : (C (advance^[n] (false,f)).2).length ≤ (C f).length := by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_size _).trans ih
  rw [length_encPair]
  cases flag : (advance^[n] (false,f)).1 <;> change 3 + (C (advance^[n] (false,f)).2).length ≤ _ <;> omega

set_option maxHeartbeats 1000000 in
theorem close_poly : ComputableInPolyTime close C C := by
  have fuel : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.length) C encUnary :=
    (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have start : ComputableInPolyTime (fun f : CNF Nat => (false,f)) C S :=
    (const false).prod id'
  have limit : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length + 3) :=
    PolyBounded.self.add (PolyBounded.const 3)
  have run := ComputableInPolyTime.iterate fuel start advance_poly limit (fun f n _ => state_storage f n)
  exact (snd encBool C).comp run

theorem reject_poly : ComputableInPolyTime reject C encBool :=
  refutes_poly.comp close_poly


open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Anchor
  (rejectThreeSAT rejectThreeSAT_sound rejectThreeSAT_poly)

def rejectBeforeCover (f : CNF Nat) : Bool :=
  if reject f then true else rejectThreeSAT f

theorem rejectBeforeCover_sound {f : CNF Nat} (hit : rejectBeforeCover f = true) :
    f ∉ ThreeSAT := by
  unfold rejectBeforeCover at hit
  split at hit
  · exact fun yes => reject_sound (by assumption) yes.2
  · exact rejectThreeSAT_sound hit

theorem rejectBeforeCover_retains {f : CNF Nat} (prior : rejectThreeSAT f = true) :
    rejectBeforeCover f = true := by
  unfold rejectBeforeCover
  split
  · rfl
  · exact prior

theorem rejectBeforeCover_poly : ComputableInPolyTime rejectBeforeCover C encBool :=
  reject_poly.ite (const true) rejectThreeSAT_poly

end CanonicalResidual.ProjectionWidth.AffinePhaseClosure
