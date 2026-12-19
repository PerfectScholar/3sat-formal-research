import ResidualChoiceAffinePairSaturation

namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair encBool C

theorem fresh_poly : ComputableInPolyTime fresh C C := by
  have dedup := AutarkyProfile.uniqueRows_poly.comp AffinePairClosure.learned_poly
  have unseen := bool_not.comp (contains (fst C R) (snd C R))
  exact filterWithInput dedup unseen

theorem appendFresh_poly : ComputableInPolyTime appendFresh C C :=
  listAppend' id' fresh_poly

private theorem contractIfSmaller_poly :
    ComputableInPolyTime (fun f : CNF Nat =>
        if (BinaryQuotient.prepare f).numVars < f.numVars then BinaryQuotient.prepare f else f) C C := by
  let g := fst C C
  let h := snd C C
  let n := SignedSaturation.count_poly
  have cond := unary_lt' (n.comp h) (n.comp g)
  exact ((cond.ite h g).comp (id'.prod BinaryQuotient.prepare_poly)).of_enc_eq
    (fun _ => by simp [decide_eq_true_eq])

theorem pairRound_poly : ComputableInPolyTime pairRound C C :=
  (AffinePairClosure.binaryReject_poly.ite id' contractIfSmaller_poly).comp appendFresh_poly

theorem halted_poly : ComputableInPolyTime halted C encBool := by
  apply (AffinePhaseClosure.refutes_poly.ite (const true) AffinePairClosure.binaryReject_poly).of_enc_eq
  intro f
  cases hit : AffinePhaseClosure.refutes f <;> simp [halted,hit]

private theorem fixLiteral_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => fixLiteral p.1 p.2) (encPair C L) C := by
  have flip : ComputableInPolyTime Unate.flip L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  have input := (fst C L).prod (flip.comp (snd C L))
  exact AutarkyProfile.uniqueRows_poly.comp (TwoTerminal.restrict_poly.comp input)

theorem advance_poly : ComputableInPolyTime advance C C := by
  have more := optionElimWithInput (body := fun f l => fixLiteral f l)
    AffinePhaseClosure.findFailed_poly pairRound_poly fixLiteral_poly
  apply (halted_poly.ite id' more).of_enc_eq
  intro f
  cases h : halted f <;> cases found : AffinePhaseClosure.findFailed f <;> simp [advance,h,found]

private theorem drive_poly : ComputableInPolyTime drive S S := by
  let old := fst C C
  let new := snd C C
  have changes := (beq new old).prod new
  have active := changes.comp (id'.prod advance_poly)
  exact ((fst encBool C).ite id' (active.comp (snd encBool C))).of_enc_eq (fun _ => rfl)

private theorem iteration_storage (f : CNF Nat) (n : Nat) :
    (S (drive^[n] (false,f.dedup))).length ≤ SignedSaturation.bitBudget f + 3 := by
  have size : (C (drive^[n] (false,f.dedup)).2).length ≤ SignedSaturation.bitBudget f := by
    rw [(drive_iteration f.dedup n).1]
    exact SignedSaturation.state_bits (iterate_bound f n).1
  rw [length_encPair]
  cases h : (drive^[n] (false,f.dedup)).1 <;>
    change 3 + (C (drive^[n] (false,f.dedup)).2).length ≤ _ <;> omega

theorem close_poly : ComputableInPolyTime close C C := by
  have start : ComputableInPolyTime (fun f : CNF Nat => (false,f.dedup)) C S :=
    (const false).prod AutarkyProfile.uniqueRows_poly
  have limit : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => SignedSaturation.bitBudget f + 3) :=
    SignedSaturation.bitBudget_poly.add (PolyBounded.const 3)
  have run := ComputableInPolyTime.iterate SignedLearning.fuel_poly start drive_poly limit
    (fun f n _ => iteration_storage f n)
  exact (snd encBool C).comp run

theorem reject_poly : ComputableInPolyTime reject C encBool :=
  halted_poly.comp close_poly

def rejectBeforeCover (f : CNF Nat) : Bool :=
  if reject f then true else AffinePairClosure.rejectBeforeCover f

theorem rejectBeforeCover_retains {f : CNF Nat} (old : AffinePairClosure.rejectBeforeCover f = true) :
    rejectBeforeCover f = true := by
  unfold rejectBeforeCover
  split
  · rfl
  · exact old

theorem rejectBeforeCover_sound {f : CNF Nat} (no : rejectBeforeCover f = true) :
    f ∉ ThreeSAT := by
  unfold rejectBeforeCover at no
  split at no
  · exact fun yes => reject_sound (by assumption) yes.2
  · exact AffinePairClosure.rejectBeforeCover_sound no

theorem rejectBeforeCover_poly : ComputableInPolyTime rejectBeforeCover C encBool :=
  reject_poly.ite (const true) AffinePairClosure.rejectBeforeCover_poly

private def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

private theorem widthCheck_iff (f : CNF Nat) :
    widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def prepareThree (f : CNF Nat) : CNF Nat := if widthCheck f then close f else [[]]

theorem prepareThree_poly : ComputableInPolyTime prepareThree C C := by
  have check : ComputableInPolyTime widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact check.ite close_poly (const ([[]] : CNF Nat))

def Fixed (f : CNF Nat) : Prop := (∀ r ∈ f, r.length ≤ 3) ∧ f.Nodup ∧ advance f = f

theorem prepareThree_fixed (f : CNF Nat) : Fixed (prepareThree f) := by
  unfold prepareThree
  split
  · rename_i yes
    refine ⟨close_width (by decide : 2 ≤ 3) ((widthCheck_iff f).mp yes),?_,close_fixed f⟩
    rw [close_iterate]
    exact (iterate_bound f (SignedLearning.fuel f)).2
  · have stop : halted ([[]] : CNF Nat) = true := by decide +kernel
    simp [Fixed,advance,stop]

theorem prepareThree_exact (f : CNF Nat) : (prepareThree f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (prepareThree f).Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases yes : widthCheck f = true
  · simpa [prepareThree,yes] using close_sat f
  · simp [prepareThree,yes,CNF.Satisfiable,CNF.eval_cons]

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ f, Fixed f → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ prepareThree)
    (native.comp prepareThree_poly)
    (fun f => (correct _ (prepareThree_fixed f)).trans (prepareThree_exact f)) enc


theorem P_eq_NP_of_live_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ f, Fixed f → halted f = false → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let decideLive (f : CNF Nat) := if halted f then false else ask f
  have poly : ComputableInPolyTime decideLive C encBool := halted_poly.ite (const false) native
  refine P_eq_NP_of_fixed_solver decideLive poly ?_ enc
  intro f fixed
  by_cases stop : halted f = true
  · simp [decideLive,stop,halted_sound stop]
  · simpa [decideLive,stop] using correct f fixed (Bool.eq_false_iff.mpr stop)

end CanonicalResidual.ProjectionWidth.AffinePairSaturation
