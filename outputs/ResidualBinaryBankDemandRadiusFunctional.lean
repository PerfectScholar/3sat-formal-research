import ResidualBinaryBankDemandRadiusNative
import ResidualPhaseChoiceFunctionalContractNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.Functional

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

abbrev ResidualSolver := CNF Nat → CNF Nat → Option Bool

def Correct (solve : ResidualSolver) : Prop :=
  ∀ {base : CNF Nat}, (∀ r ∈ base,r.length ≤ 2) →
    ∀ {ns : Clause Nat} {wide : CNF Nat}, ChoiceLeaf.Scoped ns wide →
    ∀ {b : Bool}, solve (BinaryAffine.summary base ns) wide = some b →
      (b = true ↔ ¬ ChoiceLeaf.Models base wide)

def applyResidual (solve : ResidualSolver) (job : Job) (table : CNF Nat) : Option Bool :=
  let compiled := rows job table
  let base := job.2 ++ BinaryAffine.binaryCore compiled
  solve (BinaryAffine.summary base (names job)) (ChoicePath.remaining compiled)

def answer (p : Job × CNF Nat) (refuted : Bool) : Option Bool :=
  if refuted then some false else if p.1.1.all (ready p.2) then some true else none

def replyUsing (solve : ResidualSolver) (p : Job × CNF Nat) : Option Bool :=
  (applyResidual solve p.1 p.2).elim none (answer p)

def probeUsing (solve : ResidualSolver) (job : Job) : Option Bool :=
  (DemandRadius.probe job).orElse fun _ =>
    if job.2.all (fun r => decide (r.length ≤ 2)) then
      replyUsing solve (job,BinaryAffine.summary job.2 (names job))
    else none

def contractReply := applyResidual ChoicePair.FunctionalContract.run
def reply := replyUsing ChoicePair.FunctionalContract.run
def probe := probeUsing ChoicePair.FunctionalContract.run

theorem apply_residual_exact {solve : ResidualSolver} (correct : Correct solve)
    {job : Job} {table : CNF Nat} (thin : ∀ r ∈ job.2,r.length ≤ 2)
    {b : Bool} (done : applyResidual solve job table = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models job.2 (rows job table) := by
  let c := rows job table
  have small : ∀ r ∈ job.2 ++ BinaryAffine.binaryCore c, r.length ≤ 2 := fun r used =>
    (List.mem_append.mp used).elim (thin r) (BinaryAffine.binaryCore_width c r)
  have scope : ChoiceLeaf.Scoped (names job) (ChoicePath.remaining c) :=
    fun r hr l hl => rows_scoped job table r (List.mem_filter.mp hr).1 l hl
  exact (correct small scope done).trans (not_congr (residual_models job table))

theorem probe_using_exact {solve : ResidualSolver} (correct : Correct solve)
    {job : Job} {b : Bool} (done : probeUsing solve job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true := by
  unfold probeUsing at done
  cases prior : DemandRadius.probe job with
  | some bit => exact DemandRadius.probe_exact (by simpa [prior] using done)
  | none =>
    simp only [prior,Option.orElse_none] at done
    split at done
    · next checked =>
      have thin : ∀ r ∈ job.2,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)
      let table := BinaryAffine.summary job.2 (names job)
      cases hit : applyResidual solve job table with
      | none => simp [replyUsing,table,hit] at done
      | some d =>
        apply classified_exact thin (apply_residual_exact correct thin hit)
        simpa [replyUsing,table,hit,answer] using done
    · contradiction

theorem contract_reply_exact {job : Job} {table : CNF Nat} (thin : ∀ r ∈ job.2,r.length ≤ 2)
    {b : Bool} (done : contractReply job table = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models job.2 (rows job table) :=
  apply_residual_exact (solve := ChoicePair.FunctionalContract.run) ChoicePair.FunctionalContract.run_exact thin done

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  probe_using_exact (solve := ChoicePair.FunctionalContract.run) ChoicePair.FunctionalContract.run_exact done

private abbrev C := encCNF
private abbrev B := encBool
private abbrev F := XORSAT.encoding
private abbrev J := encPair F C
private abbrev K := encPair J C
private abbrev A := encAffineEquation encNat
private abbrev O := encOption B

theorem applyResidual_poly {solve : ResidualSolver}
    (machine : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => solve p.1 p.2) (encPair C C) O) :
    ComputableInPolyTime (fun p : Job × CNF Nat => applyResidual solve p.1 p.2) K O := by
  let light := fst J C
  let compiled := snd J C
  let base := listAppend' light.snd' (BinaryAffine.binaryCore_poly.comp compiled)
  let packed := (BinaryAffine.summary_poly.comp (base.prod (names_poly.comp light))).prod
    (ChoicePath.remaining_poly.comp compiled)
  exact machine.comp (packed.comp (light.prod rows_poly))

theorem contractReply_poly :
    ComputableInPolyTime (fun p : Job × CNF Nat => contractReply p.1 p.2) K O :=
  applyResidual_poly (solve := ChoicePair.FunctionalContract.run) ChoicePair.FunctionalContract.run_poly

private theorem replyUsing_poly {solve : ResidualSolver}
    (machine : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => solve p.1 p.2) (encPair C C) O) :
    ComputableInPolyTime (replyUsing solve) K O := by
  have allReady := allWithInput (test := fun (p : Job × CNF Nat) e => ready p.2 e)
    (fst J C).fst' (ready_poly.comp ((fst K A).snd'.prod (snd K A)))
  have result : ComputableInPolyTime (fun p : (Job × CNF Nat) × Bool => answer p.1 p.2) (encPair K B) O :=
    (snd K B).ite (const (some false)) ((allReady.comp (fst K B)).ite (const (some true)) (const none))
  exact optionElimWithInput (body := answer) (applyResidual_poly (solve := solve) machine) (const none) result

attribute [local irreducible] DemandRadius.probe replyUsing BinaryAffine.summary names in
theorem probeUsing_poly {solve : ResidualSolver}
    (solver : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => solve p.1 p.2) (encPair C C) O) :
    ComputableInPolyTime (probeUsing solve) J O := by
  let base := snd F C
  have thin : ComputableInPolyTime (fun job : Job => job.2.all (fun r => decide (r.length ≤ 2))) J B :=
    (computableInPolyTime_all_length_le 2).comp base
  have table := BinaryAffine.summary_poly.comp (base.prod names_poly)
  have fallback := thin.ite ((replyUsing_poly (solve := solve) solver).comp (id'.prod table)) (const none)
  have forward := (optionSome B).comp (snd J B)
  have machine := optionElimWithInput (body := fun (_ : Job) b => some b) DemandRadius.probe_poly fallback forward
  apply machine.of_enc_eq
  intro job
  cases h : DemandRadius.probe job <;> simp [probeUsing,h]

theorem probe_poly : ComputableInPolyTime probe J O :=
  probeUsing_poly (solve := ChoicePair.FunctionalContract.run) ChoicePair.FunctionalContract.run_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.Functional
