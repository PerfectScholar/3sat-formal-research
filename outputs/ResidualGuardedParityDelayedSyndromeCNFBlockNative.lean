import ResidualGuardedParityDelayedSyndromeCNFBlock
import ResidualGuardedParityDelayedSyndromeImageNative
import ResidualGuardedParityDelayedSyndromeLearningNative
import ResidualGuardedParityDelayedSyndromeConditionalNative
import ResidualGuardedParityDelayedSyndromePairedNative
import ResidualGuardedParityStreamsNativeBarrier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! Polynomial-time input bridge from arbitrary binary 3-SAT directly to the block checker. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames)
open SignatureImage (encBlock)

private abbrev factorEncoding := SignatureImage.encFactor

private abbrev encClause := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encIndexed := encPair encClause encUnary
private abbrev encEntry := encPair encIndexed encLit

set_option maxHeartbeats 900000

private theorem master_poly : ComputableInPolyTime master encNat encNat := binary_mul' (const 2) id'

private theorem copy_poly : ComputableInPolyTime (fun p : Nat × Nat => copy p.1 p.2)
    (encPair encUnary encNat) encNat :=
  binary_add' (binary_mul' (const 2)
    (binary_pair' (unary_to_binary.comp (fst encUnary encNat)) (snd encUnary encNat))) (const 1)

private theorem symbols_poly : ComputableInPolyTime symbols encCNF encNames := by
  unfold symbols
  exact flatMapWithInput (f := fun (_ : CNF Nat) c => c.map Prod.fst) (id' (encIn := encCNF))
    ((map (fst encNat encBool)).comp (snd encCNF encClause))

private theorem base_poly : ComputableInPolyTime baseFactor encCNF factorEncoding :=
  ((map master_poly).comp symbols_poly).prod (const (encOut := encList encSystem) ([[]] : List Equations))

private theorem copiedName_poly : ComputableInPolyTime
    (fun p : (Clause Nat × Nat) × Literal Nat => copy p.1.2 p.2.1) encEntry encNat :=
  copy_poly.comp ((fst encIndexed encLit).snd'.prod (snd encIndexed encLit).fst')

private theorem choice_poly : ComputableInPolyTime
    (fun p : (Clause Nat × Nat) × Literal Nat => [AffineClauseLearning.pin (copy p.1.2 p.2.1,p.2.2)])
    encEntry encSystem := by
  let bit := (snd encIndexed encLit).snd'
  have names := cons' copiedName_poly (const ([] : List Nat))
  exact cons' (encAffineEquation_mk_polyTime encNat names bit) (const ([] : Equations))

private theorem clauseFactor_poly : ComputableInPolyTime clauseFactor encIndexed factorEncoding := by
  let list := fst encClause encUnary
  have scope := mapWithInput (f := fun (p : Clause Nat × Nat) (l : Literal Nat) => copy p.2 l.1) list copiedName_poly
  have terms := mapWithInput (f := fun (p : Clause Nat × Nat) (l : Literal Nat) => [AffineClauseLearning.pin (copy p.2 l.1,l.2)])
    list choice_poly
  exact scope.prod terms

private theorem link_poly : ComputableInPolyTime
    (fun p : (Clause Nat × Nat) × Literal Nat => link p.1.2 p.2.1) encEntry encEqn := by
  have name := master_poly.comp (snd encIndexed encLit).fst'
  exact encAffineEquation_mk_polyTime encNat (cons' name (cons' copiedName_poly (const ([] : List Nat)))) (const false)

private theorem links_poly : ComputableInPolyTime links encIndexed encSystem := by
  unfold links
  exact mapWithInput (f := fun (p : Clause Nat × Nat) (l : Literal Nat) => link p.2 l.1) (fst encClause encUnary) link_poly

theorem encode_poly : ComputableInPolyTime encode encCNF encBlock := by
  have indexed := zipIdx encClause
  have guard := flatMapWithInput (f := fun (_ : CNF Nat) p => links p) indexed (links_poly.comp (snd encCNF encIndexed))
  have locals := (map clauseFactor_poly).comp indexed
  exact guard.prod (cons' base_poly locals)

def prepared (f : CNF Nat) : BlockPacket := encode (Barrier.prepare f)

theorem prepared_poly : ComputableInPolyTime prepared encCNF encBlock :=
  encode_poly.comp (AffinePropagationBarrier.admissible_poly.ite id' (const _))

theorem prepared_shape (f : CNF Nat) :
    Valid (prepared f).2 ∧ (∀ e ∈ (prepared f).1, e.vars.length = 2) ∧
      ∀ g ∈ (prepared f).2, g.2.length ≤ 3 ∧ ∀ F ∈ g.2, F.length ≤ 1 ∧ ∀ e ∈ F, e.vars.length = 1 :=
  ⟨encode_valid _,encode_guard_width _,encode_factor_width _ (fun c hc => (Barrier.prepare_valid f c hc).2)⟩

def unaryProbe (p : BlockPacket) : Option Bool :=
  match Learning.probe 2 p.1 p.2 with
  | some bit => some bit
  | none => Conditional.probe 2 p.1 p.2

theorem unaryProbe_exact (p : BlockPacket) {bit : Bool}
    (found : unaryProbe p = some bit) :
    bit = true ↔ ∃ a, p.1.Holds a ∧ Holds p.2 a := by
  cases first : Learning.probe 2 p.1 p.2 with
  | none =>
    simp only [unaryProbe,first] at found
    exact Conditional.probe_exact 2 p.1 p.2 found
  | some early =>
    simp only [unaryProbe,first,Option.some.injEq] at found
    subst bit
    exact Learning.probe_exact 2 p.1 p.2 first

theorem unaryProbe_poly : ComputableInPolyTime unaryProbe encBlock (encOption encBool) := by
  have compiled := optionElimWithInput (body := fun (_ : BlockPacket) bit => some bit)
    (Learning.probe_poly 2) (Conditional.probe_poly 2) ((optionSome encBool).comp (snd encBlock encBool))
  exact compiled.of_enc_eq (fun p => by
    unfold unaryProbe
    cases Learning.probe 2 p.1 p.2 <;> rfl)

def inputProbe (p : BlockPacket) : Option Bool :=
  match unaryProbe p with
  | some bit => some bit
  | none => Paired.probe 3 p.1 p.2

theorem inputProbe_exact (p : BlockPacket) {bit : Bool}
    (found : inputProbe p = some bit) :
    bit = true ↔ ∃ a, p.1.Holds a ∧ Holds p.2 a := by
  cases first : unaryProbe p with
  | none =>
    simp only [inputProbe,first] at found
    exact Paired.probe_exact 3 p.1 p.2 found
  | some early =>
    simp only [inputProbe,first,Option.some.injEq] at found
    subst bit
    exact unaryProbe_exact p first

theorem inputProbe_poly : ComputableInPolyTime inputProbe encBlock (encOption encBool) := by
  have compiled := optionElimWithInput (body := fun (_ : BlockPacket) bit => some bit)
    unaryProbe_poly (Paired.probe_poly 3) ((optionSome encBool).comp (snd encBlock encBool))
  exact compiled.of_enc_eq (fun p => by
    unfold inputProbe
    cases unaryProbe p <;> rfl)

def decideThree (f : CNF Nat) : Bool :=
  let p := prepared f
  match inputProbe p with
  | some bit => bit
  | none => acceptsComponentRows p.1 p.2

theorem decideThree_of_inputProbe (f : CNF Nat) {bit : Bool}
    (found : inputProbe (prepared f) = some bit) : decideThree f = bit := by
  simp only [decideThree,found]

theorem decideThree_of_probe (f : CNF Nat) {bit : Bool}
    (found : Learning.probe 2 (prepared f).1 (prepared f).2 = some bit) : decideThree f = bit := by
  apply decideThree_of_inputProbe
  simp only [inputProbe,unaryProbe,found]

theorem decideThree_exact (f : CNF Nat) : decideThree f = true ↔ f ∈ ThreeSAT := by
  cases found : inputProbe (prepared f) with
  | none =>
    simp only [decideThree,found]
    exact (encoded_checker_exact _).trans (Barrier.prepare_exact f)
  | some bit =>
    rw [decideThree_of_inputProbe f found]
    exact (inputProbe_exact (prepared f) found).trans ((exists_congr (fun _ => and_comm)).trans
      ((encode_exact _).trans (Barrier.prepare_exact f)))

theorem decideThree_poly_of_checker
    (native : ComputableInPolyTime (fun p : BlockPacket => acceptsComponentRows p.1 p.2) encBlock encBool) :
    ComputableInPolyTime decideThree encCNF encBool := by
  have compiled := optionElimWithInput (body := fun (_ : CNF Nat) bit => bit)
    (inputProbe_poly.comp prepared_poly) (native.comp prepared_poly) (snd encCNF encBool)
  exact compiled.of_enc_eq (fun f => by
    simp only [decideThree,Function.comp_apply]
    cases inputProbe (prepared f) <;> rfl)

def BlockSAT : Set BlockPacket := {p | ∃ a, Holds p.2 a ∧ p.1.Holds a}

theorem block_sat_hard : NPHard encBlock BlockSAT :=
  ThreeSAT_npHard.trans ⟨prepared,prepared_poly,fun f => ((encode_exact _).trans (Barrier.prepare_exact f)).symm⟩

theorem P_eq_NP_of_native_block_checker
    (native : ComputableInPolyTime (fun p : BlockPacket => acceptsComponentRows p.1 p.2) encBlock encBool)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideThree (decideThree_poly_of_checker native) decideThree_exact enc

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.prepared_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.block_sat_hard
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.decideThree_exact
