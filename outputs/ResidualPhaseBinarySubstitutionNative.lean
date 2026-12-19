import ResidualPhaseBinarySubstitution
import ResidualPhaseRelayReorderNative

namespace CanonicalResidual.ProjectionWidth.BinarySubstitution

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encPair L L
private abbrev Query := CNF Nat × Bridge
private abbrev Enc := encPair C B

set_option maxHeartbeats 1500000

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem present_poly : ComputableInPolyTime (fun p : Query => present p.1 p.2) Enc encBool := by
  let old := (snd C B).fst'
  let saved := (snd C B).snd'
  let forward := cons' old (cons' saved (const []))
  let reverse := cons' saved (cons' old (const []))
  exact bool_or' (contains (fst C B) forward) (contains (fst C B) reverse)

private theorem drops_poly : ComputableInPolyTime (fun p : Query × Clause Nat => p.2.contains p.1.2.1)
    (encPair Enc R) encBool :=
  contains (snd Enc R) (fst Enc R).snd'.fst'

private theorem stays_poly : ComputableInPolyTime (fun p : Query × Clause Nat => !p.2.contains p.1.2.1)
    (encPair Enc R) encBool :=
  bool_not.comp' drops_poly

theorem valid_poly : ComputableInPolyTime (fun p : Query => valid p.1 p.2) Enc encBool := by
  let bridge := snd C B
  let apart := bool_not.comp (beq bridge.fst'.fst' bridge.snd'.fst')
  let withClause := fst Enc R
  let includes := contains (snd Enc R) withClause.snd'.snd'
  have checks := allWithInput (test := fun (p : Query) (r : Clause Nat) => !r.contains p.2.1 || r.contains p.2.2)
    (fst C B) (bool_or' stays_poly includes)
  exact bool_and' (bool_and' apart present_poly) checks

private theorem kept_poly : ComputableInPolyTime (fun p : Query => kept p.1 p.2) Enc C :=
  filterWithInput (test := fun (p : Query) (r : Clause Nat) => !r.contains p.2.1) (fst C B) stays_poly

private theorem dropped_poly : ComputableInPolyTime (fun p : Query => dropped p.1 p.2) Enc C :=
  filterWithInput (test := fun (p : Query) (r : Clause Nat) => r.contains p.2.1) (fst C B) drops_poly

private theorem replace_poly : ComputableInPolyTime (fun p : Bridge × Lit => replace p.1 p.2)
    (encPair B L) L := by
  let bridge := fst B L
  let old := snd B L
  exact (beq old (flip_poly.comp bridge.fst')).ite bridge.snd' old

section
attribute [local irreducible] replace ComputableInPolyTime encList encPair

private theorem row_input_poly :
    ComputableInPolyTime (fun p : (Bridge × Clause Nat) × Lit => (p.1.1,p.2))
      (encPair (encPair B R) L) (encPair B L) :=
  (fst (encPair B R) L).fst'.prod (snd (encPair B R) L)

private theorem replace_row_poly :
    ComputableInPolyTime (fun p : Bridge × Clause Nat => p.2.map (replace p.1)) (encPair B R) R :=
  mapWithInput (f := fun (p : Bridge × Clause Nat) l => replace p.1 l) (snd B R)
    (replace_poly.comp row_input_poly)

end

theorem output_poly : ComputableInPolyTime (fun p : Query => output p.1 p.2) Enc C := by
  have inputs : ComputableInPolyTime (fun p : Query × Clause Nat => (p.1.2,p.2)) (encPair Enc R) (encPair B R) :=
    (fst Enc R).snd'.prod (snd Enc R)
  exact mapWithInput (f := fun (p : Query) r => r.map (replace p.2)) kept_poly (replace_row_poly.comp inputs)

private theorem price_poly : ComputableInPolyTime price L encUnary :=
  unary_add' (unary_mul' (const 2) (encoding_length L)) (const 1)

theorem withinBudget_poly : ComputableInPolyTime (fun p : Query => withinBudget p.1 p.2) Enc encBool := by
  let removed := flip_poly.comp (snd C B).fst'
  let saved := (snd C B).snd'
  let count := countWithInput ((flatten L).comp kept_poly) removed
  let deletedBits := (encoding_length C).comp dropped_poly
  let costOld := unary_mul' (const 2) (price_poly.comp removed)
  let costNew := unary_mul' (const 2) (price_poly.comp saved)
  exact unary_le' (unary_mul' count costNew) (unary_add' deletedBits (unary_mul' count costOld))

theorem admissible_poly : ComputableInPolyTime (fun p : Query => admissible p.1 p.2) Enc encBool :=
  bool_and' valid_poly withinBudget_poly

private theorem orientations_poly : ComputableInPolyTime orientations R (encList B) := by
  let head := headD (encA := L) (encL := R) (0,false)
  let tail := head.comp (listTail L)
  let pairs := cons' (head.prod tail) (cons' (tail.prod head) (const []))
  exact (beq (length_list L) (const 2)).ite pairs (const [])

theorem candidates_poly : ComputableInPolyTime candidates C (encList B) :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => orientations r) id' (orientations_poly.comp (snd C R))

theorem pick_poly : ComputableInPolyTime pick C (encOption B) :=
  findWithInput candidates_poly admissible_poly

theorem advance_poly : ComputableInPolyTime advance C C :=
  (optionElimWithInput (body := output) pick_poly id' output_poly).of_enc_eq (fun f => by
    cases h : pick f <;> simp [advance,h])

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  (iterate_spec (length_list R) id' advance_poly (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (advance_bits g).trans bound)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) RelayReorder.refute_poly
    (RelayReorder.refute_poly.comp sweep_poly) ((optionSome encBool).comp (snd C encBool))).of_enc_eq (fun f => by
      cases h : RelayReorder.refute f <;> simp [refute,h])

end CanonicalResidual.ProjectionWidth.BinarySubstitution

#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.withinBudget_poly
#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.refute_poly
