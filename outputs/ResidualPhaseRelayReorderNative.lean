import ResidualPhaseRelayReorder
import ResidualPhaseRelayChainNative

namespace CanonicalResidual.ProjectionWidth.RelayReorder

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open RelayUnion (Arm Plan)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev A := encPair (encPair L L) R
private abbrev Q := encList A
private abbrev RowPair := encPair R R
private abbrev Search := CNF Nat × Lit
private abbrev EncSearch := encPair C L
private abbrev Query := CNF Nat × Clause Nat
private abbrev EncQuery := encPair C R

set_option maxHeartbeats 1500000

theorem sameRow_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => sameRow p.1 p.2) RowPair encBool := by
  let query := fst RowPair L
  let lit := snd RowPair L
  have equalCounts := beq (countWithInput query.fst' lit) (countWithInput query.snd' lit)
  let test (p : Clause Nat × Clause Nat) l := p.1.count l == p.2.count l
  exact bool_and' (allWithInput (test := test) (fst R R) equalCounts)
    (allWithInput (test := test) (snd R R) equalCounts)

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem readTail_poly : ComputableInPolyTime (fun p : Search => readTail p.1 p.2) EncSearch R := by
  let query := fst EncSearch R
  let lit := snd EncSearch L
  let found := findWithInput (test := fun (p : Search) r => r.contains (Unate.flip p.2))
    (fst C L) (contains (snd EncSearch R) (flip_poly.comp query.snd'))
  let row := optionGetDWithInput found (const ([] : Clause Nat))
  exact filterWithInput (test := fun (p : Search) k => k != Unate.flip p.2) row
    (bool_not.comp (beq lit (flip_poly.comp (fst EncSearch L).snd')))

private theorem readArm_poly : ComputableInPolyTime (fun p : Search => readArm p.1 p.2) EncSearch A := by
  let target := (headD (encA := L) (encL := R) (0,false)).comp readTail_poly
  have payload := readTail_poly.comp ((fst C L).prod target)
  exact ((snd C L).prod target).prod payload

section
attribute [local irreducible] readArm ComputableInPolyTime encList encPair

private theorem arm_input_poly :
    ComputableInPolyTime (fun p : Query × Lit => (p.1.1,p.2))
      (encPair EncQuery L) EncSearch :=
  (fst EncQuery L).fst'.prod (snd EncQuery L)

private theorem arm_at_root_poly :
    ComputableInPolyTime (fun p : Query × Lit => readArm p.1.1 p.2) (encPair EncQuery L) A :=
  readArm_poly.comp arm_input_poly

theorem candidate_poly :
    ComputableInPolyTime (fun p : Query => candidate p.1 p.2) EncQuery Q :=
  mapWithInput (f := fun (p : Query) x => readArm p.1 x) (snd C R) arm_at_root_poly

end

private theorem alignRow_poly :
    ComputableInPolyTime (fun p : Plan × Clause Nat => alignRow p.1 p.2) (encPair Q R) R := by
  let request := encPair Q R
  let test (p : Plan × Clause Nat) s := sameRow s p.2
  have equal := sameRow_poly.comp ((snd request R).prod (fst request R).snd')
  have found := findWithInput (test := test) (RelayUnion.block_poly.comp (fst Q R)) equal
  exact optionGetDWithInput found (snd Q R)

theorem align_poly : ComputableInPolyTime (fun p : CNF Nat × Plan => align p.1 p.2) (encPair C Q) C := by
  let request := encPair C Q
  have input : ComputableInPolyTime (fun p : (CNF Nat × Plan) × Clause Nat => (p.1.2,p.2))
      (encPair request R) (encPair Q R) := (fst request R).snd'.prod (snd request R)
  exact mapWithInput (f := fun (p : CNF Nat × Plan) r => alignRow p.2 r) (fst C Q) (alignRow_poly.comp input)

private theorem normalizeQuery_poly :
    ComputableInPolyTime (fun p : Query => (align p.1 (candidate p.1 p.2),candidate p.1 p.2))
      EncQuery (encPair C Q) :=
  (align_poly.comp ((fst C R).prod candidate_poly)).prod candidate_poly

theorem ok_poly : ComputableInPolyTime (fun p : Query => ok p.1 p.2) EncQuery encBool :=
  RelayChain.admissible_poly.comp normalizeQuery_poly

theorem contract_poly : ComputableInPolyTime (fun p : Query => contract p.1 p.2) EncQuery C :=
  RelayChain.output_poly.comp normalizeQuery_poly

theorem pick_poly : ComputableInPolyTime pick C (encOption R) :=
  findWithInput id' ok_poly

theorem advance_poly : ComputableInPolyTime advance C C :=
  (optionElimWithInput (body := contract) pick_poly id' contract_poly).of_enc_eq (fun f => by
    cases h : pick f <;> simp [advance,h])

theorem align_bits (f : CNF Nat) (p : Plan) : (C (align f p)).length = (C f).length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change (C (alignRow p r :: align rs p)).length = (C (r :: rs)).length
    simp only [C,encList_cons,List.length_append,length_frame,RelayUnion.perm_bits L (alignRow_perm p r)]
    exact congrArg (fun n => 2 * (R r).length + 1 + n) ih

theorem contract_bits {f : CNF Nat} {r : Clause Nat} (pass : ok f r = true) :
    (C (contract f r)).length ≤ (C f).length :=
  (RelayChain.output_bits pass).trans_eq (align_bits f (candidate f r))

theorem advance_bits (f : CNF Nat) : (C (advance f)).length ≤ (C f).length := by
  cases h : pick f with
  | none => simp [advance,h]
  | some r => simpa only [advance,h,Option.elim_some] using contract_bits (picked_ok h)

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  (iterate_spec (length_list R) id' advance_poly (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (advance_bits g).trans bound)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  RelayChain.refute_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.RelayReorder

#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.align_bits
#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.refute_poly
