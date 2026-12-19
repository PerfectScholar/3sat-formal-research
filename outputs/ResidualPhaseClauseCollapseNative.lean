import ResidualPhaseClauseCollapse
import ResidualPhaseBinarySubstitutionNative

namespace CanonicalResidual.ProjectionWidth.ClauseCollapse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input phase outsideRows)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := BinarySubstitution.encCNF
private abbrev I := encPair C encNat
private abbrev P := encPair encBool R
private abbrev Request := Input × Plan
private abbrev E := encPair I P

set_option maxHeartbeats 1500000

theorem alphabet_poly : ComputableInPolyTime alphabet I R := by
  let q := fst I encNat
  let v := snd I encNat
  have names := (CNF.computableInPolyTime_distinctVars encNat).comp (fst C encNat)
  have others := filterWithInput (test := fun (p : Input) (n : Nat) => n != p.2) names
    (bool_not.comp (beq v q.snd'))
  let ns := encList encNat
  let name := snd ns encNat
  have signed : ComputableInPolyTime (fun p : List Nat × Nat => [(p.2,false),(p.2,true)])
      (encPair ns encNat) R :=
    cons' (name.prod (const false)) (cons' (name.prod (const true)) (const []))
  exact (flatMapWithInput (f := fun (_ : List Nat) n => [(n,false),(n,true)]) id' signed).comp others

theorem plans_poly : ComputableInPolyTime plans I (encList P) := by
  let row := snd I R
  have marked : ComputableInPolyTime (fun p : Input × Clause Nat => [(false,p.2),(true,p.2)])
      (encPair I R) (encList P) :=
    cons' ((const false).prod row) (cons' ((const true).prod row) (const []))
  exact flatMapWithInput (f := fun (_ : Input) (r : Clause Nat) => [(false,r),(true,r)])
    ((ConsequenceClosure.shortWords_poly L 2).comp alphabet_poly) marked

private theorem outside_poly : ComputableInPolyTime outsideRows I C := by
  let name := snd C encNat
  exact PairProjection.outsideRows_poly.comp ((fst C encNat).prod (name.prod name))

private theorem frame_poly : ComputableInPolyTime ContextualBinaryPivot.frame I C :=
  (filter (unary_le' (length_list L) (const 2))).comp outside_poly

private theorem phase_selected_poly : ComputableInPolyTime (fun q : Request => phase q.1 q.2.1) E C := by
  let input := fst I P
  refine ((snd I P).fst'.ite ((BoundedPivot.phase_poly true).comp input)
    ((BoundedPivot.phase_poly false).comp input)).of_enc_eq ?_
  rintro ⟨p,b,r⟩
  cases b <;> rfl

theorem collapse_poly : ComputableInPolyTime (fun q : Request => collapse q.1 q.2) E encBool := by
  let binary := frame_poly.comp (fst I P)
  let row := cons' (snd I P).snd' (const [])
  have forward := JointPivot.implies_poly.comp ((listAppend' binary phase_selected_poly).prod row)
  have backward := JointPivot.implies_poly.comp ((listAppend' binary row).prod phase_selected_poly)
  exact bool_and' forward backward

theorem generated_poly : ComputableInPolyTime (fun q : Request => generated q.1 q.2) E C := by
  let input := fst I P
  let flag := (snd I P).fst'
  have opposite : ComputableInPolyTime (fun q : Request => phase q.1 (!q.2.1)) E C := by
    refine (flag.ite ((BoundedPivot.phase_poly false).comp input) ((BoundedPivot.phase_poly true).comp input)).of_enc_eq ?_
    rintro ⟨p,b,r⟩
    cases b <;> rfl
  let row := snd E R
  let mark := (fst E R).snd'.snd'
  have prepended := mapWithInput (f := fun (q : Request) (r : Clause Nat) => q.2.2 ++ r) opposite (listAppend' mark row)
  have clean := (AutarkyProfile.dedup_poly R).comp GuardSupport.SourceProjection.tidy_poly
  exact clean.comp prepended

theorem output_poly : ComputableInPolyTime (fun q : Request => output q.1 q.2) E C :=
  listAppend' (outside_poly.comp (fst I P)) generated_poly

theorem admissible_poly : ComputableInPolyTime (fun q : Request => admissible q.1 q.2) E encBool := by
  let original := (fst I P).fst'
  let count := length_list R
  let bits := encoding_length C
  have width := (computableInPolyTime_all_length_le 3).comp output_poly
  have shrinks := unary_lt' (count.comp output_poly) (count.comp original)
  have paid := unary_le' (bits.comp output_poly) (bits.comp original)
  exact bool_and' (bool_and' (bool_and' collapse_poly width) shrinks) paid

theorem pickPlan_poly : ComputableInPolyTime pickPlan I (encOption P) :=
  findWithInput plans_poly admissible_poly

theorem pick_poly : ComputableInPolyTime pick C (encOption encNat) :=
  (computableInPolyTime_all_length_le 3).ite
    (findWithInput (test := fun f v => (pickPlan (f,v)).isSome)
      (CNF.computableInPolyTime_distinctVars encNat) (optionIsSome pickPlan_poly)) (const none)

theorem applyPivot_poly : ComputableInPolyTime applyPivot I C :=
  optionElimWithInput (body := output) pickPlan_poly (fst C encNat) output_poly

theorem advance_poly : ComputableInPolyTime advance C C :=
  optionElimWithInput (body := fun f v => applyPivot (f,v)) pick_poly id' applyPivot_poly

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  (iterate_spec (length_list R) id' advance_poly (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (advance_bits g).trans bound)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) BinarySubstitution.refute_poly
    (BinarySubstitution.refute_poly.comp sweep_poly) ((optionSome encBool).comp (snd C encBool))).of_enc_eq (fun f => by
      cases h : BinarySubstitution.refute f <;> simp [refute,h])

end CanonicalResidual.ProjectionWidth.ClauseCollapse

#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.collapse_poly
#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.refute_poly
