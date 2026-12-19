import ResidualBinaryClauseMinimumPass
import ResidualAffineSignalExteriorSupportCliqueCoreSignedCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.BinaryClauseMinimum

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
  (Oracle build precedes encOracle build_poly precedes_poly)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry
  (short_poly)

set_option maxRecDepth 8000
set_option maxHeartbeats 190000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := encList L
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev Q := encPair O R
private abbrev P := encPair Q L

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

attribute [local irreducible] precedes build

private theorem discard_query_poly : ComputableInPolyTime
    (fun q : ((Oracle × Row) × Lit) × Lit => precedes q.1.1.1 q.1.2.negate q.2) (encPair P L) B := by
  let p := fst P L
  exact precedes_poly.comp (p.fst'.fst'.prod ((negate_poly.comp p.snd').prod (snd P L)))

private theorem discard_inner_poly : ComputableInPolyTime
    (fun q : (Oracle × Row) × Lit => q.1.2.any fun t => precedes q.1.1 q.2.negate t) P B :=
  anyWithInput (test := fun (q : (Oracle × Row) × Lit) t => precedes q.1.1 q.2.negate t)
    (fst Q L).snd' discard_query_poly

private theorem discard_cross_poly : ComputableInPolyTime (fun q : Oracle × Row =>
    q.2.any fun l => q.2.any fun t => precedes q.1 l.negate t) Q B :=
  anyWithInput (test := fun (q : Oracle × Row) (l : Lit) => q.2.any fun t => precedes q.1 l.negate t)
    (snd O R) discard_inner_poly

private theorem discard_poly : ComputableInPolyTime discard Q B := by
  have conflict : ComputableInPolyTime (fun q : Oracle × Row => q.1.1) Q B := (fst O R).fst'
  exact (bool_or' conflict discard_cross_poly).of_enc_eq (fun _ => rfl)

private theorem eligible_poly : ComputableInPolyTime (fun p : Oracle × Row => eligible p.1 p.2) Q R := by
  let l := snd Q L
  let live := bool_not.comp (precedes_poly.comp ((fst Q L).fst'.prod (l.prod (negate_poly.comp l))))
  exact filterWithInput (test := fun (q : Oracle × Row) l => !precedes q.1 l l.negate)
    ((AutarkyProfile.dedup_poly L).comp (snd O R)) live

private theorem dominated_poly : ComputableInPolyTime dominated P B := by
  let x := (fst P L).snd'
  let y := snd P L
  let apart := bool_not.comp (beq x y)
  let implies := precedes_poly.comp ((fst P L).fst'.fst'.prod (x.prod y))
  exact anyWithInput (test := fun (p : (Oracle × Row) × Lit) t => (p.2 != t) && precedes p.1.1 p.2 t)
    (fst Q L).snd' (bool_and' apart implies)

private theorem select_poly : ComputableInPolyTime select Q (encOption L) :=
  findWithInput (test := fun (p : Oracle × Row) l => dominated (p,l)) (snd O R) dominated_poly

private theorem erase_poly : ComputableInPolyTime erase (encPair R L) R := by
  let D := encPair R L
  exact filterWithInput (test := fun (p : Row × Lit) l => l != p.2) (fst R L)
    (bool_not.comp (beq (snd D L) (fst D L).snd'))

private theorem eraseStep_poly : ComputableInPolyTime (fun p : Oracle × Row => eraseStep p.1 p.2) Q R :=
  optionElimWithInput (body := fun (q : Oracle × Row) l => erase (q.2,l)) select_poly (snd O R)
    (erase_poly.comp ((fst Q L).snd'.prod (snd Q L)))

theorem trim_poly : ComputableInPolyTime (fun p : Oracle × Row => trim p.1 p.2) Q R :=
  (iterateWith_spec (fst O R) ((length_list L).comp eligible_poly) eligible_poly eraseStep_poly
    (fun p _ s => (R s).length ≤ (R (eligible p.1 p.2)).length) (fun _ => le_rfl)
    (fun p _ s _ h => (length_encList_sublist L (eraseStep_sublist p.1 s)).trans h)
    eligible_poly.polyBounded_length (fun _ _ _ _ h => h)).1

private theorem background_poly : ComputableInPolyTime background C C := filter short_poly

private theorem emit_poly : ComputableInPolyTime (fun p : Oracle × Row => emit p.1 p.2) Q C :=
  (short_poly.comp (snd O R)).ite (cons' (snd O R) (const []))
    (discard_poly.ite (const []) (cons' trim_poly (const [])))

private abbrev J := encPair O C

private theorem emit_for_poly : ComputableInPolyTime
    (fun p : (Oracle × CNF Nat) × Row => emit p.1.1 p.2) (encPair J R) C :=
  emit_poly.comp ((fst J R).fst'.prod (snd J R))

private theorem mapped_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat => p.2.flatMap (emit p.1)) J C :=
  flatMapWithInput (f := fun (p : Oracle × CNF Nat) r => emit p.1 r) (snd O C) emit_for_poly

private theorem prepare_poly : ComputableInPolyTime (fun f : CNF Nat => (build (background f),f)) C J :=
  (build_poly.comp background_poly).prod id'

theorem pass_poly : ComputableInPolyTime pass C C :=
  (mapped_poly.comp prepare_poly).of_enc_eq (fun _ => rfl)

private theorem append_bits (f g : CNF Nat) : (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList R (f ++ g)).length = (encList R f).length + (encList R g).length
  simp only [length_encList,List.map_append,List.sum_append]

private theorem emit_bits (o : Oracle) (r : Row) : (C (emit o r)).length ≤ (C [r]).length := by
  rcases emit_shape o r with none | ⟨s,one,sub⟩
  · rw [none]
    exact Nat.zero_le _
  · rw [one]
    have smaller := length_encList_sublist L sub
    change (R s).length ≤ (R r).length at smaller
    change (encList R [s]).length ≤ (encList R [r]).length
    rw [length_encList R [s],length_encList R [r]]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem pass_bits (f : CNF Nat) : (C (pass f)).length ≤ (C f).length := by
  have bound (o : Oracle) (rows : CNF Nat) : (C (rows.flatMap (emit o))).length ≤ (C rows).length := by
    induction rows with
    | nil => exact le_rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,append_bits,show r :: rs = [r] ++ rs from rfl,append_bits]
      exact Nat.add_le_add (emit_bits o r) ih
  exact bound _ f

private theorem mass_poly : ComputableInPolyTime mass C encUnary :=
  unary_add' (length_list R) ((length_list L).comp (flatten L))

theorem close_poly : ComputableInPolyTime close C C :=
  (iterate_spec mass_poly id' pass_poly (fun f _ s => (C s).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ s _ h => (pass_bits s).trans h)
    (id' (encIn := C)).polyBounded_length (fun _ _ _ _ h => h)).1

end CanonicalResidual.BinaryClauseMinimum
