import ResidualIncidencePackedCover
import ResidualIncidenceSharedPivotExample

namespace CanonicalResidual.FourCube.PackedCover.Examples

open Cslib.Logic.PL
open BoundaryStates (Fits MajorityClosed majority)
open SharedPivot.Examples (family binaryFamily positive_family_exact binaryFamily_width)

private def glue : CNF Nat :=
  [[(6,false),(7,true)],[(6,true),(7,false)],[(0,false),(6,true)]]

private def other : Clause Nat := [(6,true),(7,true),(8,true)]

private def shorter : Clause Nat := [(6,true),(8,true)]

def paired (sign : Bool) : Guarded.Query :=
  let q := family 0 sign
  (q.1 ++ glue,q.2.1 ++ [other],q.2.2)

private def representation : CNF Nat := (binaryFamily 0 ++ glue) ++ [shorter]

private theorem glue_width : Context.Binary glue := by
  intro r hr
  simp [glue] at hr
  rcases hr with rfl | rfl | rfl <;> decide

private theorem glue_exact (a : Nat → Bool) (h : glue.eval a = true) :
    other.eval a = shorter.eval a := by
  have same : a 6 = a 7 := by
    cases h6 : a 6 <;> cases h7 : a 7 <;>
      simp [glue,CNF.eval_cons,Clause.eval_cons,Literal.eval,h6,h7] at h ⊢
  rw [other,shorter]
  simp [Clause.eval_cons,Literal.eval,← same]

theorem positive_exact (a : Nat → Bool) :
    Guarded.Holds (paired true) a ↔ representation.eval a = true := by
  unfold paired representation
  simp only [Guarded.Holds,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨b,link⟩,⟨g,side⟩,m⟩
    exact ⟨⟨(positive_family_exact 0 a).mp ⟨b,g,m⟩,link⟩,(glue_exact a link).symm.trans side⟩
  · rintro ⟨⟨core,link⟩,side⟩
    obtain ⟨b,g,m⟩ := (positive_family_exact 0 a).mpr core
    exact ⟨⟨b,link⟩,⟨g,(glue_exact a link).trans side⟩,m⟩

private theorem representation_width : Context.Binary representation := by
  intro r hr
  rcases List.mem_append.mp hr with before | after
  · exact (List.mem_append.mp before).elim (binaryFamily_width 0 r) (glue_width r)
  · simp only [List.mem_singleton] at after
    subst r
    decide

theorem no_common_name (sign : Bool) : CommonPivot.find (paired sign).2.1 = none := by
  cases sign <;> decide +kernel

theorem packed_size (sign : Bool) :
    (pack (paired sign).2.1).length = 2 ∧ (cover (paired sign).2.1).length = 6 ∧
      (transversal (paired sign).2.1).length = 2 := by
  cases sign <;> decide +kernel

theorem paired_shape (sign : Bool) : shape (paired sign,transversal (paired sign).2.1) = true := by
  cases sign <;> decide +kernel

theorem paired_room (sign : Bool) : room (paired sign,transversal (paired sign).2.1) = true := by
  cases sign <;> decide +kernel

theorem paired_bank_count (sign : Bool) : (words (paired sign,transversal (paired sign).2.1)).length = 4 := by
  rw [words_count (paired_room sign),(packed_size sign).2.2]
  decide

theorem two_names_necessary (sign : Bool) (names : Finset Nat)
    (hit : ∀ r ∈ (paired sign).2.1,∃ l ∈ r,l.1 ∈ names) : 2 ≤ names.card := by
  simpa only [(packed_size sign).1] using pack_card_le names hit

theorem positive_synth : ∃ g,synth (paired true) = some g := by
  apply synth_of_majority (paired_shape true) (paired_room true)
  intro a b c ha hb hc
  exact (positive_exact _).mpr (BinaryCoreSummary.widthTwo_majority _ representation_width a b c
    ((positive_exact _).mp ha) ((positive_exact _).mp hb) ((positive_exact _).mp hc))

private def holdsTest (q : Guarded.Query) (a : Nat → Bool) : Bool :=
  q.1.eval a && q.2.1.eval a && (terms q.2.2).any (fun t => t.all (Literal.eval a))

private theorem holdsTest_iff (q : Guarded.Query) (a : Nat → Bool) :
    holdsTest q a = true ↔ Guarded.Holds q a := by
  have term (t : Clause Nat) : t.all (Literal.eval a) = true ↔ Fits a t := by
    simp [Fits,List.all_eq_true,Literal.eval_eq_true_iff]
  simp only [holdsTest,Guarded.Holds,Models,Bool.and_eq_true,List.any_eq_true,term,and_assoc]

theorem other_is_essential : ∃ a : Nat → Bool,
    Guarded.Holds ((family 0 true).1 ++ glue,(family 0 true).2.1,(family 0 true).2.2) a ∧
      ¬ Guarded.Holds (paired true) a := by
  let a : Nat → Bool := ([1,2] : List Nat).contains
  refine ⟨a,(holdsTest_iff ..).mp (by decide +kernel),?_⟩
  intro h
  have yes := (holdsTest_iff ..).mpr h
  exact Bool.false_ne_true ((show holdsTest (paired true) a = false by decide +kernel).symm.trans yes)

private theorem negative_majority : ¬ MajorityClosed (Guarded.Holds (paired false)) := by
  intro closed
  let a : Nat → Bool := ([0,1,6,7,8] : List Nat).contains
  let b : Nat → Bool := ([2,6,7,8] : List Nat).contains
  let c : Nat → Bool := ([0,3,6,7,8] : List Nat).contains
  have result := closed a b c ((holdsTest_iff ..).mp (by decide +kernel))
    ((holdsTest_iff ..).mp (by decide +kernel)) ((holdsTest_iff ..).mp (by decide +kernel))
  have bad : holdsTest (paired false) (fun v => majority (a v) (b v) (c v)) = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans ((holdsTest_iff ..).mpr result))

theorem negative_declines : synth (paired false) = none := by
  cases e : synth (paired false) with
  | none => rfl
  | some g =>
    obtain ⟨w,onAll⟩ := synth_exact e
    apply (negative_majority ?_).elim
    intro a b c ha hb hc
    exact (onAll _).mp (BinaryCoreSummary.widthTwo_majority _ w a b c
      ((onAll _).mpr ha) ((onAll _).mpr hb) ((onAll _).mpr hc))

theorem negative_no_binary (g : CNF Nat) (thin : Context.Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope (paired false)) a ↔ Guarded.Holds (paired false) a :=
  decline_no_binary (paired_shape false) (paired_room false) negative_declines g thin

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat := t.map fun l => [(4,!x),(5,!y),l]

private def raw (sign : Bool) : CNF Nat :=
  let p := paired sign
  let t := p.2.2
  rawPart false false t.1 ++ rawPart false true t.2.1 ++
    rawPart true false t.2.2.1 ++ rawPart true true t.2.2.2 ++ p.1 ++ p.2.1

theorem raw_extracts (sign : Bool) : IncidenceGuarded.query (raw sign,4,5) = paired sign := by
  cases sign <;> rfl

theorem raw_former_declines : IncidenceSharedPivot.binary (raw true) = none := by
  decide +kernel

theorem raw_recovers : IncidencePackedCover.binary (raw true) = some true := by
  obtain ⟨g,compiled⟩ := positive_synth
  have ok : IncidenceSaturated.ready (raw true,4,5) = true := by decide +kernel
  have reduced : IncidencePackedCover.compile (raw true,4,5) =
      some (IncidenceGuarded.fix (raw true,4,5) g) := by
    simp [IncidencePackedCover.compile,ok,raw_extracts,compiled]
  have zone : [4,5] ∈ IncidenceAutarky.zones (raw true) := by decide +kernel
  have worked : IncidencePackedCover.entry (raw true,[4,5]) =
      some (Cslib.Complexity.TwoSAT.solve (IncidenceGuarded.fix (raw true,4,5) g)) := by
    change (IncidencePackedCover.compile (raw true,4,5)).map Cslib.Complexity.TwoSAT.solve = _
    rw [reduced]
    rfl
  have sat : (raw true).Satisfiable := ⟨([0,1,4,6,7,8] : List Nat).contains,by decide +kernel⟩
  have result := (IncidencePackedCover.entry_exact (p := (raw true,[4,5])) worked).mpr sat
  exact IncidencePackedCover.binary_of_entry zone (by simpa only [result] using worked)

theorem raw_staged : IncidencePackedCover.probe 1 (raw true) = some true :=
  IncidencePackedCover.probe_of_binary raw_recovers

end CanonicalResidual.FourCube.PackedCover.Examples
