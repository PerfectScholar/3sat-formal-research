import ResidualLinearPacketSyndromeClosedShape

namespace BooleanWitnessAlgebra.Conditional.Syndrome.ClosedPairBarrier

open Cslib Cslib.BitString SpanQuotient
open PairInformationBarrier (zero unit direction noTarget yesTarget subtotals subtotals_exact)

set_option maxHeartbeats 6800000
set_option maxRecDepth 16000

/-! Retain the four independent directions while supplying a third distinct option in every row. -/
def special : Blocks :=
  (List.range 4).map fun b => [zero,direction b,direction ((b+1)%4)]

/-! A path of two unit-choice rows covers the same proper subsets of the triple. -/
def pathSlots (g : Nat) : Blocks :=
  [[zero,unit (3*g),unit (3*g+1)],[zero,unit (3*g+1),unit (3*g+2)]]

def ordinary : Blocks := (List.range 5).flatMap pathSlots

def mixedAt (t : Bits) : Mixed := (t,(special ++ ordinary).map (fun row => (row,[zero])),[])

def raw (t : Bits) : Instance := PairClosure.asInstance (mixedAt t)

private def sameSubtotals (a b : Blocks) : Bool :=
  let xs := subtotals 15 a
  let ys := subtotals 15 b
  xs.all ys.contains && ys.all xs.contains

private theorem sameSubtotals_sound {a b : Blocks} (check : sameSubtotals a b = true) :
    choices 15 a = choices 15 b := by
  have ⟨left,right⟩ := Bool.and_eq_true_iff.mp check
  ext z
  rw [subtotals_exact,subtotals_exact]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,List.contains_iff_mem.mp (List.all_eq_true.mp left w hw),rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,List.contains_iff_mem.mp (List.all_eq_true.mp right w hw),rfl⟩

theorem special_choices :
    choices 15 special = choices 15 PairInformationBarrier.specialRows := by
  apply sameSubtotals_sound
  decide +kernel

private theorem slot_choices (g : Fin 5) :
    choices 15 (pathSlots g.val) = choices 15 (PairInformationBarrier.twoSlots g.val) := by
  have check : ∀ i : Fin 5, sameSubtotals (pathSlots i.val) (PairInformationBarrier.twoSlots i.val) =
      true := by decide +kernel
  exact sameSubtotals_sound (check g)

private theorem flat_choices (ids : List Nat) (bounded : ∀ i ∈ ids, i < 5) :
    choices 15 (ids.flatMap pathSlots) = choices 15 (ids.flatMap PairInformationBarrier.twoSlots) := by
  induction ids with
  | nil => rfl
  | cons a rest ih =>
    have head := slot_choices ⟨a,bounded a List.mem_cons_self⟩
    have tail := ih (fun i hi => bounded i (List.mem_cons_of_mem _ hi))
    ext z
    change z ∈ choices 15 (pathSlots a ++ rest.flatMap pathSlots) ↔
      z ∈ choices 15 (PairInformationBarrier.twoSlots a ++ rest.flatMap PairInformationBarrier.twoSlots)
    rw [Occurrence.choices_append,Occurrence.choices_append,head,tail]

theorem ordinary_choices :
    choices 15 ordinary = choices 15 PairInformationBarrier.normalRows :=
  flat_choices _ (fun _ h => List.mem_range.mp h)

theorem mixed_menuShape {t : Bits} (width : t.length = 15) : PairClosure.MenuShape (mixedAt t) := by
  refine ⟨rfl,?_⟩
  intro p used
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp used
  have test : (special ++ ordinary).all (fun row => (row.length == 3) && row.contains zero) = true := by
    decide +kernel
  obtain ⟨count,here⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test row hrow)
  have zeroT : zeroWord t = zero := by simp [zeroWord,zero,width]
  exact ⟨(beq_iff_eq.mp count).le,zeroT.symm ▸ List.contains_iff_mem.mp here,congrArg (fun w => [w]) zeroT.symm⟩

theorem mixed_fixed {t : Bits} (width : t.length = 15) :
    PairClosure.close (mixedAt t) = mixedAt t := by
  have sample : PairClosure.regularize (mixedAt noTarget) = mixedAt noTarget ∧
      PairClosure.quiet (mixedAt noTarget) = true := by decide +kernel
  have noWidth : noTarget.length = 15 := rfl
  have stable : PairClosure.regularize (mixedAt t) = mixedAt t := by
    have rows := congrArg Prod.snd sample.1
    refine Prod.ext ?_ ?_
    · rfl
    · simpa only [PairClosure.regularize,mixedAt,width,noWidth] using rows
  have quiet : PairClosure.quiet (mixedAt t) = true := by
    simpa only [PairClosure.quiet,mixedAt,width,noWidth] using sample.2
  have single : PairClosure.step (mixedAt t) = mixedAt t := by simp [PairClosure.step,quiet]
  have iterated (n : Nat) : (PairClosure.step^[n]) (mixedAt t) = mixedAt t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,single]
  unfold PairClosure.close
  rw [stable]
  exact iterated _

theorem raw_exact {t : Bits} (width : t.length = 15) :
    RePair.HasSum (raw t) ↔ RePair.HasSum (PairInformationBarrier.instanceAt t) := by
  have neutral : ofList 15 zero = 0 := by
    have z := read_zero t
    have eq : zeroWord t = zero := by simp [zeroWord,zero,width]
    rwa [width,eq] at z
  unfold RePair.HasSum
  change ofList t.length t ∈ choices t.length (DensePair.unpack
      ((special ++ ordinary).map (fun row => (row,[zero]))) ++ []) ↔
    ofList t.length t ∈ choices t.length (PairInformationBarrier.specialRows ++
      PairInformationBarrier.normalRows)
  rw [width,List.append_nil,Occurrence.neutral_pairs _ _ neutral,Occurrence.choices_append,
    Occurrence.choices_append,special_choices,ordinary_choices]

theorem exceptional_eq {t : Bits} (width : t.length = 15) :
    MixedMatching.exceptional (raw t) = special := by
  have sample : MixedMatching.exceptional (raw noTarget) = special := by decide +kernel
  have same : MixedMatching.regular t = MixedMatching.regular noTarget := by
    funext row
    simp [MixedMatching.regular,zeroWord,width,noTarget]
  simpa only [MixedMatching.exceptional,raw,PairClosure.asInstance,mixedAt,same] using sample

theorem all_pair_patterns {t : Bits} (width : t.length = 15) (i j : Fin t.length)
    (different : i ≠ j) (u v : Bool) :
    DemandPairs.possible (raw t,(i.val,j.val),(u,v)) = true := by
  obtain ⟨s,hs,hᵢ,hⱼ⟩ := (DemandPairs.possible_exact (PairInformationBarrier.instanceAt t) i j u v).mp
    (PairInformationBarrier.all_pair_patterns width i j different u v)
  apply (DemandPairs.possible_exact (raw t) i j u v).mpr
  have rows : choices t.length special = choices t.length PairInformationBarrier.specialRows := by
    rw [width,special_choices]
  rw [(PairInformationBarrier.same_partition width).1] at hs
  change s ∈ choices t.length PairInformationBarrier.specialRows at hs
  rw [← rows] at hs
  have member : s ∈ choices t.length (MixedMatching.exceptional (raw t)) := by rwa [exceptional_eq width]
  exact ⟨s,member,hᵢ,hⱼ⟩

theorem opposite_answers : ¬ RePair.HasSum (raw noTarget) ∧ RePair.HasSum (raw yesTarget) :=
  ⟨fun yes => PairInformationBarrier.opposite_answers.1 ((raw_exact rfl).mp yes),
    (raw_exact rfl).mpr PairInformationBarrier.opposite_answers.2⟩

theorem equal_observations :
    (raw noTarget).2 = (raw yesTarget).2 ∧
    DemandEnvelope.lower (raw noTarget) = DemandEnvelope.lower (raw yesTarget) ∧
    DemandEnvelope.upper (raw noTarget) = DemandEnvelope.upper (raw yesTarget) ∧
    PairInformationBarrier.pairTable (raw noTarget) = PairInformationBarrier.pairTable (raw yesTarget) := by
  have bounds : DemandEnvelope.lower (raw noTarget) = DemandEnvelope.lower (raw yesTarget) ∧
      DemandEnvelope.upper (raw noTarget) = DemandEnvelope.upper (raw yesTarget) := by decide +kernel
  refine ⟨rfl,bounds.1,bounds.2,?_⟩
  funext i j u v
  by_cases same : i = j
  · simp [PairInformationBarrier.pairTable,same]
  · simpa only [PairInformationBarrier.pairTable,ite_eq_right same] using
      (all_pair_patterns (t := noTarget) rfl i j same u v).trans
        (all_pair_patterns (t := yesTarget) rfl i j same u v).symm

theorem no_decider_on_menu_fixed_points
    (d : Blocks → Bits → Bits → PairInformationBarrier.PairTable → Bool) :
    ¬ ∀ q : Mixed, q.1.length = 15 → PairClosure.MenuShape q → PairClosure.close q = q →
      let r := PairClosure.asInstance q
      d r.2 (DemandEnvelope.lower r) (DemandEnvelope.upper r)
        (PairInformationBarrier.pairTable r) = true ↔ RePair.HasSum r := by
  intro exactOn
  have yes : d (raw yesTarget).2 (DemandEnvelope.lower (raw yesTarget))
      (DemandEnvelope.upper (raw yesTarget)) (PairInformationBarrier.pairTable (raw yesTarget)) =
        true :=
    (exactOn (mixedAt yesTarget) rfl (mixed_menuShape rfl) (mixed_fixed rfl)).mpr opposite_answers.2
  rw [← equal_observations.1,← equal_observations.2.1,← equal_observations.2.2.1,
    ← equal_observations.2.2.2] at yes
  exact opposite_answers.1
    ((exactOn (mixedAt noTarget) rfl (mixed_menuShape rfl) (mixed_fixed rfl)).mp yes)

end BooleanWitnessAlgebra.Conditional.Syndrome.ClosedPairBarrier
