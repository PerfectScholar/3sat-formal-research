import ResidualLinearPacketSyndromeClosureNative
import AffineConditionalSyndromePairInformationBarrier

namespace BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure

open Cslib Cslib.BitString SpanQuotient

set_option maxHeartbeats 1400000

def MenuShape (q : Mixed) : Prop :=
  q.2.2 = [] ∧ ∀ p ∈ q.2.1,
    p.1.length ≤ 3 ∧ zeroWord q.1 ∈ p.1 ∧ p.2 = [zeroWord q.1]

theorem apply_zero (m : Nat) (code : Program) :
    applyProgram m code (List.replicate m false) = List.replicate m false := by
  have width : (List.replicate m false : Bits).length = m := List.length_replicate
  have zero : ofList m (List.replicate m false) = 0 := by
    funext i
    simp [ofList,Bool.zero_eq_false]
  have same : ofList m (applyProgram m code (List.replicate m false)) =
      ofList m (List.replicate m false) := by rw [apply_read,zero,map_zero]
  exact (ofFn_ofList (apply_length m code _)).symm.trans
    ((congrArg List.ofFn same).trans (ofFn_ofList width))

private theorem project_menu_shape {m : Nat} {p : DensePair.Pair} (code : Program)
    (short : p.1.length ≤ 3) (zero : List.replicate m false ∈ p.1)
    (neutral : p.2 = [List.replicate m false]) :
    (projectPair m code p).1.length ≤ 3 ∧ List.replicate m false ∈ (projectPair m code p).1 ∧
      (projectPair m code p).2 = [List.replicate m false] := by
  change (projectBlock m code p.1).length ≤ 3 ∧ List.replicate m false ∈ projectBlock m code p.1 ∧
    projectBlock m code p.2 = [List.replicate m false]
  refine ⟨?_,?_,?_⟩
  · unfold projectBlock
    exact ((List.eraseDupsBy_sublist _).length_le.trans_eq (List.length_map _)).trans short
  · apply List.mem_eraseDupsBy_eq.mpr
    exact List.mem_map.mpr ⟨_,zero,apply_zero m code⟩
  · simpa only [neutral,projectBlock,List.map_cons,List.map_nil,apply_zero] using
      (show List.eraseDupsBy (fun a b : Bits => decide (a = b))
        [List.replicate m false] = [List.replicate m false] from rfl)

theorem regularize_menuShape {q : Mixed} (shape : MenuShape q) :
    MenuShape (regularize q) := by
  refine ⟨by simp [regularize,shape.1,projectBlocks],?_⟩
  intro p used
  obtain ⟨prior,hp,rfl⟩ := List.mem_map.mp used
  exact project_menu_shape [] (shape.2 _ hp).1 (shape.2 _ hp).2.1 (shape.2 _ hp).2.2

theorem projectRound_menuShape {q : Mixed} (shape : MenuShape q) :
    MenuShape (projectRound q) := by
  refine ⟨by simp [projectRound,shape.1,projectBlocks],?_⟩
  intro p used
  obtain ⟨prior,hp,rfl⟩ := List.mem_map.mp used
  have old := shape.2 _ (List.mem_filter.mp hp).1
  have width : (prepare q).1.length = q.1.length := apply_length ..
  simpa only [projectRound,zeroWord,width] using
    project_menu_shape (loadProjection q) old.1 old.2.1 old.2.2

theorem close_menuShape {q : Mixed} (shape : MenuShape q) :
    MenuShape (close q) := by
  have stepShape {p : Mixed} (hp : MenuShape p) : MenuShape (step p) := by
    unfold step
    split
    · exact hp
    · exact projectRound_menuShape hp
  have loop (n : Nat) : MenuShape ((step^[n]) (regularize q)) := by
    induction n with
    | zero => exact regularize_menuShape shape
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact stepShape ih
  exact loop _

theorem menuShape_blocks {q : Mixed} (shape : MenuShape q) {row : Options}
    (used : row ∈ (asInstance q).2) : row.length ≤ 3 := by
  have usedPair : row ∈ DensePair.unpack q.2.1 := by
    simpa only [asInstance,shape.1,List.append_nil] using used
  obtain ⟨p,hp,part⟩ := List.mem_flatMap.mp usedPair
  rcases List.mem_cons.mp part with eq | second
  · exact eq ▸ (shape.2 p hp).1
  · have eq := List.mem_singleton.mp second
    rw [eq,(shape.2 p hp).2.2]
    simp

end BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure

open Cslib.Logic.PL Cslib.Complexity
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome

theorem staged_menuShape (ms : Menus) : PairClosure.MenuShape (staged ms) := by
  let rows := Batch.fullBoard ms
  have length : (target rows ms).length = rows.length := by
    simp [target,xorWord,signature]
  have zero : charge rows [] = zeroWord (target rows ms) := by
    simp only [zeroWord,length]
    induction rows with
    | nil => rfl
    | cons r tail ih =>
      have z (vs : List Nat) : (vs.map (XORSAT.coefficient [])).sum = false := by
        induction vs with
        | nil => rfl
        | cons k ks tailZero => simp [XORSAT.coefficient,List.sum_cons,tailZero]
      change (r.vars.map (XORSAT.coefficient [])).sum :: charge tail [] =
        List.replicate (r :: tail).length false
      rw [z,List.length_cons,List.replicate_succ,ih]
  refine ⟨rfl,?_⟩
  intro p hp
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
  refine ⟨by simp [pack,block,Syndrome.choices],?_,?_⟩
  · change zeroWord (target rows ms) ∈ (Syndrome.choices m).map (charge rows)
    exact List.mem_map.mpr ⟨[],by simp [Syndrome.choices],zero⟩
  · exact congrArg (fun w : Bits => [w]) zero

theorem closed_menuShape (ms : Menus) : PairClosure.MenuShape (PairClosure.close (staged ms)) :=
  PairClosure.close_menuShape (staged_menuShape ms)

theorem closed_row_at_most_three (ms : Menus) {row : Options}
    (used : row ∈ (closed ms).2) : row.length ≤ 3 :=
  PairClosure.menuShape_blocks (closed_menuShape ms) used

theorem original_pair_barrier_outside (ms : Menus) :
    closed ms ≠ PairInformationBarrier.noCase ∧ closed ms ≠ PairInformationBarrier.yesCase := by
  let four := [PairInformationBarrier.zero,PairInformationBarrier.unit 0,
    PairInformationBarrier.unit 1,PairInformationBarrier.unit 2]
  have belongs : four ∈ PairInformationBarrier.noCase.2 := by decide +kernel
  have fourLength : four.length = 4 := rfl
  have excluded : closed ms ≠ PairInformationBarrier.noCase := by
    intro same
    have present : four ∈ (closed ms).2 := by rwa [same]
    have width := closed_row_at_most_three ms present
    omega
  refine ⟨excluded,?_⟩
  intro same
  have inYes : four ∈ PairInformationBarrier.yesCase.2 := PairInformationBarrier.same_blocks ▸ belongs
  have present : four ∈ (closed ms).2 := by rwa [same]
  have width := closed_row_at_most_three ms present
  omega

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure
