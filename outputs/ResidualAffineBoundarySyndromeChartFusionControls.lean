import ResidualAffineBoundarySyndromeChartFusionBridge
import ResidualAffineBoundarySyndromeChartNormalizeControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope bit tabulate words)

local notation "observe" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

theorem fit_slot_count : words.length * (2 * words.length + words.length ^ 2) = 640 := by decide

def leftTable : Entry := ((0,1,2),tabulate fun w => !w.1 && (!w.2.1 || !w.2.2))
def rightTable : Entry := ((0,2,3),tabulate fun w => !w.1 && (w.2.1 || w.2.2))
def xOnly : Entry := ((0,0,0),tabulate fun w => w == (false,false,false))
def reverseChain : State := ([],Normalize.Controls.chain.2.reverse)

theorem chain_inputs : Normalize.observations reverseChain = [rightTable,leftTable] := by
  decide +kernel

theorem chain_one_table : observations reverseChain = [xOnly] := by
  rw [observations,chain_inputs]
  decide +kernel

theorem chain_period_recovered : (directions reverseChain).Holds Normalize.Controls.chainFlip := by
  have allCovered : uncovered reverseChain = [] := by decide +kernel
  apply (singleton_directions_exact chain_one_table allCovered _).mpr
  refine ⟨by simp [reverseChain,Adaptive.Orbit.kernel,AffineSystem.Holds],?_⟩
  have eval_reverse (a : Assignment) : reverseChain.2.eval a = Normalize.Controls.chain.2.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,reverseChain,List.mem_reverse]
  intro a _
  rw [eval_reverse,eval_reverse,Normalize.Controls.chain_global_period]

def centerTable : Entry := ((0,2,3),tabulate fun w => !w.1 && w.2.1 && !w.2.2)
def endTable : Entry := ((0,3,4),tabulate fun w => !w.1 && (w.2.1 || w.2.2))

private def unionBit (l r : Entry) (a : Assignment) : Bool :=
  bit l.2 (observe l.1 a) || bit r.2 (observe r.1 a)

private theorem unionBit_exact (l r : Entry) (a : Assignment) : unionBit l r a = true ↔ PairBlocks l r a := by
  simp only [unionBit,Bool.or_eq_true,PairBlocks,BlocksAt]

private def assignment (mask : Nat) : Assignment := mask.testBit

private def flipAt (a : Assignment) (v : Nat) : Assignment := fun w => if w = v then !a w else a w

private def Essential (l r : Entry) (v : Nat) : Prop :=
  ∃ mask : Nat, unionBit l r (assignment mask) = true ∧
    unionBit l r (flipAt (assignment mask) v) = false

private theorem essential_present {l r : Entry} {s : Scope} {v : Nat} (needs : Essential l r v)
    (determ : Determined [] l r s) : v ∈ reads s := by
  obtain ⟨m,on,off⟩ := needs
  by_contra miss
  have keep (w : Nat) (used : w ∈ reads s) : assignment m w = flipAt (assignment m) v w := by
    have diff : w ≠ v := fun h => miss (h ▸ used)
    simp only [flipAt,ite_eq_right diff]
  have same : observe s (assignment m) = observe s (flipAt (assignment m) v) := by
    unfold BinaryTorsoPath.TwoCut.ScopedFlips.restrict
    rw [keep s.1 (by simp [reads]),keep s.2.1 (by simp [reads]),keep s.2.2 (by simp [reads])]
  have zero (a : Assignment) : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  have yes := (determ _ _ (zero _) (zero _) same).mp ((unionBit_exact ..).mp on)
  exact Bool.noConfusion (((unionBit_exact ..).mpr yes).symm.trans off)

private theorem obstruct_four {l r : Entry} (ns : List Nat) (distinct : ns.Nodup) (count : ns.length = 4)
    (needed : ∀ v ∈ ns, Essential l r v) (s : Scope) : ¬ Determined [] l r s := by
  intro determ
  have sub : ns.toFinset ⊆ (reads s).toFinset :=
    fun _ hv => List.mem_toFinset.mpr (essential_present (needed _ (List.mem_toFinset.mp hv)) determ)
  have size := (Finset.card_le_card sub).trans (List.toFinset_card_le (reads s))
  rw [List.toFinset_card_of_nodup distinct,count] at size
  simp [reads] at size

theorem negative_pairs (ss : List Scope) :
    fuse [] ss leftTable centerTable = none ∧ fuse [] ss leftTable endTable = none ∧
    fuse [] ss centerTable endTable = none := by
  refine ⟨fuse_complete.mpr ?_,fuse_complete.mpr ?_,fuse_complete.mpr ?_⟩
  · intro s _
    refine obstruct_four [0,1,2,3] (by decide) rfl ?_ s
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨12,by decide,by decide⟩
    · exact ⟨10,by decide,by decide⟩
    · exact ⟨6,by decide,by decide⟩
  · intro s _
    refine obstruct_four [0,1,2,3] (by decide) rfl ?_ s
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨14,by decide,by decide⟩
  · intro s _
    refine obstruct_four [0,2,3,4] (by decide) rfl ?_ s
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨8,by decide,by decide⟩
    · exact ⟨16,by decide,by decide⟩

theorem negative_fixed (ss : List Scope) :
    close [] ss [leftTable,centerTable,endTable] = [leftTable,centerTable,endTable] := by
  have noneFound : pick [] ss [leftTable,centerTable,endTable] = none := by
    apply pick_none.mpr
    intro l hl r hr
    change l ∈ [(leftTable,0),(centerTable,1),(endTable,2)] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · change r ∈ [centerTable,endTable] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact (negative_pairs ss).1
      · exact (negative_pairs ss).2.1
    · change r ∈ [endTable] at hr
      obtain rfl := List.mem_singleton.mp hr
      exact (negative_pairs ss).2.2
    · exact (List.not_mem_nil hr).elim
  exact Function.iterate_fixed ((step_fixed_iff ..).mpr noneFound) _

theorem negative_global_one_read (a : Assignment) :
    BlocksAny [leftTable,centerTable,endTable] a ↔ a 0 = false := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [BlocksAny,BlocksAt,leftTable,centerTable,endTable,BinaryTorsoPath.TwoCut.ScopedFlips.restrict,
      h0,h1,h2,h3,h4]

def bridgeFixture : State := ([⟨[1,4],true⟩],Normalize.Controls.chain.2 ++ [[(4,true)]])
private def fixturePlan : Plan := makePlan (trim bridgeFixture)
private def unit : State := ([],[[(4,true)]])

private theorem fixtureBridge : fixturePlan.1 = [⟨[1,4],true⟩] := by decide +kernel

private theorem fixtureBlocks : ∀ p ∈ fixturePlan.2, p = reverseChain ∨ p = unit := by
  decide +kernel

private theorem fixtureBase : mergeBoards fixturePlan.2 = [] := by decide +kernel

private theorem old_width : (Normalize.reduce fixturePlan).1.length = 1 := by decide +kernel

private theorem new_empty : (reduce fixturePlan).1 = [] := by
  apply reduce_empty
  · rw [fixtureBase]
    exact ⟨fun _ => false,by simp [AffineSystem.Holds]⟩
  · intro a _
    let d := Normalize.Controls.chainFlip
    have unitStable : (directions unit).Holds d := by
      apply directions_extend
      apply Normalize.directions_extend
      apply Prune.directions_extend
      apply Charts.directions_extend
      exact (AffineRows.test_exact ..).mp (by decide +kernel)
    have allStable : (family fixturePlan.2).Holds d := by
      intro e member
      obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp member
      rcases fixtureBlocks p hp with rfl | rfl
      · exact chain_period_recovered e he
      · exact unitStable e he
    have flipYes : ((a 1 ^^ d 1) ^^ (a 4 ^^ d 4)) = !(a 1 ^^ a 4) := by
      cases a 1 <;> cases a 4 <;> rfl
    by_cases good : (a 1 ^^ a 4) = true
    · refine ⟨fun _ => false,family_zero _,?_⟩
      simpa [fixtureBridge,FlipNormalization.xor,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,
        Bool.zero_eq_false] using good
    · refine ⟨d,allStable,?_⟩
      rw [fixtureBridge]
      have off := Bool.eq_false_iff.mpr good
      have on : ((a 1 ^^ d 1) ^^ (a 4 ^^ d 4)) = true :=
        flipYes.trans (by simp only [off,Bool.not_false])
      simpa only [AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Bool.add_eq_xor,Bool.zero_eq_false,Bool.xor_false,FlipNormalization.xor] using on

theorem bridge_comparison : (Normalize.reduce fixturePlan).1.length = 1 ∧ (reduce fixturePlan).1.length = 0 :=
  ⟨old_width,List.length_eq_zero_iff.mpr new_empty⟩

private theorem fixture_sat : Satisfiable bridgeFixture := by
  refine ⟨fun v => v == 0 || v == 4,?_,?_⟩
  · simp [bridgeFixture,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  · rfl

private theorem local_zero_ready : ∀ p ∈ fixturePlan.2, (checkLocal [] p []).isSome = true := by
  decide +kernel

attribute [local irreducible] makePlan trim reduce inspect checkLocal in
theorem enters_zero_budget : tryDirect 0 bridgeFixture = some true := by
  let r := reduce fixturePlan
  have width : r.1.length = 0 := bridge_comparison.2
  have empty : r.1 = [] := new_empty
  have sameBlocks : r.2 = fixturePlan.2 := by unfold r reduce reduceWith; rfl
  have smaller : r.1.length < fixturePlan.1.length := by rw [width,fixtureBridge]; decide
  have ready : (inspect 0 r).isSome = true := by
    apply inspect_complete 0 r width.le
    intro p hp w hw
    rw [width] at hw
    have only : w = [] := by
      simpa [CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.words] using hw
    rw [empty,only]
    exact local_zero_ready p (sameBlocks ▸ hp)
  have run : tryDirect 0 bridgeFixture = inspect 0 r := by
    change (if r.1.length < fixturePlan.1.length then inspect 0 r else none) = _
    exact ite_eq_left smaller
  rw [← run] at ready
  cases h : tryDirect 0 bridgeFixture with
  | none => simp [h] at ready
  | some a => exact congrArg some ((tryDirect_exact h).mpr fixture_sat)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.Controls
