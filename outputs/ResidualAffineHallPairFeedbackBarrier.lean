import ResidualAffineHallPairFeedback
import ResidualAffineScopedImage

namespace CanonicalResidual.AffineHallDemands.PairFeedback.Barrier

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth SemanticSupport PhaseJoin
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open ChoiceMatching (Choice Tag Matchable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 10000000
set_option maxRecDepth 6144

def rim : List (Nat × Nat) := [(1,2),(2,3),(3,4),(4,5),(1,5)]
def links (i j : Nat) : Bool := i == 0 || rim.contains (i,j)
def conflict (x y : Nat) : Bool := x < y &&
  ((x/3 == y/3) || (x%3 == y%3 && links (x/3) (y/3)))

def names : List Nat := List.range 18
def edge (x y : Nat) : Clause Nat := [(x,false),(y,false)]
def wheelFrame : CNF Nat := names.flatMap fun x => (names.filter (conflict x)).map (edge x)

def wheelRow (i : Nat) : Clause Nat := (List.range 3).map fun c => (3*i+c,true)
def wheelRows : CNF Nat := (List.range 6).map wheelRow
def wheelStage : Stage := stage wheelFrame wheelRows

def wheelGates : List AffineCertificate.Gate := (List.range 6).map fun i => (3*i,3*i+1,3*i+2,true)
def wheelMixed : Mixed := (wheelGates.map AffineCertificate.equation,wheelFrame)
def wheelRaw : CNF Nat := AffineScopedImage.reify wheelGates wheelFrame

private theorem separated_matching {live : List Tag} {rows : CNF Nat}
    (separate : ∀ t ∈ live,t.2 = singleton t.1)
    (ready : (ChoiceMatching.lists live rows.zipIdx).all (fun xs => !xs.isEmpty) = true) :
    Matchable (ChoiceMatching.lists live rows.zipIdx) := by
  let menus := ChoiceMatching.lists live rows.zipIdx
  have available (i : Fin menus.length) : ∃ c ∈ menus[i.val], True := by
    have has := List.all_eq_true.mp ready menus[i.val] (List.getElem_mem i.isLt)
    have ne : menus[i.val] ≠ [] := fun empty => by simp [empty] at has
    obtain ⟨c,present⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨c,present,trivial⟩
  classical
  let pick (i : Fin menus.length) := Classical.choose (available i)
  have present (i : Fin menus.length) := (Classical.choose_spec (available i)).1
  have owner (i : Fin menus.length) : (pick i).1 = 2*i.val+1 := by
    have here := present i
    change pick i ∈ (ChoiceMatching.lists live rows.zipIdx)[i.val] at here
    simp only [ChoiceMatching.lists,List.getElem_map,ChoiceMatching.rowColors] at here
    obtain ⟨t,found,same⟩ := List.mem_map.mp here
    obtain ⟨ht,inRow⟩ := List.mem_filter.mp found
    have belongs : t.1.1 = i.val := by simpa [List.getElem_zipIdx] using inRow
    rw [← same,separate t ht,singleton,belongs]
  refine ⟨pick,?_,present⟩
  intro i j equal
  have owners := (owner i).symm.trans ((congrArg Prod.fst equal).trans (owner j))
  exact Fin.ext (by omega)

private theorem wheel_tags_separate : ∀ t ∈ wheelStage.1.2, t.2 = singleton t.1 := by
  have yes : wheelStage.1.2.all (fun t => t.2 == singleton t.1) = true := by decide +kernel
  exact fun _ ht => beq_iff_eq.mp (List.all_eq_true.mp yes _ ht)

private def ready (r : Clause Nat) : Bool :=
  !BinaryAffine.blocked wheelFrame (pins r) &&
    (allowed (extend wheelStage.1 []) r).all (fun xs => !xs.isEmpty)

private theorem ready_passes {r : Clause Nat} (yes : ready r = true) :
    rejects (extend wheelStage.1 []) r = false := by
  have ⟨pin,menus⟩ := Bool.and_eq_true_iff.mp yes
  have openPins : BinaryAffine.blocked wheelFrame (pins r) = false := by simpa only [Bool.not_eq_true'] using pin
  have matchable : Matchable (allowed (extend wheelStage.1 []) r) :=
    separated_matching (fun t used => wheel_tags_separate t (List.mem_filter.mp used).1) menus
  have decided := (ChoiceMatching.decideMatch_exact _).mpr matchable
  change ((BinaryAffine.blocked (wheelFrame ++ []) (pins r)) ||
    !ChoiceMatching.decideMatch (allowed (extend wheelStage.1 []) r)) = false
  simp only [List.append_nil,openPins,decided,Bool.not_true,Bool.or_false]

theorem wheel_no_first_addition : tick wheelStage [] = [] := by
  have checked : wheelStage.2.all ready = true := by decide +kernel
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨inside,hit⟩ := List.mem_filter.mp hc
  have pass := ready_passes (List.all_eq_true.mp checked c inside)
  simp [pass] at hit

theorem wheel_fixed_empty : close wheelStage = [] := by
  unfold close run
  rw [Function.iterate_fixed wheel_no_first_addition]

theorem wheel_stage_survives : refutesStage wheelStage = false := by
  unfold refutesStage
  rw [wheel_fixed_empty]
  exact ready_passes (by decide +kernel)

theorem wheel_input_stage : stage (prepare wheelMixed).2.2 (demands (projected (prepare wheelMixed) [])) = wheelStage := by
  have table : (prepare wheelMixed).2.2 = wheelFrame := by apply beq_iff_eq.mp; decide +kernel
  have rows : demands (projected (prepare wheelMixed) []) = wheelRows := by apply beq_iff_eq.mp; decide +kernel
  rw [table,rows,wheelStage]

theorem wheel_mixed_survives : refutesWith (prepare wheelMixed) [] = false := by
  unfold refutesWith
  rw [wheel_input_stage,wheel_stage_survives]

private theorem alternate (center x y z : Fin 3) :
    x ≠ center → y ≠ center → z ≠ center → x ≠ y → y ≠ z → x = z := by
  fin_cases center <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private theorem colour_wheel_impossible (a : Nat → Bool) (base : wheelFrame.eval a = true)
    (demands : wheelRows.eval a = true) : False := by
  have live (i : Fin 6) : ∃ c : Fin 3,a (3*i.val+c.val) = true := by
    have row : wheelRow i.val ∈ wheelRows := List.mem_map_of_mem (List.mem_range.mpr i.isLt)
    obtain ⟨l,onRow,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp demands _ row)
    obtain ⟨n,inside,rfl⟩ := List.mem_map.mp onRow
    exact ⟨⟨n,List.mem_range.mp inside⟩,on⟩
  classical
  let colour (i : Fin 6) := Classical.choose (live i)
  have on (i : Fin 6) : a (3*i.val+(colour i).val) = true := Classical.choose_spec (live i)
  have different (i j : Fin 6) (ij : i.val < j.val) (linked : links i.val j.val = true) : colour i ≠ colour j := by
    intro same
    let x := 3*i.val+(colour i).val
    let y := 3*j.val+(colour j).val
    have hx : x ∈ names := List.mem_range.mpr (by dsimp [x]; omega)
    have hy : y ∈ names := List.mem_range.mpr (by dsimp [y]; omega)
    have ordered : x < y := by dsimp [x,y]; omega
    have rowX : x/3 = i.val := by dsimp [x]; omega
    have rowY : y/3 = j.val := by dsimp [y]; omega
    have colourX : x%3 = (colour i).val := by dsimp [x]; omega
    have colourY : y%3 = (colour j).val := by dsimp [y]; omega
    have clash : conflict x y = true := by simp [conflict,ordered,rowX,rowY,colourX,colourY,same,linked]
    have appears : edge x y ∈ wheelFrame :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,clash⟩)⟩
    have passes := (CNF.eval_eq_true_iff ..).mp base _ appears
    have xOn : a x = true := on i
    have yOn : a y = true := on j
    simp [edge,Clause.eval_cons,Literal.eval,xOn,yOn] at passes
  have spoke (i : Fin 6) (greater : 0 < i.val) : colour i ≠ colour 0 :=
    (different 0 i greater (by simp [links])).symm
  have oneThree := alternate (colour 0) (colour 1) (colour 2) (colour 3)
    (spoke 1 (by decide)) (spoke 2 (by decide)) (spoke 3 (by decide))
    (different 1 2 (by decide) (by decide)) (different 2 3 (by decide) (by decide))
  have threeFive := alternate (colour 0) (colour 3) (colour 4) (colour 5)
    (spoke 3 (by decide)) (spoke 4 (by decide)) (spoke 5 (by decide))
    (different 3 4 (by decide) (by decide)) (different 4 5 (by decide) (by decide))
  exact different 1 5 (by decide) (by decide) (oneThree.trans threeFive)

theorem wheel_mixed_unsatisfiable : ¬ Satisfiable wheelMixed := by
  rintro ⟨a,board,base⟩
  have demandsEq : demands wheelMixed.1 = wheelRows := by apply beq_iff_eq.mp; decide +kernel
  exact colour_wheel_impossible a base (demandsEq ▸ demand_sound _ board)

theorem wheel_raw_decodes : Raw.decode wheelRaw = wheelMixed := by
  apply beq_iff_eq.mp
  decide +kernel

theorem wheel_raw_width : ∀ c ∈ wheelRaw,c.length ≤ 3 := by
  have checked : wheelRaw.all (fun c => Decidable.decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp checked c hc)

theorem wheel_raw_unsatisfiable : ¬ wheelRaw.Satisfiable := by
  intro sat
  exact wheel_mixed_unsatisfiable (wheel_raw_decodes ▸ (Raw.decode_sat wheelRaw).mpr sat)

end CanonicalResidual.AffineHallDemands.PairFeedback.Barrier
