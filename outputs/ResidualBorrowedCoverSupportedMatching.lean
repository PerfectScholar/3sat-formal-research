import ResidualBorrowedCoverRepairHardnessNative
import ResidualPhaseChoiceMatchingRelaxationNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport CanonicalResidual.ProjectionWidth
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open scoped List

set_option maxRecDepth 19000
set_option maxHeartbeats 1200000

abbrev Endpoints := Clause' × Clause'
abbrev Pins := Endpoints × Endpoints

def leftKey (j : Job) : Clause' := j.2.1

def rightKey (j : Job) : Clause' := j.2.2

structure Full (left : List Clause') (catalogue selected : List Job) : Prop where
  available : selected ⊆ catalogue
  leftUnique : (selected.map leftKey).Nodup
  rightUnique : (selected.map rightKey).Nodup
  count : selected.length = left.length

def InScope (left : List Clause') (catalogue : List Job) : Prop :=
  ∀ j ∈ catalogue,leftKey j ∈ left

def honors (p : Endpoints) (j : Job) : Bool :=
  leftKey j != p.1 || rightKey j == p.2

def pin (catalogue : List Job) (p : Pins) : List Job :=
  catalogue.filter fun j => honors p.1 j && honors p.2 j

def maximum (catalogue : List Job) : List Job := Matching.pick (Matching.board catalogue)

def reaches (n : Nat) (catalogue : List Job) : Bool := (maximum catalogue).length == n

def coSupports (n : Nat) (catalogue : List Job) (p : Pins) : Bool :=
  reaches n (pin catalogue p)

theorem maximum_available {js : List Job} : maximum js ⊆ js := by
  intro j hj
  obtain ⟨e,_,picked⟩ := List.mem_filterMap.mp hj
  exact (Matching.read_fields picked).1

theorem maximum_left (js : List Job) : ((maximum js).map leftKey).Nodup :=
  (List.nodup_map_iff_inj_on (Matching.pick_nodup js)).mpr
    (fun _ ha _ hb h => Matching.separated ha hb (Or.inl h))

theorem maximum_right (js : List Job) : ((maximum js).map rightKey).Nodup :=
  (List.nodup_map_iff_inj_on (Matching.pick_nodup js)).mpr
    (fun _ ha _ hb h => Matching.separated ha hb (Or.inr h))

private theorem maximum_bound {left : List Clause'} {js : List Job} (scope : InScope left js) :
    (maximum js).length ≤ left.length := by
  have count := (maximum_left js).length_le_of_subset (l₂ := left) (by
    intro k hit
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
    exact scope j (maximum_available hj))
  simpa only [List.length_map] using count

theorem reaches_exact {left : List Clause'} {js : List Job} (scope : InScope left js) :
    reaches left.length js = true ↔ ∃ ps, Full left js ps := by
  constructor
  · intro found
    exact ⟨maximum js,maximum_available,maximum_left js,maximum_right js,beq_iff_eq.mp found⟩
  · rintro ⟨ps,found⟩
    have enough := Matching.pick_maximum found.available found.leftUnique found.rightUnique
    exact beq_iff_eq.mpr (Nat.le_antisymm (maximum_bound scope) (by simpa only [found.count,maximum] using enough))

theorem full_uses_row {left : List Clause'} {js ps : List Job} (unique : left.Nodup) (scope : InScope left js)
    (found : Full left js ps) {k : Clause'} (live : k ∈ left) : ∃ j ∈ ps, leftKey j = k := by
  have within : (ps.map leftKey).toFinset ⊆ left.toFinset := by
    intro r used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
    exact List.mem_toFinset.mpr (scope j (found.available hj))
  have sameCount : (ps.map leftKey).toFinset.card = left.toFinset.card := by
    simpa only [List.toFinset_card_of_nodup found.leftUnique,List.toFinset_card_of_nodup unique,List.length_map] using found.count
  have exactRows := Finset.eq_of_subset_of_card_le within sameCount.ge
  exact List.mem_map.mp (List.mem_toFinset.mp (exactRows.symm ▸ List.mem_toFinset.mpr live))

private theorem can_pin_of_full {left : List Clause'} {js ps : List Job} (scope : InScope left js)
    (found : Full left js ps) {a b : Job} (ha : a ∈ ps) (hb : b ∈ ps) :
    coSupports left.length js (a.2,b.2) = true := by
  have pinned : Full left (pin js (a.2,b.2)) ps := by
    refine ⟨?_,found.leftUnique,found.rightUnique,found.count⟩
    intro j hj
    have obey (k : Job) (hk : k ∈ ps) : honors k.2 j = true := by
      by_cases same : leftKey j = leftKey k
      · have eq := List.inj_on_of_nodup_map found.leftUnique hj hk same
        subst k
        simp [honors,rightKey]
      · exact Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr same))
    exact List.mem_filter.mpr ⟨found.available hj,Bool.and_eq_true_iff.mpr ⟨obey a ha,obey b hb⟩⟩
  exact (reaches_exact (fun j hj => scope j (List.mem_filter.mp hj).1)).mpr ⟨ps,pinned⟩

private def substitute (a b j : Job) : Job :=
  if leftKey j = leftKey a then a else if leftKey j = leftKey b then b else j

private theorem full_with_pins {left : List Clause'} {js : List Job} (unique : left.Nodup)
    (scope : InScope left js) {a b : Job} (ha : a ∈ js) (hb : b ∈ js)
    (apart : leftKey a ≠ leftKey b) (possible : coSupports left.length js (a.2,b.2) = true) :
    ∃ ps, Full left js ps ∧ a ∈ ps ∧ b ∈ ps := by
  have newScope : InScope left (pin js (a.2,b.2)) := fun j hj => scope j (List.mem_filter.mp hj).1
  obtain ⟨ps,found⟩ := (reaches_exact newScope).mp possible
  let out := ps.map (substitute a b)
  have stable (j : Job) (hj : j ∈ ps) : (substitute a b j).2 = j.2 := by
    have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp (found.available hj)).2
    by_cases aa : leftKey j = leftKey a
    · have eq : j.2.1 = a.2.1 := aa
      have right : rightKey j = rightKey a := by simpa [honors,leftKey,rightKey,eq] using h.1
      exact by rw [substitute,ite_eq_left aa]; exact Prod.ext aa.symm right.symm
    · by_cases bb : leftKey j = leftKey b
      · have eq : j.2.1 = b.2.1 := bb
        have right : rightKey j = rightKey b := by simpa [honors,leftKey,rightKey,eq] using h.2
        exact by rw [substitute,ite_eq_right aa,ite_eq_left bb]; exact Prod.ext bb.symm right.symm
      · simp [substitute,aa,bb]
  have leftEq : out.map leftKey = ps.map leftKey := by
    simp only [out,List.map_map]
    exact List.map_congr_left (fun j hj => congrArg Prod.fst (stable j hj))
  have rightEq : out.map rightKey = ps.map rightKey := by
    simp only [out,List.map_map]
    exact List.map_congr_left (fun j hj => congrArg Prod.snd (stable j hj))
  have available : out ⊆ js := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    unfold substitute
    split
    · exact ha
    split
    · exact hb
    · exact (List.mem_filter.mp (found.available hp)).1
  refine ⟨out,⟨available,leftEq.symm ▸ found.leftUnique,rightEq.symm ▸ found.rightUnique,?_⟩,?_,?_⟩
  · simpa only [out,List.length_map] using found.count
  · obtain ⟨j,hj,same⟩ := full_uses_row unique newScope found (scope a ha)
    exact List.mem_map.mpr ⟨j,hj,by simp [substitute,same]⟩
  · obtain ⟨j,hj,same⟩ := full_uses_row unique newScope found (scope b hb)
    exact List.mem_map.mpr ⟨j,hj,by simp [substitute,same,apart.symm]⟩

theorem co_supports_exact {left : List Clause'} {js : List Job} (unique : left.Nodup)
    (scope : InScope left js) {a b : Job} (ha : a ∈ js) (hb : b ∈ js)
    (apart : leftKey a ≠ leftKey b) :
    coSupports left.length js (a.2,b.2) = true ↔ ∃ ps, Full left js ps ∧ a ∈ ps ∧ b ∈ ps :=
  ⟨full_with_pins unique scope ha hb apart,fun ⟨_,p,inA,inB⟩ => can_pin_of_full scope p inA inB⟩

def forbiddenPins (table : Rows) (catalogue : List Job) : List Pins :=
  (catalogue.flatMap fun a =>
    (catalogue.filter fun b => ((leftKey a != leftKey b) && (rightKey a != rightKey b)) && clash table a.1 b.1).map
      (fun b => (a.2,b.2))).dedup

def certified (table : Rows) (n : Nat) (catalogue : List Job) : Bool :=
  (forbiddenPins table catalogue).all fun p => !coSupports n catalogue p

def Safe (table : Rows) (selected : List Job) : Prop :=
  ∀ a ∈ selected,∀ b ∈ selected,leftKey a ≠ leftKey b → clash table a.1 b.1 = false

private theorem forbidden_pins_iff {table : Rows} {js : List Job} {p : Pins} :
    p ∈ forbiddenPins table js ↔ ∃ a ∈ js, ∃ b ∈ js, leftKey a ≠ leftKey b ∧ rightKey a ≠ rightKey b ∧
      clash table a.1 b.1 = true ∧ p = (a.2,b.2) := by
  simp only [forbiddenPins,List.mem_dedup,List.mem_flatMap,List.mem_map,List.mem_filter,
    Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨a,ha,b,⟨hb,⟨apart,distinct⟩,ban⟩,rfl⟩
    exact ⟨a,ha,b,hb,apart,distinct,ban,rfl⟩
  · rintro ⟨a,ha,b,hb,apart,distinct,ban,rfl⟩
    exact ⟨a,ha,b,⟨hb,⟨apart,distinct⟩,ban⟩,rfl⟩

theorem certified_exact {table : Rows} {left : List Clause'} {js : List Job}
    (unique : left.Nodup) (scope : InScope left js) :
    certified table left.length js = true ↔ ∀ ps, Full left js ps → Safe table ps := by
  constructor
  · intro yes ps full a ha b hb apart
    apply Bool.eq_false_of_not_eq_true
    intro clash
    have diff : rightKey a ≠ rightKey b := by
      intro same
      exact apart (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique ha hb same))
    have member := forbidden_pins_iff.mpr ⟨a,full.available ha,b,full.available hb,apart,diff,clash,rfl⟩
    have failed := List.all_eq_true.mp yes (a.2,b.2) member
    rw [can_pin_of_full scope full ha hb] at failed
    contradiction
  · intro yes
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨a,ha,b,hb,apart,_,ban,rfl⟩ := forbidden_pins_iff.mp hp
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro supported
    obtain ⟨ps,full,inA,inB⟩ := full_with_pins unique scope ha hb apart supported
    exact Bool.false_ne_true ((yes ps full a inA b inB apart).symm.trans ban)

theorem pin_queries_bound (table : Rows) (jobs : List Job) :
    (forbiddenPins table jobs).length ≤ jobs.length * jobs.length := by
  have part (xs : List Job) :
      (xs.flatMap (fun a => (jobs.filter (fun b => ((leftKey a != leftKey b) && (rightKey a != rightKey b)) && clash table a.1 b.1)).map
        (fun b => (a.2,b.2)))).length ≤ xs.length * jobs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add (List.filter_sublist.length_le) ih |>.trans (by rw [Nat.add_comm])
  exact (List.dedup_sublist _).length_le.trans (part jobs)

#print axioms reaches_exact
#print axioms co_supports_exact
#print axioms certified_exact
#print axioms pin_queries_bound

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching
