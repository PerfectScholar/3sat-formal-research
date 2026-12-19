import ResidualAffineObservationRankConservation

/-! Observation ranks add across the joint affine and clause components. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open TwoTerminal (Names localRows mem_local)

set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

def observationRank (q : Query) : Nat := rank q.1 q.2.distinctVars

private def reads (q : Query) (B : Names) : Names :=
  let p := Joint.packet q B
  cutBasis p.1 p.2.distinctVars

private theorem within {F : AffineRows.Equations} {ns : List Nat} :
    cutBasis F ns ⊆ ns :=
  fun _ h => List.mem_dedup.mp ((cutBasis_sublist F ns).subset h)

private theorem active_inside {q : Query} {B : Names} (listed : B ∈ Joint.groups q) :
    (Joint.packet q B).2.distinctVars ⊆ B := by
  intro v hv
  obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  obtain ⟨parent,l,hl,hb⟩ := mem_local.mp hr
  have seen : r ∈ localRows (Joint.scaffold q) B :=
    mem_local.mpr ⟨List.mem_append_left _ parent,l,hl,hb⟩
  exact ClosedComponentSqueeze.components_closed listed seen lit

private theorem active_parent {q : Query} {B : Names} :
    (Joint.packet q B).2.distinctVars ⊆ q.2.distinctVars := by
  intro v hv
  obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,s,lit⟩)

private theorem packet_holds {q : Query} {B : Names} {a : Assignment} (ha : q.1.Holds a) :
    (Joint.packet q B).1.Holds a := fun e he => ha e (List.mem_filter.mp he).1

private theorem group_reads_nodup (q : Query) (gs : List Names) (unique : gs.Nodup)
    (inside : gs ⊆ Joint.groups q) : (gs.flatMap (reads q)).Nodup := by
  induction gs with
  | nil => simp
  | cons G gs ih =>
    have ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨cutBasis_nodup ..,ih rest (fun _ h => inside (List.mem_cons_of_mem _ h)),?_⟩
    intro v hv u later sameName
    subst u
    obtain ⟨H,hH,inH⟩ := List.mem_flatMap.mp later
    have g := inside List.mem_cons_self
    have h := inside (List.mem_cons_of_mem _ hH)
    have equal := overlapping_components g h (active_inside g (within hv)) (active_inside h (within inH))
    exact fresh (equal ▸ hH)

private theorem glue_reads (q : Query) (live : XORSAT.Satisfiable q.1) (wanted : Assignment) :
    ∃ a, q.1.Holds a ∧ ∀ v ∈ (Joint.groups q).flatMap (reads q), a v = wanted v := by
  classical
  obtain ⟨base,on⟩ := live
  have get (B : Names) : ∃ a, (Joint.packet q B).1.Holds a ∧ ∀ v ∈ reads q B, a v = wanted v :=
    cutBasis_realizes ⟨base,packet_holds on⟩ _ wanted
  let w (B : Names) : Assignment := Classical.choose (get B)
  have localModel (B : Names) := Classical.choose_spec (get B)
  let group (v : Nat) : Names := if h : ∃ B ∈ Joint.groups q, v ∈ B then Classical.choose h else []
  let a : Assignment := fun v => w (group v) v
  have onGroup (B : Names) (listed : B ∈ Joint.groups q) (v : Nat) (inside : v ∈ B) :
      a v = w B v := by
    have found : ∃ C ∈ Joint.groups q, v ∈ C := ⟨B,listed,inside⟩
    have pick := Classical.choose_spec found
    have equal := overlapping_components pick.1 listed pick.2 inside
    simp only [a,group,dite_eq_left found,equal]
  refine ⟨a,?_,?_⟩
  · intro e he
    cases vals : e.vars with
    | nil =>
      have old := on e he
      simpa only [AffineEquation.Holds,vals,List.map_nil,List.sum_nil] using old
    | cons v vs =>
      have valsV : v ∈ e.vars := by rw [vals]; exact List.mem_cons_self
      have tagged : Joint.tag e.vars ∈ Joint.scaffold q :=
        List.mem_append_right _ (List.mem_map_of_mem he)
      have names : v ∈ (Joint.scaffold q).vars :=
        CNF.mem_vars.mpr ⟨_,tagged,true,List.mem_map_of_mem valsV⟩
      obtain ⟨B,hB,hv⟩ := Joint.groups_cover q names
      have board : e ∈ (Joint.packet q B).1 :=
        List.mem_filter.mpr ⟨he,List.any_eq_true.mpr ⟨v,valsV,List.contains_iff_mem.mpr hv⟩⟩
      have shares (u : Nat) (hu : u ∈ e.vars) : u ∈ B :=
        Joint.group_respects hB _ tagged v (by simpa [Joint.tag] using valsV)
          u (by simpa [Joint.tag] using hu) hv
      change ((e.vars.map a).sum : Bool) = e.rhs
      rw [List.map_congr_left (g := w B) (fun u hu => onGroup B hB u (shares u hu))]
      exact (localModel B).1 e board
  · intro v hv
    obtain ⟨B,hB,hvB⟩ := List.mem_flatMap.mp hv
    exact (onGroup B hB v (active_inside hB (within hvB))).trans ((localModel B).2 v hvB)

private theorem nullary_rank (q : Query) : observationRank (Joint.nullary q) = 0 := by
  have zero : (Joint.nullary q).2.distinctVars = [] := by
    by_contra nonempty
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    have isEmpty : r.isEmpty = true := (List.mem_filter.mp hr).2
    exact List.not_mem_nil (List.isEmpty_iff.mp isEmpty ▸ hl)
  have bound := cutBasis_bound (Joint.nullary q).1 (Joint.nullary q).2.distinctVars
  change (cutBasis (Joint.nullary q).1 (Joint.nullary q).2.distinctVars).length = 0
  rw [zero] at bound ⊢
  exact Nat.eq_zero_of_le_zero bound

/-- The independent packet ranks add exactly before any further clause deletion. -/
theorem split_rank (q : Query) (live : XORSAT.Satisfiable q.1) :
    ((Joint.split q).map observationRank).sum = observationRank q := by
  let bs := Joint.groups q
  have cover : bs.flatMap (reads q) ⊆ q.2.distinctVars := by
    intro v hv
    obtain ⟨B,_,used⟩ := List.mem_flatMap.mp hv
    exact active_parent (within used)
  have nodup := group_reads_nodup q bs (ClosedComponentSqueeze.components_count (Joint.scaffold q)).1
    (List.Subset.refl _)
  have low := free_length_le_rank nodup cover (glue_reads q live)
  have high := cutBasis_minimal live q.2.distinctVars (bs.flatMap (reads q)) (by
    intro a b aOn bOn agree v hv
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    have scaffold : v ∈ (Joint.scaffold q).vars :=
      CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,s,lit⟩
    obtain ⟨B,hB,vin⟩ := Joint.groups_cover q scaffold
    have localRow : r ∈ (Joint.packet q B).2 := mem_local.mpr ⟨hr,(v,s),lit,vin⟩
    have localName := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,localRow,s,lit⟩)
    exact cutBasis_determines (packet_holds aOn) (packet_holds bOn)
      (fun _ h => agree _ (List.mem_flatMap.mpr ⟨B,hB,h⟩)) v localName)
  have count : (bs.flatMap (reads q)).length = ((Joint.split q).map observationRank).sum := by
    simp only [Joint.split,List.map_cons,List.sum_cons,nullary_rank,Nat.zero_add,List.length_flatMap,
      List.map_map,Function.comp_def]
    rfl
  exact count.symm.trans (Nat.le_antisymm low high)

private theorem tidy_scope (q : Query) : (Components.tidy q).2.distinctVars ⊆ q.2.distinctVars := by
  intro v hv
  obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  have used : r ∈ Components.liveBody q := (List.mem_filter.mp hr).1
  obtain ⟨original,inQ,rfl⟩ := List.mem_map.mp used
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨original,inQ,s,(List.mem_filter.mp lit).1⟩)

private theorem project_disjoint {q : Query} {v : Nat} (hv : v ∈ q.2.distinctVars) :
    v ∉ outsideNames q.1 q.2.distinctVars := by simp [outsideNames,hv]

/-- Cleanup and existential projection do not create observed degrees of freedom. -/
theorem pieces_rank_le (q : Query) (live : XORSAT.Satisfiable q.1) :
    ((Components.pieces q).map observationRank).sum ≤ observationRank q := by
  let prepared := Joint.normalized (observed (Components.tidy q))
  have base : XORSAT.Satisfiable prepared.1 := by
    obtain ⟨a,ha⟩ := live
    apply Exists.intro a
    apply (Readout.board_exact _ _).mpr
    exact (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,ha⟩
  have lift (wanted : Assignment) : ∃ a, q.1.Holds a ∧
      ∀ v ∈ cutBasis prepared.1 prepared.2.distinctVars, a v = wanted v := by
    obtain ⟨a,ha,agree⟩ := cutBasis_realizes base prepared.2.distinctVars wanted
    have read := (Readout.board_exact _ _).mp ha
    obtain ⟨b,seen,whole⟩ := (AffineRows.project_exact ..).mp read
    exact ⟨b,whole,fun v hv => (seen v (project_disjoint (within hv))).trans (agree v hv)⟩
  have count := free_length_le_rank (cutBasis_nodup prepared.1 prepared.2.distinctVars)
    (fun _ hv => tidy_scope q (within hv)) lift
  exact (split_rank prepared base).le.trans count

/-- Every feasible cut phase has a total packet rank bounded by the ambient rank less the cut rank. -/
theorem phase_pieces_rank {q : Query} (live : XORSAT.Satisfiable q.1)
    {cut : List Nat} (inside : cut ⊆ q.2.distinctVars) {word : List Bool}
    (width : word.length = rank q.1 cut) :
    rank q.1 cut + ((Components.pieces (condition q (cutBasis q.1 cut) word)).map observationRank).sum ≤
      observationRank q := by
  let phased := condition q (cutBasis q.1 cut) word
  have active : XORSAT.Satisfiable phased.1 := phase_realizes (q := q) live cut width
  have mass := pieces_rank_le phased active
  have exactRank : rank q.1 cut + observationRank phased = observationRank q :=
    rank_phase_add (q := q) live inside width
  exact (Nat.add_le_add_left mass (rank q.1 cut)).trans exactRank.le

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned