import ResidualInterfaceUnitCorners
import ResidualInterfaceRename
import ResidualInterfaceSchedule

/-! The signed generator is executable and uses the ordinary phase certificate. -/
namespace CanonicalResidual.InterfaceUnits

open Finset Cslib Cslib.Complexity Cslib.Logic.PL Phase PropagationRepair CoverageJoin

def marks (f : Key) : Row := extend f (SignedPlan.plan f)

theorem marks_vars (f : Key) : Obligation.names (marks f) ⊆ vars f := extend_vars (InterfaceSplit.plan_vars f)

def decideWithUnits := InterfaceSplit.decideWith marks

theorem decideWithUnits_correct (k cap : Nat) (f : CNF Nat) : decideWithUnits k cap f = true ↔ f ∈ ThreeSAT :=
  InterfaceSplit.decideWith_correct marks_vars k cap f

theorem root_scans (cap : Nat) (f : Key) :
    InterfaceSplit.scansWith marks cap (vars f).card f ≤ 2*(vars f).card^2*((vars f).card+1) :=
  InterfaceSplit.root_scansWith marks_vars cap f

private theorem restrict_unchanged {base g : Key} {plan : Row} (sub : base ⊆ g)
    (covered : ∀ r ∈ g, r ∈ base ∨ ¬ Disjoint r plan) : restrictPlan g plan = restrictPlan base plan := by
  ext r
  constructor
  · intro seen
    obtain ⟨c,hc,apart,rfl⟩ := mem_restrictPlan.mp seen
    exact mem_restrictPlan.mpr ⟨c,(covered c hc).resolve_right (not_not_intro apart),apart,rfl⟩
  · intro seen
    obtain ⟨c,hc,apart,rfl⟩ := mem_restrictPlan.mp seen
    exact mem_restrictPlan.mpr ⟨c,sub hc,apart,rfl⟩

private theorem plan_unchanged {base g : Key} (sub : base ⊆ g) (same : vars g = vars base)
    (extras : ∀ r ∈ g, r ∈ base ∨ ∀ l ∈ r, l.2 = false) : SignedPlan.plan g = SignedPlan.plan base := by
  have bus (a b v : Nat) (s : Bool) : busRow a b v s ∈ g ↔ busRow a b v s ∈ base := by
    constructor
    · intro used
      exact (extras _ used).resolve_right (fun neg => (by decide : true ≠ false) (neg (a,true) (by simp [busRow])))
    · exact fun known => sub known
  have edges (s : Bool) : SignedPlan.edges g s = SignedPlan.edges base s := by
    ext e
    simp only [SignedPlan.edge_spec,SignedBroadcast,same,bus]
  simp only [SignedPlan.plan,edges]

theorem certified_side (f g : Key) (e : Nat ↪ Nat) (width : ∀ row ∈ f, 1 < row.card)
    (sub : rename e (SplitSigns.split f) ⊆ g) (same : vars g = vars (rename e (SplitSigns.split f)))
    (extras : ∀ row ∈ g, row ∈ rename e (SplitSigns.split f) ∨
      (∀ l ∈ row, l.2 = false) ∧ ¬ Disjoint row (fullPhase.map (litMap e))) :
    marks g = fullPhase.map (litMap e) ∧
      ∃ out, Phase.check 8 g (marks g) = some out ∧ out ⊆ rename e (Grids.sourceRows f) := by
  let base := SplitSigns.split f
  let p := SplitSigns.phase.map (litMap e)
  let q := fullPhase.map (litMap e)
  have init : SignedPlan.plan g = p := by
    change SignedPlan.plan g = SplitSigns.phase.map (litMap e)
    rw [plan_unchanged sub same (fun r used => (extras r used).imp_right And.left),
      InterfaceSplit.plan_rename,SplitSigns.plan_split]
  have post : restrictPlan g q = rename e (restrictPlan base fullPhase) :=
    (restrict_unchanged sub (fun r used => (extras r used).imp_right And.right)).trans
      (InterfaceSplit.restrict_rename _ _ _)
  have consistent : ¬ Tautological q := fun h => full_consistent ((tautological_map _ _).mp h)
  have wide : ∀ row ∈ restrictPlan g q, 1 < row.card := by
    rw [post]
    intro row used
    obtain ⟨r,hr,rfl⟩ := mem_rename.mp used
    simpa only [Finset.card_map] using full_restrict_wide f width r hr
  have extended : marks g = q := by
    unfold marks
    rw [init]
    apply Finset.Subset.antisymm (ForwardKnowledge.close_least _ (closed_of_no_units consistent wide)
      (Finset.map_subset_map.mpr full_phase_includes))
    intro l used
    obtain ⟨l,small,rfl⟩ := Finset.mem_map.mp used
    rcases Finset.mem_union.mp small with seeded | negative
    · exact close_contains _ _ (Finset.mem_map.mpr ⟨l,seeded,rfl⟩)
    · obtain ⟨r,known,lit,others⟩ := negative_sources l negative
      have mappedRow : r.map (litMap e) ∈ g := sub (mem_rename.mpr ⟨r,corners_subset f known,rfl⟩)
      apply derive mappedRow (Finset.mem_map.mpr ⟨l,lit,rfl⟩)
      intro w present different
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp present
      have old := others v hv (fun eq => different (congrArg (litMap e) eq))
      exact close_contains _ _ (Finset.mem_map.mpr ⟨opposite v,old,rfl⟩)
  let result := Phase.candidate 8 g q
  have toSource : result ⊆ rename e (Grids.sourceRows f) := by
    have smaller : result ⊆ rename e (Phase.candidate 8 base fullPhase) := by
      unfold result Phase.candidate
      rw [post]
      exact InterfaceSplit.compact_rename_subset 8 e _
    intro row used
    obtain ⟨r,hr,rfl⟩ := mem_rename.mp (smaller used)
    exact mem_rename.mpr ⟨r,full_candidate_subset f hr,rfl⟩
  have covers : Covers result g := by
    intro row used
    obtain ⟨r,hr,rfl⟩ := mem_rename.mp (toSource used)
    exact ⟨_,sub (mem_rename.mpr ⟨r,SplitSigns.source_included f hr,rfl⟩),Finset.Subset.refl _⟩
  have zero : 0 ∈ vars base := by
    rw [SplitSigns.same_names]
    exact Separator.range_in_base f (by decide)
  have seed : e 0 ∈ vars g := by rw [same,vars_rename]; exact Finset.mem_map.mpr ⟨0,zero,rfl⟩
  have active : e 0 ∈ Obligation.names q := by
    rw [SplitSigns.names_map,full_names]
    exact Finset.mem_map.mpr ⟨0,by decide,rfl⟩
  have shrink : (vars result).card < (vars g).card := by
    have used : vars result ⊆ (vars g).erase (e 0) := by
      intro v hv
      have src := (Phase.vars_restrictPlan g q)
        ((BatchSeparators.active_mono (Separator.compact_subset 8 (restrictPlan g q))) hv)
      obtain ⟨before,away⟩ := Finset.mem_sdiff.mp src
      exact Finset.mem_erase.mpr ⟨fun eq => away (eq.symm ▸ active),before⟩
    exact (Finset.card_le_card used).trans_lt (Finset.card_erase_lt_of_mem seed)
  refine ⟨extended,result,?_,toSource⟩
  rw [extended]
  change (if ¬ Tautological q ∧ Covers result g ∧ (vars result).card < (vars g).card
    then some result else none) = some result
  exact ite_eq_left ⟨consistent,covers,shrink⟩

end CanonicalResidual.InterfaceUnits

#print axioms CanonicalResidual.InterfaceUnits.certified_side
#print axioms CanonicalResidual.InterfaceUnits.decideWithUnits_correct
