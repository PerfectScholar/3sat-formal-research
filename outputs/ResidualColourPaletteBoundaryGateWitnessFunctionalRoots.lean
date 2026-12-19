import ResidualColourPaletteBoundaryGateWitnessFunctionalReach

/-! Retaining one row per source class gives a minimum cover for the
certified preorder. The index chooses a canonical representative. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 1850000

abbrev Relation := Row → Row → Bool

def strict (r : Relation) (u v : Row) : Bool :=
  r u v && (!r v u || Decidable.decide (u.2 < v.2))

def minimal (r : Relation) (rs : List Row) : List Row :=
  rs.filter fun v => !(rs.any fun u => strict r u v)

def CoversBy (r : Relation) (all ds : List Row) : Prop :=
  ∀ v ∈ all, ∃ u ∈ ds,r u v = true

theorem strict_exact {r : Relation} {u v : Row} :
    strict r u v = true ↔ r u v = true ∧ (r v u = false ∨ u.2 < v.2) := by
  simp only [strict,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]

theorem strict_irrefl (r : Relation) (v : Row) : strict r v v ≠ true := by
  intro yes
  rcases strict_exact.mp yes with ⟨reach,back | early⟩
  · rw [reach] at back; contradiction
  · exact (Nat.lt_irrefl _) early

theorem strict_trans {r : Relation}
    (transitive : ∀ {u v w},r u v = true → r v w = true → r u w = true)
    {u v w : Row} (left : strict r u v = true) (right : strict r v w = true) :
    strict r u w = true := by
  obtain ⟨uv,leftExtra⟩ := strict_exact.mp left
  obtain ⟨vw,rightExtra⟩ := strict_exact.mp right
  refine strict_exact.mpr ⟨transitive uv vw,?_⟩
  by_cases back : r w u = true
  · right
    have vu := transitive vw back
    have wv := transitive back uv
    have a : u.2 < v.2 := leftExtra.resolve_left (by rw [vu]; decide)
    have b : v.2 < w.2 := rightExtra.resolve_left (by rw [wv]; decide)
    exact a.trans b
  · exact .inl (Bool.eq_false_iff.mpr back)

theorem minimal_exact {r : Relation} {rs : List Row} {v : Row} :
    v ∈ minimal r rs ↔ v ∈ rs ∧ ∀ u ∈ rs, strict r u v ≠ true := by
  simp only [minimal,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨used,no⟩
    exact ⟨used,fun u hu hit => no (List.any_eq_true.mpr ⟨u,hu,hit⟩)⟩
  · rintro ⟨used,no⟩
    refine ⟨used,fun hit => ?_⟩
    obtain ⟨u,hu,edge⟩ := List.any_eq_true.mp hit
    exact no u hu edge

private theorem predecessors_lt (all : List Row) {r : Relation}
    (transitive : ∀ {u v w},r u v = true → r v w = true → r u w = true) {u v : Row}
    (hu : u ∈ all) (edge : strict r u v = true) :
    (all.toFinset.filter fun w => strict r w u = true).card <
      (all.toFinset.filter fun w => strict r w v = true).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro w hw
    obtain ⟨wa,wu⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨wa,strict_trans @transitive wu edge⟩
  · intro same
    have belongs : u ∈ all.toFinset.filter (fun w => strict r w v = true) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,edge⟩
    rw [← same] at belongs
    exact strict_irrefl _ u (Finset.mem_filter.mp belongs).2

theorem minimal_covers (all : List Row) {r : Relation} (refl : ∀ v,r v v = true)
    (transitive : ∀ {u v w},r u v = true → r v w = true → r u w = true) :
    CoversBy r all (minimal r all) := by
  classical
  intro v hv
  let ancestors := all.toFinset.filter fun w => r w v = true
  let depth (u : Row) := (all.toFinset.filter fun w => strict r w u = true).card
  have there : v ∈ ancestors := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,refl v⟩
  obtain ⟨u,hu,min⟩ := Finset.exists_min_image ancestors depth ⟨v,there⟩
  obtain ⟨listed,hit⟩ := Finset.mem_filter.mp hu
  refine ⟨u,minimal_exact.mpr ⟨List.mem_toFinset.mp listed,?_⟩,hit⟩
  intro w hw precedes_
  have alternative : w ∈ ancestors := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hw,transitive (strict_exact.mp precedes_).1 hit⟩
  exact (Nat.not_le_of_lt (predecessors_lt all @transitive hw precedes_)) (min w alternative)

theorem minimal_subset (r : Relation) (all : List Row) : minimal r all ⊆ all :=
  fun _ h => (minimal_exact.mp h).1

private theorem covered_root_reaches_back {r : Relation} {all : List Row} {u v : Row} (hu : u ∈ all)
    (hv : v ∈ minimal r all) (forward : r u v = true) : r v u = true := by
  by_contra missing
  exact (minimal_exact.mp hv).2 u hu (strict_exact.mpr ⟨forward,.inl (Bool.eq_false_iff.mpr missing)⟩)

theorem minimal_class_unique {r : Relation} {rs : CNF Nat} {u v : Row}
    (hu : u ∈ minimal r rs.zipIdx) (hv : v ∈ minimal r rs.zipIdx) (forward : r u v = true) : u = v := by
  have back := covered_root_reaches_back (minimal_subset r _ hu) hv forward
  have notSmall : ¬ u.2 < v.2 := fun small => (minimal_exact.mp hv).2 u (minimal_subset r _ hu)
    (strict_exact.mpr ⟨forward,.inr small⟩)
  have notLarge : ¬ v.2 < u.2 := fun large => (minimal_exact.mp hu).2 v (minimal_subset r _ hv)
    (strict_exact.mpr ⟨back,.inr large⟩)
  have eq : u.2 = v.2 := by omega
  have lu := List.mem_zipIdx_iff_getElem?.mp (minimal_subset r _ hu)
  have lv := List.mem_zipIdx_iff_getElem?.mp (minimal_subset r _ hv)
  rw [eq] at lu
  exact Prod.ext (Option.some.inj (lu.symm.trans lv)) eq

theorem minimal_minimum {r : Relation}
    (transitive : ∀ {u v w},r u v = true → r v w = true → r u w = true)
    {rs : CNF Nat} {ds : List Row} (subset : ds ⊆ rs.zipIdx)
    (cover : CoversBy r rs.zipIdx ds) : (minimal r rs.zipIdx).length ≤ ds.length := by
  classical
  let rootsSet := (minimal r rs.zipIdx).toFinset
  let supplied := ds.toFinset
  have hit (v : ↥rootsSet) := cover v.1 (minimal_subset r _ (List.mem_toFinset.mp v.2))
  let representative (v : ↥rootsSet) : ↥supplied :=
    ⟨(hit v).choose,List.mem_toFinset.mpr (hit v).choose_spec.1⟩
  have reachesRoot (v : ↥rootsSet) : r (representative v).1 v.1 = true := (hit v).choose_spec.2
  have injective : Function.Injective representative := by
    intro u v equal
    apply Subtype.ext
    have fromU := covered_root_reaches_back (subset (List.mem_toFinset.mp (representative u).2))
      (List.mem_toFinset.mp u.2) (reachesRoot u)
    have fromV := reachesRoot v
    have same : (representative u).1 = (representative v).1 := congrArg Subtype.val equal
    rw [← same] at fromV
    exact minimal_class_unique (List.mem_toFinset.mp u.2) (List.mem_toFinset.mp v.2) (transitive fromU fromV)
  have size : rootsSet.card ≤ supplied.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective representative injective
  have nodup : (minimal r rs.zipIdx).Nodup := (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd rs)).filter _
  have lhs : rootsSet.card = (minimal r rs.zipIdx).length := List.toFinset_card_of_nodup nodup
  rw [← lhs]
  exact size.trans (List.toFinset_card_le ds)

def reaches (o : Oracle) (u v : Row) : Bool := precedes o (u.2,true) (v.2,true)

def before (p : Oracle × Row × Row) : Bool := strict (reaches p.1) p.2.1 p.2.2

def roots (p : List Row × Oracle) : List Row := minimal (reaches p.2) p.1

def reachTable (s : Scope) : Oracle := build (topology (arcs (s.1,s.2.zipIdx)))

def required (s : Scope) : List Row := roots (s.2.zipIdx,reachTable s)

def Covers (o : Oracle) (all ds : List Row) : Prop := CoversBy (reaches o) all ds

theorem reaches_refl (es : List Arc) (v : Row) : reaches (build (topology es)) v v = true :=
  (BinaryClauseMinimum.table_exact (topology_binary es) _ _).mpr (fun _ _ h => h)

theorem reaches_trans {es : List Arc} {u v w : Row}
    (left : reaches (build (topology es)) u v = true) (right : reaches (build (topology es)) v w = true) :
    reaches (build (topology es)) u w = true :=
  (BinaryClauseMinimum.table_exact (topology_binary es) _ _).mpr
    (BinaryClauseMinimum.entails_trans
      ((BinaryClauseMinimum.table_exact (topology_binary es) _ _).mp left)
      ((BinaryClauseMinimum.table_exact (topology_binary es) _ _).mp right))

theorem before_exact {o : Oracle} {u v : Row} :
    before (o,u,v) = true ↔ reaches o u v = true ∧ (reaches o v u = false ∨ u.2 < v.2) :=
  strict_exact

theorem before_irrefl (o : Oracle) (v : Row) : before (o,v,v) ≠ true :=
  strict_irrefl (reaches o) v

theorem before_trans {es : List Arc} {u v w : Row}
    (left : before (build (topology es),u,v) = true) (right : before (build (topology es),v,w) = true) :
    before (build (topology es),u,w) = true :=
  strict_trans (r := reaches (build (topology es))) (fun h k => reaches_trans h k) left right

theorem roots_exact {p : List Row × Oracle} {v : Row} :
    v ∈ roots p ↔ v ∈ p.1 ∧ ∀ u ∈ p.1, before (p.2,u,v) ≠ true :=
  minimal_exact

theorem roots_cover (all : List Row) (es : List Arc) :
    Covers (build (topology es)) all (roots (all,build (topology es))) :=
  minimal_covers all (reaches_refl es) (fun h k => reaches_trans h k)

theorem required_cover (s : Scope) : Covers (reachTable s) s.2.zipIdx (required s) :=
  roots_cover s.2.zipIdx (arcs (s.1,s.2.zipIdx))

theorem required_subset (s : Scope) : required s ⊆ s.2.zipIdx :=
  minimal_subset (reaches (reachTable s)) _

theorem required_nodup (s : Scope) : (required s).Nodup :=
  (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd s.2)).filter _

theorem required_class_unique {s : Scope} {u v : Row} (hu : u ∈ required s) (hv : v ∈ required s)
    (forward : reaches (reachTable s) u v = true) : u = v :=
  minimal_class_unique hu hv forward

theorem required_minimum {s : Scope} {ds : List Row} (subset : ds ⊆ s.2.zipIdx)
    (cover : Covers (reachTable s) s.2.zipIdx ds) : (required s).length ≤ ds.length := by
  change (minimal (reaches (reachTable s)) s.2.zipIdx).length ≤ ds.length
  exact minimal_minimum (r := reaches (reachTable s)) (rs := s.2) (fun h k => reaches_trans h k) subset cover

def emit (p : Seed × List Arc) : CNF Nat :=
  compiled p ++ (roots (p.1.2,build (topology p.2))).map fun u => u.1.map WitnessBinary.offer

def fold (s : Scope) : CNF Nat :=
  let seed : Seed := (s.1,s.2.zipIdx)
  emit (seed,arcs seed)

theorem fold_exact (s : Scope) : (fold s).Satisfiable ↔ WitnessSplit.Covered s.1 s.2 :=
  demands_exact (required_subset s) (required_cover s)

theorem fold_width {s : Scope} (width : ∀ r ∈ s.2,r.length ≤ 3) : ∀ r ∈ fold s,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with binary | selected
  · exact (compiled_binary _ r binary).trans (by decide)
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp selected
    rw [List.length_map]
    exact width u.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (required_subset s hu)))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots
