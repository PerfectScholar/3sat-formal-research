import ResidualWidePairCentralClauseCofactor
import ResidualWidePairSingletonStallPadding

/-! The unit in a two-pin cofactor supplies the third literal of a common
source clause. Duplicate copies of that unit all give one restriction. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open ImplicationCover (base)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Lit)
open LinearTwoPinMinimum (withoutNames without_support restrict_view support_length_of_residual)
open PooledUnits.QuietFrame (Layout)
open PooledUnits.TriangleFree (NoTriangle)

set_option maxHeartbeats 2300000

theorem sourceUnit_iff {g : CNF Nat} {w : Lit} : w ∈ sourceUnits g ↔ [w] ∈ g := by
  constructor
  · intro seen
    obtain ⟨r,used,eq⟩ := List.mem_map.mp seen
    obtain ⟨listed,len⟩ := List.mem_filter.mp used
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp len)
    change x = w at eq
    exact eq ▸ listed
  · intro present
    exact List.mem_map.mpr ⟨[w],List.mem_filter.mpr ⟨present,rfl⟩,rfl⟩

private theorem unit_in_frame {g : CNF Nat} {w : Lit} (listed : [w] ∈ g) : [w] ∈ base g :=
  List.mem_filter.mpr ⟨listed,rfl⟩

private theorem fix_missing {g : CNF Nat} {w : Lit} (absent : w.1 ∉ g.vars) (ns : Clause Nat)
    (allSame : ∀ l ∈ ns,l = w) : g.restrictList ns = g := by
  induction ns with
  | nil => rfl
  | cons l tail ih =>
    obtain rfl := allSame l List.mem_cons_self
    rw [CNF.restrictList_cons,CNF.restrict_eq_self_of_notMem_vars absent]
    exact ih (fun k hk => allSame k (List.mem_cons_of_mem _ hk))

theorem unitPrep_single {g : CNF Nat} (layout : Layout g) {w : Lit}
    (present : w ∈ sourceUnits g) : unitPrep g = g.restrict w.1 w.2 := by
  have one : ∀ l ∈ sourceUnits g,l = w := fun l inside => layout.uniqueUnit l w
    (unit_in_frame (sourceUnit_iff.mp inside)) (unit_in_frame (sourceUnit_iff.mp present))
  unfold unitPrep
  rcases eq : sourceUnits g with _ | ⟨l,tail⟩
  · simp [eq] at present
  · have head : l = w := one l (eq.symm ▸ List.mem_cons_self)
    subst l
    rw [CNF.restrictList_cons]
    exact fix_missing (CNF.notMem_vars_restrict g w.1 w.2) tail
      (fun k hk => one k (eq.symm ▸ List.mem_cons_of_mem _ hk))

theorem restrict_unit_no_empty {g : CNF Nat} (layout : Layout g) {w : Lit}
    (present : w ∈ sourceUnits g) : ([] : Clause Nat) ∉ g.restrict w.1 w.2 := by
  intro empty
  obtain ⟨r,hr,_,removed⟩ := CNF.mem_restrict.mp empty
  have only (x : Lit) (seen : x ∈ r) : x = w.negate := by
    by_contra other
    have survives : x ∈ r.filter (fun k => decide (k ≠ (w.1,!w.2))) :=
      List.mem_filter.mpr ⟨seen,decide_eq_true other⟩
    rw [removed] at survives
    exact List.not_mem_nil survives
  have sub : support r ⊆ {w.1} := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    rw [only l hl]
    simp [Std.Sat.Literal.negate]
  have atMost : r.length ≤ 1 := by
    rw [layout.arity r hr]
    simpa using Finset.card_le_card sub
  have inBase : r ∈ base g := List.mem_filter.mpr ⟨hr,decide_eq_true (by omega : r.length ≤ 2)⟩
  have positive : 0 < r.length := by
    rw [layout.arity r hr]
    exact Finset.card_pos.mpr (layout.nonempty r inBase)
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  have same := layout.uniqueUnit l w inBase (unit_in_frame (sourceUnit_iff.mp present))
  have impossible : w = w.negate := same.symm.trans (only l List.mem_cons_self)
  exact ((MatchingFrame.opposite_exact w w).mp impossible).2 rfl

private theorem raw_pin_names (l r : Lit) : pinNames (denial [l,r]) = {l.1,r.1} := by
  simp [pinNames,denial,Std.Sat.Literal.negate]

theorem unit_picks_center {f : CNF Nat} (linear : HornPair.LinearThree f) {l r w : Lit}
    (present : w ∈ sourceUnits (f.restrictList (denial [l,r]))) :
    ∃ center ∈ f,pinNames (denial [l,r] ++ [w]) = support center := by
  let ps := denial [l,r]
  have unit : [w] ∈ f.restrictList ps := sourceUnit_iff.mp present
  obtain ⟨before,listed,clipped⟩ := restrict_view unit
  have leftovers : support before \ pinNames ps = {w.1} := by
    rw [← without_support,← clipped]
    simp [support]
  have count := Finset.card_sdiff_add_card_inter (support before) (pinNames ps)
  rw [leftovers,Finset.card_singleton,(linear.1 before listed).2] at count
  have interTwo : (support before ∩ pinNames ps).card = 2 := by omega
  have inter : support before ∩ pinNames ps = pinNames ps := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    calc
      (pinNames ps).card ≤ 2 := by
        simpa only [ps,raw_pin_names] using DistinctSupports.card_pair l.1 r.1
      _ = (support before ∩ pinNames ps).card := interTwo.symm
  refine ⟨before,listed,?_⟩
  change pinNames (ps ++ [w]) = support before
  have appendNames : pinNames (ps ++ [w]) = pinNames ps ∪ {w.1} := by simp [pinNames]
  calc
    pinNames (ps ++ [w]) = (support before ∩ pinNames ps) ∪ (support before \ pinNames ps) := by
      rw [appendNames,inter,leftovers]
    _ = support before := by rw [Finset.union_comm,Finset.sdiff_union_inter]

theorem prepared_residual_shape {f : CNF Nat}
    (linear : HornPair.LinearThree f) (triangle : NoTriangle f) {l r w : Lit}
    (different : l.1 ≠ r.1) (present : w ∈ sourceUnits (f.restrictList (denial [l,r]))) :
    let g := ConditionalCapacity.residual f [l,r]
    MatchingFrame.Shape (base g) ∧ Menus (wideRows g) (MatchingFrame.classOf (base g)) := by
  let raw := f.restrictList (denial [l,r])
  let ps := denial [l,r] ++ [w]
  have layout : Layout raw :=
    PooledUnits.TriangleFree.cofactor_layout linear triangle l.1 r.1 different (!l.2) (!r.2)
  have actual : ConditionalCapacity.residual f [l,r] = f.restrictList ps := by
    change unitPrep raw = _
    rw [unitPrep_single layout present]
    simp [ps,raw,CNF.restrictList,List.foldl_append]
  have noEmpty : ([] : Clause Nat) ∉ f.restrictList ps := by
    simpa [ps,raw,CNF.restrictList,List.foldl_append] using restrict_unit_no_empty layout present
  obtain ⟨center,listed,cover⟩ := unit_picks_center linear present
  have shape := central_frame_shape linear triangle listed cover noEmpty
  rw [actual]
  exact ⟨shape,central_frame_menus linear shape⟩

private theorem pure_under_classes {rows : CNF Nat} {cls : Nat → Nat}
    (menus : Menus rows cls) : Bare.Pure rows := by
  refine ⟨menus.width,fun r hr => ?_⟩
  have names := menus.separated r hr
  change (r.map (cls ∘ Prod.fst)).Nodup at names
  rw [← List.map_map] at names
  exact List.Nodup.of_map cls names

theorem inspect_prepared_declines {f : CNF Nat}
    (linear : HornPair.LinearThree f) (triangle : NoTriangle f) {l r w : Lit}
    (different : l.1 ≠ r.1) (present : w ∈ sourceUnits (f.restrictList (denial [l,r])))
    (wedge : Bare.polarityWedge (wideRows (ConditionalCapacity.residual f [l,r])) = true) :
    inspect (ConditionalCapacity.residual f [l,r]) = none := by
  obtain ⟨shape,menus⟩ := prepared_residual_shape linear triangle different present
  exact (MatchingFrame.inspect_declines_iff shape menus).mpr
    (MatchingFrame.StallPadding.obstruction_of_wedge ((Bare.polarityWedge_exact (pure_under_classes menus)).mp wedge))

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial

