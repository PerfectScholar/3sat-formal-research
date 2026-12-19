import ResidualUnitBankAdaptiveSharedGateCrossDenialsSweep

/-! A pair needed by two different cuts combines to exclude a cell that neither
component at the target cut can reject by unit propagation. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials.Controls

open Cslib.Logic.PL
open BinaryTorsoPath.TwoCut (Bits Pins Query Profile regions valueAt)
open TwoTerminal (forbidden bits_complete)

set_option maxHeartbeats 400000
set_option maxRecDepth 1800

def target : CNF Nat :=
  [[(0,true),(2,false),(3,false)],[(0,true),(2,false),(3,true)],[(0,true),(2,true),(3,false)],
   [(1,false),(2,true)],[(1,false),(2,false)]]

def leftLink : CNF Nat := [[(0,true),(4,true),(5,true)],[(0,true),(4,true),(5,false)]]
def rightLink : CNF Nat := [[(1,true),(4,false),(6,true)],[(1,true),(4,false),(6,false)]]
def source : CNF Nat := target ++ leftLink ++ rightLink
abbrev query : Query := (source,(0,1))
def base := (snapshot source).1
abbrev profile : Profile := ((some false,some false),(none,some false))

private theorem base_eq : base = (snapshot source).1 := rfl
attribute [local irreducible] base

private theorem learned_mem {p : Pins} {b : Bits} {s : List Nat} (cut : p ∈ pairs source)
    (area : s ∈ regions (source,p))
    (denied : Probe.scan 0 (SharedDenials.read (SharedDenials.prepareEntry (source,p) s).2.2 b) = true) :
    forbidden p b ∈ base := by
  have present : valueAt b (record source p).2.2 = some false :=
    (SharedDenials.excluded_iff _ _).mpr (List.any_eq_true.mpr
      ⟨_,List.mem_map_of_mem area,denied⟩)
  have derived : forbidden p b ∈ learned (record source p) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr present⟩)
  rw [base_eq]
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨record source p,List.mem_map_of_mem cut,derived⟩))

theorem each_link_learned : ([(0,true),(4,true)] : Clause Nat) ∈ base ∧
    ([(1,true),(4,false)] : Clause Nat) ∈ base := by
  constructor
  · exact learned_mem (p := (0,4)) (b := (false,false)) (s := [5])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact learned_mem (p := (1,4)) (b := (false,true)) (s := [6])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem two_short_rows :
    ([(1,false),(2,true)] : Clause Nat) ∈ base ∧ ([(1,false),(2,false)] : Clause Nat) ∈ base := by
  have fromSource (r : Clause Nat) (hr : r ∈ source) (short : r.length ≤ 2) : r ∈ base := by
    rw [base_eq]
    exact List.mem_dedup.mpr (List.mem_append_left _ (List.mem_filter.mpr ⟨hr,decide_eq_true short⟩))
  exact ⟨fromSource _ (by decide +kernel) (by decide),fromSource _ (by decide +kernel) (by decide)⟩

private theorem source_model : source.eval (fun v => v == 0) = true := by decide +kernel

private theorem base_model {a : Nat → Bool} (works : base.eval a = true) : a 0 = true ∧ a 1 = false := by
  have rows := (CNF.eval_eq_true_iff ..).mp works
  have left := rows _ each_link_learned.1
  have right := rows _ each_link_learned.2
  have pos := rows _ two_short_rows.1
  have neg := rows _ two_short_rows.2
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 4 <;> cases u : a 2 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z,u] at left right pos neg ⊢

private theorem exact_cell (b : Bits) :
    binaryCell (base,(0,1)) b = if b = (true,false) then none else some false := by
  have width : ∀ c ∈ base,c.length ≤ 2 := by
    rw [base_eq]
    exact background_width source (records source)
  let a := BinaryTorsoPath.TwoCut.assignment (0,1) b
  have lo : a 0 = b.1 := rfl
  have hi : a 1 = b.2 := rfl
  have spec := (PairPart.emit_eval (0,1) (mask (base,(0,1))) a).symm.trans
    (mask_exact (q := (base,(0,1))) width a)
  change valueAt (a 0,a 1) (mask (base,(0,1))) ≠ some false ↔
    ∃ w : Nat → Bool,base.eval w = true ∧ w 0 = a 0 ∧ w 1 = a 1 at spec
  rw [lo,hi,Prod.eta,mask_cell] at spec
  have allowed : binaryCell (base,(0,1)) b ≠ some false ↔ b = (true,false) := by
    rw [spec]
    constructor
    · rintro ⟨w,good,l,r⟩
      obtain ⟨x,y⟩ := base_model good
      exact Prod.ext (l.symm.trans x) (r.symm.trans y)
    · rintro rfl
      refine ⟨fun v => v == 0,?_,rfl,rfl⟩
      rw [base_eq]
      exact background_entails (fun _ h => h) source_model
  by_cases ok : b = (true,false)
  · have ne := allowed.mpr ok
    rw [ite_eq_left ok,binaryCell]
    unfold binaryCell at ne
    split
    · rfl
    · rename_i rejected
      exact (ne (ite_eq_right rejected)).elim
  · exact (not_ne_iff.mp fun h => ok (allowed.mp h)).trans (ite_eq_right ok).symm

theorem projected : mask (base,(0,1)) = profile := by
  unfold mask BinaryTorsoPath.TwoCut.tabulate
  rw [exact_cell (false,false),exact_cell (false,true),exact_cell (true,false),exact_cell (true,true)]
  rfl

private theorem discovered : regions query = [[4,5,6],[2,3]] := by decide +kernel

theorem previous_open : SharedDenials.deniedAt (SharedDenials.entries query) (false,false) = false := by
  rw [SharedDenials.entries,discovered]
  decide +kernel

theorem previous_leaves_target : [2,3] ∉ (SharedDenials.report query).2 := by
  intro used
  have check := ((SharedDenials.selected_iff query [2,3]).mp used).2
  have failed : SharedDenials.passes (SharedDenials.report query).1
      (SharedDenials.prepareEntry query [2,3]) = false := by
    rw [SharedDenials.report,SharedDenials.entries,discovered]
    decide +kernel
  rw [failed] at check
  contradiction

theorem both_selected : select base (record source (0,1)) =
    (profile,[[4,5,6],[2,3]]) := by
  change (mask (base,(0,1)), ((SharedDenials.entries query).filter
    (SharedDenials.passes (mask (base,(0,1))))).map Prod.fst) = _
  rw [projected,SharedDenials.entries,discovered]
  decide +kernel

theorem projected_rebuild : SharedDenials.rebuild query (select base (record source (0,1))) =
    [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,false)]] := by
  rw [both_selected]
  decide +kernel

private theorem changes_of_selected {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {r : Record} (listed : r ∈ records f) (useful : (select (snapshot f).1 r).2 ≠ []) : step f ≠ f := by
  intro unchanged
  have stopped := (step_fixed_iff width).mp unchanged
  exact useful ((pick_none_iff f).mp stopped r listed)

theorem ordinary_scheduler_changes_source : step source ≠ source := by
  have width : ∀ r ∈ source,r.length ≤ 3 := by decide +kernel
  have listed : (0,1) ∈ pairs source := by decide +kernel
  have stored : record source (0,1) ∈ records source := List.mem_map_of_mem listed
  have useful : (select (snapshot source).1 (record source (0,1))).2 ≠ [] := by
    rw [← base_eq,both_selected]
    decide
  exact changes_of_selected width stored useful

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials.Controls
