import ResidualBinaryJoinedDeniedStarsGatedLimit
import ResidualFourLiteralCollapseBalancedNative

namespace CanonicalResidual.PinnedBalancedPadding

open Cslib.Logic.PL Cslib.Complexity
open FourLiteralCollapse
open DenseLinearPadding (home localName)
open BinaryOneHotShortening (base base_width)

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000

abbrev Rows := CNF Nat
abbrev Row := Clause Nat
abbrev Lit := Literal Nat
abbrev pad := Balanced.pad

def pins (ps : Row) : Row := ps.map (Prod.map home id)

def phase (ps : Row) (v : Nat) : Option Bool :=
  (ps.find? fun l => l.1 == v).map Prod.snd

def block (p : Option Bool) : Rows :=
  match p with
  | none => BalancedTable.table
  | some b => BalancedTable.table.restrict 0 b

def settled (ps : Row) (v : Nat) : Rows := (block (phase ps v)).relabel (localName v)

def restrict (f : Rows) (ps : Row) : Rows := (pad f).restrictList (pins ps)

theorem block_row_shape (p : Option Bool) {r : Row} (hr : r ∈ block p) :
    2 ≤ r.length ∧ ∀ l ∈ r, l.1 < 9 := by
  have checked (q : Option Bool) : (block q).all (fun s => decide (2 ≤ s.length) &&
      s.all (fun l => decide (l.1 < 9))) = true := by
    cases q with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  have atR := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked p) r hr)
  exact ⟨of_decide_eq_true atR.1,fun l hl => of_decide_eq_true (List.all_eq_true.mp atR.2 l hl)⟩

theorem block_both (p : Option Bool) : PureSweep.BothSigns (block p) := by
  have checked (q : Option Bool) :
      (block q).vars.all (fun v => PureSweep.occurs (block q) (v,false) &&
        PureSweep.occurs (block q) (v,true)) = true := by
    cases q with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  intro v hv b
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked p) v hv)
  exact (PureSweep.occurs_iff ..).mp (by cases b; exact pair.1; exact pair.2)

theorem block_model (p : Option Bool) (b : Bool) :
    (block p).eval (fun k => if k = 0 then b else Balanced.template.value k) = true := by
  cases p with
  | none => exact BalancedTable.root_extends b
  | some fixed =>
    change (BalancedTable.table.restrict 0 fixed).eval
      (fun k => if k = 0 then b else Balanced.template.value k) = true
    rw [CNF.eval_restrict]
    have same : Function.update (fun k => if k = 0 then b else Balanced.template.value k) 0 fixed =
        (fun k => if k = 0 then fixed else Balanced.template.value k) := by
      funext k
      by_cases zero : k = 0
      · subst k
        simp
      · simp [zero,Function.update_of_ne]
    rw [same]
    exact BalancedTable.root_extends fixed

private theorem phase_skip {l : Lit} {ps : Row} {v : Nat} (away : l.1 ≠ v) :
    phase (l :: ps) v = phase ps v := by
  simp [phase,away]

private theorem phase_hit {l : Lit} {ps : Row} {v : Nat} (own : l.1 = v) :
    phase (l :: ps) v = some l.2 := by
  simp [phase,own]

private theorem phase_none {ps : Row} {v : Nat} (absent : v ∉ ps.map Prod.fst) :
    phase ps v = none := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    have away : l.1 ≠ v := fun eq => absent (List.mem_cons.mpr (.inl eq.symm))
    exact (phase_skip away).trans (ih fun h => absent (List.mem_cons.mpr (.inr h)))

private theorem restrict_no_touch {f : Rows} {ps : Row}
    (absent : ∀ l ∈ ps,l.1 ∉ f.vars) : f.restrictList ps = f := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.restrictList_cons,CNF.restrict_eq_self_of_notMem_vars (absent l List.mem_cons_self)]
    exact ih (fun k hk => absent k (List.mem_cons_of_mem _ hk))

private theorem restricted_own_scope (v : Nat) (b : Bool) (w : Nat) :
    home w ∉ ((block (some b)).relabel (localName v)).vars := by
  intro present
  obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp present
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨k,c⟩,hk,same⟩ := List.mem_map.mp lit
  have bound := (block_row_shape (some b) ho).2 (k,c) hk
  have address : localName v k = home w := congrArg Prod.fst same
  have zero : k = 0 := by unfold localName home at address; omega
  have inside : k ∈ (BalancedTable.table.restrict 0 b).vars := CNF.mem_vars.mpr ⟨orig,ho,c,hk⟩
  exact CNF.notMem_vars_restrict _ _ _ (zero ▸ inside)

private theorem foreign_root {u v : Nat} (away : u ≠ v) :
    home u ∉ (Balanced.gadget v).vars := by
  intro hit
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hit
  exact away (TemplatePadding.home_inside (TemplatePadding.gadget_scoped Balanced.template v r hr _ hl))

theorem restrict_gadget (ps : Row) (v : Nat) :
    (Balanced.gadget v).restrictList (pins ps) = settled ps v := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    change ((Balanced.gadget v).restrict (home l.1) l.2).restrictList (pins rest) = _
    by_cases own : l.1 = v
    · rw [own]
      have first : (Balanced.gadget v).restrict (home v) l.2 =
          (block (some l.2)).relabel (localName v) := by
        exact TrailRestriction.restrict_relabel (TemplatePadding.local_inj v) BalancedTable.table 0 l.2
      rw [first,restrict_no_touch]
      · simp only [settled,phase_hit own]
      · intro p hp
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact restricted_own_scope v l.2 q.1
    · rw [CNF.restrict_eq_self_of_notMem_vars (foreign_root own),ih]
      simp only [settled,phase_skip own]

private theorem restrict_main (f : Rows) (ps : Row) :
    (f.relabel home).restrictList (pins ps) = (f.restrictList ps).relabel home := by
  induction ps generalizing f with
  | nil => rfl
  | cons l rest ih =>
    change ((f.relabel home).restrict (home l.1) l.2).restrictList (pins rest) = _
    rw [TrailRestriction.restrict_relabel TemplatePadding.home_inj,ih]
    rfl

private theorem restrict_blocks (roots : List Nat) (ps : Row) :
    CNF.restrictList (roots.flatMap Balanced.gadget) (pins ps) = roots.flatMap (settled ps) := by
  induction roots with
  | nil =>
    induction ps with
    | nil => rfl
    | cons l rest ih => exact ih
  | cons v rest ih =>
    change CNF.restrictList (Balanced.gadget v ++ rest.flatMap Balanced.gadget) (pins ps) =
      settled ps v ++ rest.flatMap (settled ps)
    rw [TrailRestriction.list_distribute,restrict_gadget,ih]

theorem restrict_view (f : Rows) (ps : Row) :
    restrict f ps = (f.restrictList ps).relabel home ++ f.distinctVars.flatMap (settled ps) := by
  unfold restrict
  change (f.relabel home ++ f.distinctVars.flatMap Balanced.gadget).restrictList (pins ps) = _
  rw [TrailRestriction.list_distribute,restrict_main,restrict_blocks]

theorem restricted_both (f : Rows) (ps : Row) : PureSweep.BothSigns (restrict f ps) := by
  intro w used b
  rw [restrict_view] at used ⊢
  obtain ⟨r,hr,c,hit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with main | extra
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp main
    obtain ⟨⟨v,s⟩,hv,eq⟩ := List.mem_map.mp hit
    have tag : home v = w := congrArg Prod.fst eq
    subst w
    have live : v ∈ (f.restrictList ps).vars := CNF.mem_vars.mpr ⟨q,hq,s,hv⟩
    have outside := Finset.mem_sdiff.mp (CNF.vars_restrictList_subset f ps (List.mem_toFinset.mpr live))
    have root : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (List.mem_toFinset.mp outside.1)
    have setting := phase_none (fun inPins => outside.2 (List.mem_toFinset.mpr inPins))
    have localLive : 0 ∈ (block (none : Option Bool)).vars := by decide +kernel
    obtain ⟨old,ho,hl⟩ := block_both none 0 localLive b
    have loaded : old.relabel (localName v) ∈ settled ps v := by
      rw [settled,setting]
      exact List.mem_map_of_mem ho
    refine ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,root,loaded⟩),?_⟩
    exact List.mem_map_of_mem (f := Prod.map (localName v) id) hl
  · obtain ⟨v,hv,seen⟩ := List.mem_flatMap.mp extra
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
    obtain ⟨⟨k,s⟩,hk,eq⟩ := List.mem_map.mp hit
    have tag : localName v k = w := congrArg Prod.fst eq
    subst w
    obtain ⟨r,hr,hl⟩ := block_both (phase ps v) k (CNF.mem_vars.mpr ⟨q,hq,s,hk⟩) b
    exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩),
      List.mem_map_of_mem (f := Prod.map (localName v) id) hl⟩

#print axioms block_both
#print axioms restrict_gadget
#print axioms restrict_view
#print axioms restricted_both

end CanonicalResidual.PinnedBalancedPadding
