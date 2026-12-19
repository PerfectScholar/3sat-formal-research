import ResidualProbeLinearSeedScheduleNative
import ResidualPairedUnits

/-! A unit contradiction from a seed has a witness in a common signed consequence relation. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences

open Cslib.Logic.PL

abbrev Lit := Literal Nat

def opposite (l : Lit) : Lit := (l.1,!l.2)

@[simp] theorem opposite_opposite (l : Lit) : opposite (opposite l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

theorem opposite_ne (l : Lit) : opposite l ≠ l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [opposite]

inductive Derives (f : CNF Nat) (pins : Clause Nat) : Lit → Prop
  | pin {l} : l ∈ pins → Derives f pins l
  | row {r : Clause Nat} {l} : r ∈ f → l ∈ r →
      (∀ q ∈ r, q ≠ l → Derives f pins (opposite q)) → Derives f pins l

def Clash (f : CNF Nat) (pins : Clause Nat) : Prop :=
  [] ∈ f ∨ ∃ l, Derives f pins l ∧ Derives f pins (opposite l)

structure ClosedValues (f : CNF Nat) (known : Lit → Prop) : Prop where
  consistent : ∀ l, known l → ¬ known (opposite l)
  nonempty : [] ∉ f
  closed : ∀ r ∈ f, ∀ l ∈ r, (∀ q ∈ r, q ≠ l → known (opposite q)) → known l

theorem ClosedValues.restrict {f : CNF Nat} {known : Lit → Prop} (safe : ClosedValues f known)
    {p : Lit} (on : known p) : ClosedValues (f.restrict p.1 p.2) known := by
  refine ⟨safe.consistent,?_,?_⟩
  · intro empty
    obtain ⟨r,hr,_,rm⟩ := CNF.mem_restrict.mp empty
    have nonnil : r ≠ [] := fun eq => safe.nonempty (eq ▸ hr)
    have falsified {q : Lit} (hq : q ∈ r) : q = opposite p := by
      by_contra off
      have present : q ∈ r.filter (· ≠ (p.1,!p.2)) := List.mem_filter.mpr ⟨hq,bne_iff_ne.mpr off⟩
      rw [rm] at present
      exact List.not_mem_nil present
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonnil
    have forced := safe.closed r hr l hl fun q hq _ => by simpa [falsified hq] using on
    exact safe.consistent p on (falsified hl ▸ forced)
  · intro r hr l hl forced
    obtain ⟨old,ho,_,rfl⟩ := CNF.mem_restrict.mp hr
    apply safe.closed old ho l (List.mem_filter.mp hl).1
    intro q hq distinct
    by_cases off : q = opposite p
    · simpa [off] using on
    · exact forced q (List.mem_filter.mpr ⟨hq,bne_iff_ne.mpr off⟩) distinct

theorem ClosedValues.restrictList {f : CNF Nat} {known : Lit → Prop} (safe : ClosedValues f known)
    (pins : Clause Nat) (on : ∀ l ∈ pins,known l) : ClosedValues (f.restrictList pins) known := by
  induction pins generalizing f with
  | nil => exact safe
  | cons l tail ih =>
    exact ih (safe.restrict (on l List.mem_cons_self)) (fun p hp => on p (List.mem_cons_of_mem _ hp))

private theorem ClosedValues.propagateAux {f : CNF Nat} {known : Lit → Prop} (safe : ClosedValues f known)
    (fuel : Nat) : ClosedValues (CNF.unitPropagateWithTrailAux fuel f).2 known := by
  induction fuel generalizing f with
  | zero => exact safe
  | succ n ih =>
    cases hit : f.findUnit? with
    | none => simpa only [CNF.unitPropagateWithTrailAux,hit] using safe
    | some l =>
      have unit := CNF.mem_of_findUnit?_eq_some hit
      have forced := safe.closed [l] unit l (by simp) (by simp)
      simpa only [CNF.unitPropagateWithTrailAux,hit] using ih (safe.restrict forced)

theorem ClosedValues.scan_false {f : CNF Nat} {known : Lit → Prop} (safe : ClosedValues f known) :
    Probe.scan 0 f = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact (safe.propagateAux f.length).nonempty ((Probe.emptyRow_iff _).mp hit)

theorem scan_implies_clash {f : CNF Nat} {pins : Clause Nat}
    (hit : Probe.scan 0 (f.restrictList pins) = true) : Clash f pins := by
  classical
  by_contra calm
  have safe : ClosedValues f (Derives f pins) :=
    ⟨fun l hl off => calm (.inr ⟨l,hl,off⟩),fun empty => calm (.inl empty),
      fun _ hr _ hl reasons => .row hr hl reasons⟩
  have no := (safe.restrictList pins (fun _ h => .pin h)).scan_false
  rw [no] at hit
  contradiction

private theorem restrict_append_formula (f g : CNF Nat) (p : Lit) :
    (f ++ g : CNF Nat).restrict p.1 p.2 = f.restrict p.1 p.2 ++ g.restrict p.1 p.2 := by
  simp [CNF.restrict]

private theorem restrict_preserves_units {pins : Clause Nat} {p : Lit} (fresh : p.1 ∉ pins.map Prod.fst) :
    CNF.restrict (pins.map fun l => [l]) p.1 p.2 = pins.map fun l => [l] := by
  induction pins with
  | nil => rfl
  | cons l tail ih =>
    have apart : l.1 ≠ p.1 := fun eq => fresh (by simp [eq])
    have rest : p.1 ∉ tail.map Prod.fst := fun h => fresh (by simp [h])
    have different (b : Bool) : l ≠ (p.1,b) := by
      intro h
      have name := congrArg (fun x : Lit => x.1) h
      exact apart name
    have first : CNF.restrict [[l]] p.1 p.2 = [[l]] := by
      simp [CNF.restrict,different,Ne.symm (different p.2)]
    change CNF.restrict ([[l]] ++ tail.map (fun l => [l])) p.1 p.2 = [l] :: tail.map (fun l => [l])
    rw [restrict_append_formula _ _ p,first,ih rest]
    rfl

private theorem scan_restrict_unit {f : CNF Nat} {p : Lit} (unit : [p] ∈ f) :
    Probe.scan 0 (f.restrict p.1 p.2) = Probe.scan 0 f := by
  apply Bool.eq_iff_iff.mpr
  simp only [Probe.scan_iff]
  exact ⟨Probe.Trace.unit p unit,fun h => h.restrict p.1 p.2⟩

theorem unit_prefix_scan (f : CNF Nat) (pins : Clause Nat) (distinct : (pins.map Prod.fst).Nodup) :
    Probe.scan 0 ((pins.map fun l => [l]) ++ f) = Probe.scan 0 (f.restrictList pins) := by
  induction pins generalizing f with
  | nil => rfl
  | cons l tail ih =>
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp distinct
    have unit : [l] ∈ ((l :: tail).map fun l => [l]) ++ f := by simp
    rw [← scan_restrict_unit unit]
    change Probe.scan 0 (CNF.restrict ([[l]] ++ (tail.map fun l => [l]) ++ f) l.1 l.2) = _
    rw [restrict_append_formula _ _ l,restrict_append_formula _ _ l,restrict_preserves_units fresh]
    have gone : CNF.restrict [[l]] l.1 l.2 = [] := by simp [CNF.restrict]
    rw [gone,List.nil_append,CNF.restrictList_cons]
    exact ih _ tailUnique

theorem clash_implies_scan {f : CNF Nat} {pins : Clause Nat} (unique : ∀ r ∈ f,r.Nodup)
    (distinct : (pins.map Prod.fst).Nodup) (bad : Clash f pins) : Probe.scan 0 (f.restrictList pins) = true := by
  rw [← unit_prefix_scan f pins distinct]
  let g : CNF Nat := (pins.map fun l => [l]) ++ f
  change Probe.scan 0 g = true
  apply Bool.eq_true_of_not_eq_false
  intro no
  have noEmpty : [] ∉ g.unitPropagate := fun empty => by
    have hit := (Probe.emptyRow_iff _).mpr empty
    change Probe.emptyRow g.unitPropagate = false at no
    rw [no] at hit
    contradiction
  have trail {l : Lit} (derived : Derives f pins l) : l ∈ g.unitTrail := by
    induction derived with
    | pin used => exact PairedUnits.unit_in_trail noEmpty (List.mem_append_left _ (List.mem_map_of_mem used))
    | row hr hl hs ih =>
      exact PairedUnits.consequence_in_trail noEmpty (List.mem_append_right _ hr) (unique _ hr) ih
  rcases bad with empty | ⟨l,left,right⟩
  · exact Bool.false_ne_true (no.symm.trans ((Probe.scan_iff ..).mpr (.empty (List.mem_append_right _ empty))))
  · exact opposite_ne l (List.inj_on_of_nodup_map (CNF.unitTrail_nodup_vars g) (trail right) (trail left) rfl)

theorem scan_iff_clash {f : CNF Nat} {pins : Clause Nat} (unique : ∀ r ∈ f,r.Nodup)
    (distinct : (pins.map Prod.fst).Nodup) : Probe.scan 0 (f.restrictList pins) = true ↔ Clash f pins :=
  ⟨scan_implies_clash,clash_implies_scan unique distinct⟩

end CanonicalResidual.Probe.SharedSeedConsequences
