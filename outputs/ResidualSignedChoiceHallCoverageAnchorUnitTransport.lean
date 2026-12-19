import ResidualSignedChoiceHallCoverageAnchorDoubleRefute

/-! Move a unit refutation through row reordering and an injective change of live names. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL

set_option maxHeartbeats 1700000

def RowRelated (name : Nat → Nat) (r s : Clause Nat) : Prop :=
  ∀ v b, (v,b) ∈ s ↔ ∃ u, (u,b) ∈ r ∧ name u = v

def IncludedUnder (name : Nat → Nat) (f g : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ s ∈ g, RowRelated name r s

def InScope (f : CNF Nat) (scope : Set Nat) : Prop := ∀ v ∈ f.vars,v ∈ scope

theorem scope_restrict {f : CNF Nat} {scope : Set Nat} (known : InScope f scope) (v : Nat) (b : Bool) :
    InScope (f.restrict v b) scope := by
  intro u used
  obtain ⟨r,hr,sign,hit⟩ := CNF.mem_vars.mp used
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact known u (CNF.mem_vars.mpr ⟨s,hs,sign,(List.mem_filter.mp hit).1⟩)

theorem included_restrict {name : Nat → Nat} {scope : Set Nat} {f g : CNF Nat}
    (separate : Set.InjOn name scope) (known : InScope f scope) (paired : IncludedUnder name f g)
    {root : Nat} (rootLive : root ∈ scope) (sign : Bool) :
    IncludedUnder name (f.restrict root sign) (g.restrict (name root) sign) := by
  intro r' used
  obtain ⟨r,visible,unmet,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨s,seen,view⟩ := paired r visible
  have relates (u : Nat) (b : Bool) (source : (u,b) ∈ r) (agree : name u = name root) : u = root :=
    separate (known u (CNF.mem_vars.mpr ⟨r,visible,b,source⟩)) rootLive agree
  have free : (name root,sign) ∉ s := by
    intro picked
    obtain ⟨u,h,eq⟩ := (view _ _).mp picked
    exact unmet (relates u sign h eq ▸ h)
  refine ⟨_,CNF.mem_restrict.mpr ⟨s,seen,free,rfl⟩,?_⟩
  intro w b
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨picked,notOpposite⟩
    obtain ⟨u,source,equality⟩ := (view w b).mp picked
    refine ⟨u,⟨source,?_⟩,equality⟩
    intro banned
    have names := congrArg (fun l : Literal Nat => name l.1) banned
    have phase := congrArg (fun l : Literal Nat => l.2) banned
    exact notOpposite (Prod.ext (equality.symm.trans names) phase)
  · rintro ⟨u,⟨source,notOpposite⟩,equality⟩
    refine ⟨(view w b).mpr ⟨u,source,equality⟩,?_⟩
    intro banned
    have names := equality.trans (congrArg Prod.fst banned)
    have phase := congrArg (fun l : Literal Nat => l.2) banned
    exact notOpposite (Prod.ext (relates u b source names) phase)

private theorem mapped_empty {name : Nat → Nat} {s : Clause Nat}
    (view : RowRelated name [] s) : s = [] := by
  cases s with
  | nil => rfl
  | cons l rest =>
    obtain ⟨u,hn,_⟩ := (view l.1 l.2).mp List.mem_cons_self
    exact (List.not_mem_nil hn).elim

private theorem mapped_unit {name : Nat → Nat} {l : Literal Nat} {s : Clause Nat}
    (view : RowRelated name [l] s) (unique : s.Nodup) : s = [(name l.1,l.2)] := by
  have every (p : Literal Nat) (used : p ∈ s) : p = (name l.1,l.2) := by
    obtain ⟨u,atUnit,moved⟩ := (view p.1 p.2).mp used
    have eq := List.mem_singleton.mp atUnit
    have phase := congrArg (fun r : Literal Nat => r.2) eq
    exact Prod.ext (moved.symm.trans (congrArg (fun r : Literal Nat => name r.1) eq)) phase
  have required : (name l.1,l.2) ∈ s := (view _ _).mpr ⟨l.1,List.mem_cons_self,rfl⟩
  cases s with
  | nil => exact (List.not_mem_nil required).elim
  | cons p rest =>
    have head := every p List.mem_cons_self
    have nil : rest = [] := by
      by_contra pending
      obtain ⟨t,used⟩ := List.exists_mem_of_ne_nil _ pending
      have same := (every t (List.mem_cons_of_mem _ used)).trans head.symm
      exact (List.nodup_cons.mp unique).1 (same ▸ used)
    rw [nil,head]

theorem unit_trace_transport {k : Nat} {f : CNF Nat} (trace : Probe.Trace k f) (depth : k = 0)
    {name : Nat → Nat} {scope : Set Nat} (separate : Set.InjOn name scope)
    (known : InScope f scope) {g : CNF Nat} (unique : UniqueRows g)
    (paired : IncludedUnder name f g) : Probe.Trace 0 g := by
  induction trace generalizing g with
  | empty found =>
    obtain ⟨r,used,corresponds⟩ := paired [] found
    exact Probe.Trace.empty (mapped_empty corresponds ▸ used)
  | @unit k f lit found rest ih =>
    obtain ⟨r,used,corresponds⟩ := paired [lit] found
    have first : [(name lit.1,lit.2)] ∈ g := mapped_unit corresponds (unique r used) ▸ used
    have live : lit.1 ∈ scope := known _ (CNF.mem_vars.mpr ⟨_,found,lit.2,List.mem_cons_self⟩)
    exact Probe.Trace.unit (name lit.1,lit.2) first
      (ih depth (scope_restrict known lit.1 lit.2) (unique_restrict unique _ _)
        (included_restrict separate known paired live lit.2))
  | split => omega

theorem scan_transport {f g : CNF Nat} {name : Nat → Nat} {scope : Set Nat}
    (separate : Set.InjOn name scope) (known : InScope f scope) (unique : UniqueRows g)
    (paired : IncludedUnder name f g) (refuted : Probe.scan 0 f = true) : Probe.scan 0 g = true :=
  Probe.trace_scan 0 g
    (unit_trace_transport (Probe.scan_trace 0 f refuted) rfl separate known unique paired)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
