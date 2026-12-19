
import ResidualBinarySaturationCutGeometry

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Padding (Gadget)
open TwoTerminal (Names localRows mem_local flood)

set_option maxHeartbeats 1800000

theorem gadget_port_active (g : Gadget) : g.port.1 ∈ g.formula.vars := by
  by_contra off
  obtain ⟨a,model⟩ := g.live
  let b := Function.update a g.port.1 g.port.2
  have eqOn (v : Nat) (hv : v ∈ g.formula.vars) : b v = a v :=
    Function.update_of_ne (show v ≠ g.port.1 from fun eq => off (eq ▸ hv)) ..
  have stays : g.formula.eval b = true := (CNF.eval_congr eqOn).trans model
  have bad := g.forced b stays
  simp [Literal.eval,b] at bad

private def part (g : Gadget) : Names :=
  flood g.formula.numVars g.formula (g.bound,g.bound) g.port.1

private theorem part_start (g : Gadget) : g.port.1 ∈ part g := by
  have off : g.port.1 ≠ g.bound := Nat.ne_of_lt g.portBound
  exact (TwoTerminal.flood_spec (k := g.formula.numVars) (border := (g.bound,g.bound))
    (CNF.mem_distinctVars.mpr (gadget_port_active g)) ⟨off,off⟩).1

private theorem part_closed (g : Gadget) : Closed g.formula (part g) := by
  let full := g.formula.distinctVars
  have top : TwoTerminal.Closed g.formula (g.bound,g.bound) full := by
    intro r hr l hl
    exact .inl (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,(mem_local.mp hr).1,l.2,by cases l; exact hl⟩))
  have active : g.port.1 ∈ full := CNF.mem_distinctVars.mpr (gadget_port_active g)
  have enough : full.toFinset.card ≤ g.formula.numVars + ([g.port.1] : Names).toFinset.card :=
    (List.toFinset_card_le _).trans ((CNF.length_distinctVars _).trans_le (Nat.le_add_right ..))
  have localClosure := TwoTerminal.grow_enough top g.formula.numVars [g.port.1]
    (by simpa using active) (by simpa using active) enough
  intro r hr l hl hit t ht
  have good := localClosure r (mem_local.mpr ⟨hr,l,hl,hit⟩) t ht
  have away : t.1 ≠ g.bound := Nat.ne_of_lt (g.range t.1 (CNF.mem_vars.mpr
    ⟨r,hr,t.2,by cases t; exact ht⟩))
  exact good.resolve_right (fun eq => eq.elim away away)

/-- Keep the port's connected component of an existing forcing gadget.
    The other components can be filled from any one model of the gadget. -/
def connectedPart (g : Gadget) : Gadget where
  formula := localRows g.formula (part g)
  port := g.port
  bound := g.bound
  shape := g.shape.subset (fun _ hr => (mem_local.mp hr).1)
  live := by
    obtain ⟨a,model⟩ := g.live
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1⟩
  forced a model := by
    obtain ⟨old,good⟩ := g.live
    let b (v : Nat) := if v ∈ part g then a v else old v
    have globe : g.formula.eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      by_cases localUsed : r ∈ localRows g.formula (part g)
      · rw [Clause.eval_congr (σ := b) (τ := a) (c := r) (by
          intro t ht
          obtain ⟨_,l,hl,inside⟩ := mem_local.mp localUsed
          have yes := part_closed g r hr l hl inside t ht
          simp [b,yes])]
        exact (CNF.eval_eq_true_iff ..).mp model r localUsed
      · rw [Clause.eval_congr (σ := b) (τ := old) (c := r) (by
          intro t ht
          have off : t.1 ∉ part g := fun near =>
            localUsed (mem_local.mpr ⟨hr,t,ht,near⟩)
          simp [b,off])]
        exact (CNF.eval_eq_true_iff ..).mp good r hr
    simpa [Literal.eval,b,part_start] using g.forced b globe
  range v hv := by
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
    exact g.range _ (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,bit,hl⟩)
  portBound := g.portBound

theorem connected_part (g : Gadget) : Connected (connectedPart g) := by
  constructor
  · exact gadget_port_active (connectedPart g)
  · intro ns pin closed v hv
    let both := (part g).filter ns.contains
    have start : g.port.1 ∈ ns := pin
    have actual : g.port.1 ∈ both :=
      List.mem_filter.mpr ⟨part_start g,List.contains_iff_mem.mpr start⟩
    have close : TwoTerminal.Closed g.formula (g.bound,g.bound) both := by
      intro r hr t ht
      obtain ⟨inF,l,hl,hit⟩ := mem_local.mp hr
      have around := List.mem_filter.mp hit
      have through := mem_local.mpr ⟨inF,l,hl,around.1⟩
      have seen := closed r through l hl (List.contains_iff_mem.mp around.2) t ht
      exact .inl (List.mem_filter.mpr
        ⟨part_closed g r inF l hl around.1 t ht,List.contains_iff_mem.mpr seen⟩)
    have reached : part g ⊆ both := TwoTerminal.flood_least close actual
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
    obtain ⟨inF,l,ht,near⟩ := mem_local.mp hr
    have used := part_closed g r inF l ht near (v,bit) hl
    exact List.contains_iff_mem.mp (List.mem_filter.mp (reached used)).2

theorem connected_gadget_exists : ∃ g : Gadget, Connected g := by
  obtain ⟨g⟩ := Padding.gadget_exists
  exact ⟨connectedPart g,connected_part g⟩

#print axioms connected_gadget_exists

end CanonicalResidual.LocalBinary.CutScopes
