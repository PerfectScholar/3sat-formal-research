import ResidualCyclicWindowAffineDirectedPortMaskSolver
import ResidualAffineBlockRepairNative
import ResidualGuardedPrivateEnvelopeNative

/-! A direction is short on the ordinary interface. Its affine lift can
change arbitrarily many unobserved labels. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable pin_holds cons_holds)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

namespace Repair
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair
  (homogeneous homogeneous_exact homogeneous_poly shift shift_model inside turnRow turn_row_exact
    touched outside outside_invariant turn_row_poly)
end Repair

set_option maxHeartbeats 2900000
set_option maxRecDepth 17500

abbrev Move := Literal Nat × Nat
abbrev Oracle := GuardImplicationTable.Oracle
abbrev Context := State × (Oracle × Names)

def support (p : Move) : Names := [p.1.1,p.2]

def hidden (s : State) : Names := AffineAbsorption.hidden (s,[])

def project (s : State) : XORSAT.System := AffineRows.project s.1 (hidden s)

def prepare (s : State) : Context :=
  ((project s,s.2),GuardImplicationTable.build s.2,s.2.distinctVars)

theorem visible_outside {s : State} {v : Nat} (live : v ∈ s.2.vars) : v ∉ hidden s := by
  simp [hidden,AffineAbsorption.hidden,live]

theorem projected_visible {s : State} {e : AffineEquation Nat} (he : e ∈ project s)
    {v : Nat} (hv : v ∈ e.vars) : v ∈ s.2.vars := by
  have inBoard := (AffineRows.project_board s.1 (hidden s) e he).subset hv
  by_contra absent
  have drop : v ∈ hidden s := by
    simpa [hidden,AffineAbsorption.hidden,absent] using inBoard
  exact AffineRows.project_omits s.1 (hidden s) drop e he hv

theorem project_models {s : State} {a : Nat → Bool} (base : s.1.Holds a) : (project s).Holds a :=
  (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,base⟩

theorem short_direction_exact {s : State} (live : XORSAT.Satisfiable s.1) (ns : Names) :
    Repair.homogeneous (project s) ns = true ↔
      ∃ d : Nat → Bool,(PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
        ∀ v ∈ s.2.vars,d v = ns.contains v := by
  obtain ⟨a,affine⟩ := live
  constructor
  · intro local_
    have moved := Repair.shift_model (project_models affine) local_
    obtain ⟨b,agree,model⟩ := (AffineRows.project_exact ..).mp moved
    refine ⟨fun v => b v + a v, (PortSymmetry.Repair.Homogeneous.translated s.1 a b affine).mp model,?_⟩
    intro v hv
    change b v + a v = ns.contains v
    rw [agree v (visible_outside hv)]
    change (ns.contains v + a v) + a v = ns.contains v
    cases ns.contains v <;> cases a v <;> rfl
  · rintro ⟨d,valid,reads⟩
    let b (v : Nat) := d v + a v
    have diff : (fun v => b v + a v) = d := by
      funext v
      unfold b
      cases d v <;> cases a v <;> rfl
    have model : s.1.Holds b := (PortSymmetry.Repair.Homogeneous.translated _ _ _ affine).mpr
      (by rw [diff]; exact valid)
    have quotient : (PortSymmetry.Repair.Homogeneous.directions (project s)).Holds d := by
      have lifted := (PortSymmetry.Repair.Homogeneous.translated _ _ _ (project_models affine)).mp (project_models model)
      rwa [diff] at lifted
    apply (Repair.homogeneous_exact ..).mpr
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    have base := quotient _ (List.mem_map_of_mem hr)
    change (r.vars.map d).sum = false at base
    change (r.vars.map ns.contains).sum = false
    rwa [← List.map_congr_left (f := d) (fun v hv => reads v (projected_visible hr hv))]

def rowAccepted (o : Oracle) (p : Move) (r : Clause Nat) : Bool :=
  !GuardedPrivateEnvelope.possible o (p.1 :: Repair.turnRow (support p) r)

def transports (o : Oracle) (f : CNF Nat) (p : Move) : Bool :=
  (Repair.inside (support p) f).all (rowAccepted o p)

theorem rowAccepted_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (p : Move) (r : Clause Nat) :
    rowAccepted (GuardImplicationTable.build f) p r = true ↔
      ∀ a,f.eval a = true → a p.1.1 = !p.1.2 → r.eval (Repair.shift (support p) a) = true := by
  rw [rowAccepted,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ GuardedPrivateEnvelope.possible (GuardImplicationTable.build f)
     (p.1 :: Repair.turnRow (support p) r) = true) ↔ _
  rw [GuardedPrivateEnvelope.possible_exact thin]
  simp only [Clause.eval_cons,Bool.or_eq_false_iff,Repair.turn_row_exact,AffineClauseVolume.literal_false]
  constructor
  · intro no a model old
    cases result : r.eval (Repair.shift (support p) a)
    · exact (no ⟨a,model,old,result⟩).elim
    · rfl
  · rintro yes ⟨a,model,old,off⟩
    exact Bool.false_ne_true (off.symm.trans (yes a model old))

theorem transports_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (p : Move) :
    transports (GuardImplicationTable.build f) f p = true ↔
      ∀ a,f.eval a = true → a p.1.1 = !p.1.2 → f.eval (Repair.shift (support p) a) = true := by
  rw [transports,List.all_eq_true]
  constructor
  · intro ready a model old
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases hit : Repair.touched (support p) r
    · have retained : r ∈ Repair.outside (support p) f := List.mem_filter.mpr ⟨hr,by simp [hit]⟩
      have passes : (Repair.outside (support p) f).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
      exact (CNF.eval_eq_true_iff ..).mp ((Repair.outside_invariant ..).trans passes) r retained
    · exact (rowAccepted_exact thin p r).mp (ready r (List.mem_filter.mpr ⟨hr,hit⟩)) a model old
  · intro law r hr
    apply (rowAccepted_exact thin p r).mpr
    intro a model old
    exact (CNF.eval_eq_true_iff ..).mp (law a model old) r (List.mem_filter.mp hr).1

def eligible (q : Context) (p : Move) : Bool :=
  ((q.2.2.contains p.1.1 && q.2.2.contains p.2) &&
    Repair.homogeneous q.1.1 (support p)) && transports q.2.1 q.1.2 p

def fix (s : State) (l : Literal Nat) : State :=
  (AffineClauseLearning.pin l :: s.1,s.2.restrict l.1 l.2)

theorem fixed_models (s : State) (l : Literal Nat) :
    Satisfiable (fix s l) ↔ ∃ a : Nat → Bool,a l.1 = l.2 ∧ s.1.Holds a ∧ s.2.eval a = true := by
  constructor
  · rintro ⟨a,board,body⟩
    obtain ⟨bit,affine⟩ := (cons_holds l a).mp board
    exact ⟨a,bit,affine,(CNF.eval_restrict_of_eq bit).symm.trans body⟩
  · rintro ⟨a,bit,affine,body⟩
    exact ⟨a,(cons_holds l a).mpr ⟨bit,affine⟩,(CNF.eval_restrict_of_eq bit).trans body⟩

theorem fix_exact {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2) {p : Move}
    (hit : eligible (prepare s) p = true) : Satisfiable (fix s p.1) ↔ Satisfiable s := by
  have flags := Bool.and_eq_true_iff.mp hit
  obtain ⟨visible,linear⟩ := Bool.and_eq_true_iff.mp flags.1
  have pivot : p.1.1 ∈ s.2.vars :=
    CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp visible).1)
  constructor
  · intro model
    obtain ⟨a,_,linear,body⟩ := (fixed_models ..).mp model
    exact ⟨a,linear,body⟩
  · rintro ⟨a,affine,body⟩
    apply (fixed_models ..).mpr
    by_cases already : a p.1.1 = p.1.2
    · exact ⟨a,already,affine,body⟩
    · have old : a p.1.1 = !p.1.2 := by
        cases u : a p.1.1 <;> cases b : p.1.2
        · exact (already (u.trans b.symm)).elim
        · rfl
        · rfl
        · exact (already (u.trans b.symm)).elim
      let moved := Repair.shift (support p) a
      have accepted : s.2.eval moved = true := (transports_exact thin p).mp flags.2 a body old
      have board : (project s).Holds moved := Repair.shift_model (project_models affine) linear
      have bit : moved p.1.1 = p.1.2 := by
        change (support p).contains p.1.1 + a p.1.1 = p.1.2
        have yes : (support p).contains p.1.1 = true := by simp [support]
        rw [yes,old]
        cases p.1.2 <;> rfl
      obtain ⟨b,agrees,holds⟩ := (AffineRows.project_exact ..).mp board
      refine ⟨b,(agrees p.1.1 (visible_outside pivot)).trans bit,holds,?_⟩
      exact (CNF.eval_congr (fun v used => agrees v (visible_outside used))).trans accepted

theorem fix_width {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    ∀ r ∈ (fix s l).2,r.length ≤ 2 := by
  intro r used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  exact (List.length_filter_le ..).trans (thin c (List.mem_filter.mp hc).1)

#print axioms short_direction_exact
#print axioms transports_exact
#print axioms fix_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair
