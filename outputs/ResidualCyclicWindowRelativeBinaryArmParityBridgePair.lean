
import ResidualCyclicWindowRelativeBinaryArmParityBridgeNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names mem_local)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

abbrev Word := Bool × Bool
abbrev Axes := Eqn × Eqn

def pad : Eqn := ⟨[],false⟩

def pack : Rows → Option Axes
  | [] => some (pad,pad)
  | [e] => some (e,pad)
  | [e,f] => some (e,f)
  | _ => none

theorem pack_spec {es : Rows} {p : Axes} (pass : pack es = some p) (a : Nat → Bool) :
    es.Holds a ↔ p.1.Holds a ∧ p.2.Holds a := by
  rcases es with _ | ⟨e,_ | ⟨f,_ | ⟨g,rest⟩⟩⟩
  · cases pass
    simp [pad,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
  · cases pass
    simp [pad,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
  · cases pass
    simp [AffineSystem.Holds]
  · cases pass

theorem pack_support {es : Rows} {p : Axes} (pass : pack es = some p) :
    (p.1 = pad ∨ p.1 ∈ es) ∧ (p.2 = pad ∨ p.2 ∈ es) := by
  rcases es with _ | ⟨e,_ | ⟨f,_ | ⟨g,rest⟩⟩⟩ <;> cases pass <;> simp

def cutNames (es : Rows) : Names := es.flatMap AffineEquation.vars

def strip (s : State) (es : Rows) : State :=
  (s.1.filter fun e => !es.contains e, s.2 ++ marks (cutNames es))

def basis (q : State) (es : Rows) : Rows := AffineRelativeBasis.select q.1 es

theorem basis_models (q : State) (es : Rows) (a : Nat → Bool) (base : q.1.Holds a) :
    (basis q es).Holds a ↔ es.Holds a :=
  AffineRelativeBasis.select_exact q.1 es a base

theorem basis_support (q : State) (es : Rows) {e : Eqn} (seen : e ∈ basis q es) : e ∈ es :=
  List.mem_reverse.mp ((AffineRelativeBasis.select_sublist q.1 es).subset seen)

theorem strip_models {s : State} {es : Rows} (list : es ⊆ s.1) (a : Nat → Bool) :
    (s.1.Holds a ∧ s.2.eval a = true) ↔
      (strip s es).1.Holds a ∧ (strip s es).2.eval a = true ∧ es.Holds a := by
  have evals : (strip s es).2.eval a = s.2.eval a := by
    simp [strip,CNF.eval_append,marks_true]
  rw [evals]
  constructor
  · rintro ⟨full,body⟩
    exact ⟨fun e he => full _ (List.mem_filter.mp he).1,body,fun e he => full _ (list he)⟩
  · rintro ⟨rest,body,removed⟩
    refine ⟨fun e he => ?_,body⟩
    by_cases known : e ∈ es
    · exact removed e known
    · exact rest e (List.mem_filter.mpr ⟨he,by simp [known]⟩)

theorem basis_covered (s : State) (es : Rows) {p : Axes}
    (found : pack (basis (strip s es) es) = some p) :
    (∀ v ∈ p.1.vars, ∃ g ∈ Joint.groups (strip s es),v ∈ g) ∧
      (∀ v ∈ p.2.vars, ∃ g ∈ Joint.groups (strip s es),v ∈ g) := by
  have marked (e : Eqn) (used : e = pad ∨ e ∈ basis (strip s es) es) :
      ∀ v ∈ e.vars, ∃ g ∈ Joint.groups (strip s es), v ∈ g := by
    intro v hv
    rcases used with rfl | used
    · exact (List.not_mem_nil hv).elim
    have inNames : v ∈ cutNames es :=
      List.mem_flatMap.mpr ⟨e,basis_support (strip s es) es used,hv⟩
    have clause : [(v,false),(v,true)] ∈ (strip s es).2 :=
      List.mem_append_right _ (List.mem_map_of_mem inNames)
    apply Joint.groups_cover
    exact CNF.mem_vars.mpr ⟨_,List.mem_append_left _ clause,true,by simp⟩
  obtain ⟨l,r⟩ := pack_support found
  exact ⟨marked p.1 l,marked p.2 r⟩

def total (xs : List Word) : Word :=
  ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)

def target (p : Axes) : Word := (p.1.rhs,p.2.rhs)

def value (p : Axes) (a : Nat → Bool) : Word := (parity p.1.vars a,parity p.2.vars a)

def measure (p : Axes) (g : Names) (a : Nat → Bool) : Word :=
  (parity (mask p.1 g) a,parity (mask p.2 g) a)

def ask (q : State) (p : Axes) (g : Names) (bit : Word) : State :=
  ((⟨mask p.1 g,bit.1⟩ : Eqn) :: ⟨mask p.2 g,bit.2⟩ :: q.1,q.2)

theorem ask_models (q : State) (p : Axes) (g : Names) (b : Word) :
    Satisfiable (ask q p g b) ↔ ∃ a, q.1.Holds a ∧ q.2.eval a = true ∧ measure p g a = b := by
  rcases b with ⟨l,r⟩
  simp only [Satisfiable,ask,AffineSystem.Holds,List.forall_mem_cons,
    AffineEquation.Holds,measure,parity,Prod.mk.injEq]
  exact exists_congr fun _ => by tauto

theorem measure_sum {s : State} {es : Rows} {p : Axes}
    (built : pack (basis (strip s es) es) = some p) (a : Nat → Bool) :
    total ((Joint.groups (strip s es)).map fun g => measure p g a) = value p a := by
  let q := strip s es
  let gs := Joint.groups q
  obtain ⟨left,right⟩ := basis_covered s es built
  have same (g : Names) (hg : g ∈ gs) (h : Names) (hh : h ∈ gs) (v : Nat) :
      v ∈ g → v ∈ h → g = h := groups_overlap hg hh
  apply Prod.ext <;> simp only [total,value,measure,List.map_map,Function.comp_def]
  · exact sum_masks _ gs _ (groups_nodup q) same left
  · exact sum_masks _ gs _ (groups_nodup q) same right

def Plan (q : State) (p : Axes) : Prop :=
  ∃ bits : Names → Word,
    (∀ g ∈ Joint.groups q, Satisfiable (ask (Joint.packet q g) p g (bits g))) ∧
    total ((Joint.groups q).map bits) = target p

theorem plan_exact {s : State} {es : Rows} {p : Axes} (used : es ⊆ s.1)
    (built : pack (basis (strip s es) es) = some p) :
    Satisfiable s ↔ Satisfiable (Joint.nullary (strip s es)) ∧ Plan (strip s es) p := by
  classical
  let q := strip s es
  let gs := Joint.groups q
  change Satisfiable s ↔ Satisfiable (Joint.nullary q) ∧ Plan q p
  constructor
  · rintro ⟨a,source⟩
    obtain ⟨base,body,removed⟩ := (strip_models used a).mp source
    have pair := (pack_spec built a).mp ((basis_models q es a base).mpr removed)
    have parityOK : value p a = target p := Prod.ext pair.1 pair.2
    refine ⟨(Joint.split_sat q).mp ⟨a,base,body⟩ _ List.mem_cons_self,
      fun g => measure p g a,fun g _ => ?_, (measure_sum built a).trans parityOK⟩
    apply (ask_models ..).mpr
    refine ⟨a,fun e he => base e (List.mem_filter.mp he).1,?_ ,rfl⟩
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp body _ (mem_local.mp hr).1
  · rintro ⟨zero,bits,each,expected⟩
    let model (g : Names) (hg : g ∈ gs) := (ask_models ..).mp (each g hg)
    let f (g : Names) : Nat → Bool := if hg : g ∈ gs then (model g hg).choose else fun _ => false
    have localLaw (g : Names) (hg : g ∈ gs) :
        (Joint.packet q g).1.Holds (f g) ∧ (Joint.packet q g).2.eval (f g) = true ∧
          measure p g (f g) = bits g := by
      simpa only [f,dite_eq_left hg] using (model g hg).choose_spec
    obtain ⟨a,base,body,same⟩ := assignment_glue f
      (fun g hg => ⟨(localLaw g hg).1,(localLaw g hg).2.1⟩) zero
    have bitsEq : (gs.map fun g => measure p g a) = gs.map bits := by
      apply List.map_congr_left
      intro g hg
      have agree (e : Eqn) : parity (mask e g) a = parity (mask e g) (f g) := by
        unfold parity
        have eq : (mask e g).map a = (mask e g).map (f g) :=
          List.map_congr_left fun v hv => same g hg v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
        rw [eq]
      have eq : measure p g a = measure p g (f g) := Prod.ext (agree _) (agree _)
      exact eq.trans (localLaw g hg).2.2
    have sum := measure_sum built a
    rw [bitsEq,expected] at sum
    have full : p.1.Holds a ∧ p.2.Holds a :=
      ⟨congrArg Prod.fst sum.symm,congrArg Prod.snd sum.symm⟩
    exact ⟨a,(strip_models used a).mpr ⟨base,body,
      (basis_models q es a base).mp ((pack_spec built a).mpr full)⟩⟩

#print axioms pack_spec
#print axioms basis_models
#print axioms basis_covered
#print axioms measure_sum
#print axioms plan_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair
