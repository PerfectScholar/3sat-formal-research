
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeComponentsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open TwoTerminal (Names mem_local)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15500

def marks (vs : Names) : CNF Nat := vs.map fun v => [(v,false),(v,true)]

def without (s : State) (e : Eqn) : State :=
  (s.1.filter fun r => decide (r ≠ e), s.2 ++ marks e.vars)

def mask (e : Eqn) (g : Names) : Names := e.vars.filter g.contains

def parity (vs : Names) (a : Nat → Bool) : Bool := (vs.map a).sum

def ask (q : State) (vs : Names) (bit : Bool) : State :=
  ((⟨vs,bit⟩ : Eqn) :: q.1,q.2)

def Plan (q : State) (e : Eqn) (gs : List Names) (want : Bool) : Prop :=
  ∃ bits : Names → Bool,
    (∀ g ∈ gs, Satisfiable (ask (Joint.packet q g) (mask e g) (bits g))) ∧
    (gs.map bits).sum = want

theorem marks_true (vs : Names) (a : Nat → Bool) : (marks vs).eval a = true := by
  apply (CNF.eval_map_eq_true_iff ..).mpr
  intro v _
  cases h : a v <;> simp [Clause.eval_cons,Literal.eval,h]

theorem without_models {s : State} {e : Eqn} (used : e ∈ s.1) (a : Nat → Bool) :
    (s.1.Holds a ∧ s.2.eval a = true) ↔
      (without s e).1.Holds a ∧ (without s e).2.eval a = true ∧ parity e.vars a = e.rhs := by
  have evals : (without s e).2.eval a = s.2.eval a := by
    simp [without,CNF.eval_append,marks_true]
  rw [evals]
  constructor
  · rintro ⟨rows,body⟩
    exact ⟨fun r hr => rows r (List.mem_filter.mp hr).1,body,rows e used⟩
  · rintro ⟨rest,body,bridge⟩
    refine ⟨fun r hr => ?_,body⟩
    by_cases yes : r = e
    · exact yes ▸ bridge
    · exact rest r (List.mem_filter.mpr ⟨hr,decide_eq_true yes⟩)

theorem ask_sat (q : State) (vs : Names) (bit : Bool) :
    Satisfiable (ask q vs bit) ↔ ∃ a, q.1.Holds a ∧ q.2.eval a = true ∧ parity vs a = bit := by
  simp only [Satisfiable,ask,AffineSystem.Holds,List.forall_mem_cons,AffineEquation.Holds,parity]
  exact exists_congr fun _ => by tauto

theorem groups_nodup (q : State) : (Joint.groups q).Nodup :=
  TwoTerminal.SignedIncidence.Components.discover_nodup _

theorem groups_overlap {q : State} {g h : Names} (hg : g ∈ Joint.groups q)
    (hh : h ∈ Joint.groups q) {v : Nat} (u : v ∈ g) (w : v ∈ h) : g = h :=
  overlapping_components hg hh u w

theorem bridge_covered (s : State) (e : Eqn) {v : Nat} (hv : v ∈ e.vars) :
    ∃ g ∈ Joint.groups (without s e), v ∈ g := by
  apply Joint.groups_cover
  have marked : [(v,false),(v,true)] ∈ (without s e).2 :=
    List.mem_append_right _ (List.mem_map_of_mem hv)
  exact CNF.mem_vars.mpr ⟨_,List.mem_append_left _ marked,true,by simp⟩

private theorem parity_partition (vs g : Names) (a : Nat → Bool) :
    parity vs a = parity (vs.filter g.contains) a + parity (vs.filter fun v => !g.contains v) a := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    by_cases inside : x ∈ g <;> simp [parity,inside] at ih ⊢ <;> rw [ih] <;> ac_rfl

private theorem filter_separate {vs g h : Names} (disjoint : ∀ v ∈ h, v ∉ g) :
    ((vs.filter fun v => !g.contains v).filter h.contains) = vs.filter h.contains := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  cases on : h.contains v
  · simp
  · have off := disjoint v (List.contains_iff_mem.mp on)
    simp [off]

theorem sum_masks (vs : Names) (gs : List Names) (a : Nat → Bool)
    (distinct : gs.Nodup)
    (same : ∀ g ∈ gs, ∀ h ∈ gs, ∀ v ∈ g, v ∈ h → g = h)
    (cover : ∀ v ∈ vs, ∃ g ∈ gs,v ∈ g) :
    ((gs.map fun g => parity (vs.filter g.contains) a).sum) = parity vs a := by
  induction gs generalizing vs with
  | nil =>
    have none : vs = [] := by
      by_contra h
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨g,hg,_⟩ := cover v hv
      exact List.not_mem_nil hg
    subst vs
    rfl
  | cons g gs ih =>
    let rest := vs.filter fun v => !g.contains v
    obtain ⟨new,tail⟩ := List.nodup_cons.mp distinct
    have tailCover (v : Nat) (hv : v ∈ rest) : ∃ h ∈ gs, v ∈ h := by
      obtain ⟨inV,nog⟩ := List.mem_filter.mp hv
      obtain ⟨h,listed,inside⟩ := cover v inV
      rcases List.mem_cons.mp listed with rfl | chosen
      · simp [inside] at nog
      · exact ⟨h,chosen,inside⟩
    have agrees : List.map (fun h => parity (rest.filter h.contains) a) gs =
        List.map (fun h => parity (vs.filter h.contains) a) gs := by
      apply List.map_congr_left
      intro h used
      have off (v : Nat) (hv : v ∈ h) (bad : v ∈ g) : False :=
        new ((same g List.mem_cons_self h (List.mem_cons_of_mem _ used) v bad hv).symm ▸ used)
      rw [show rest.filter h.contains = vs.filter h.contains from filter_separate off]
    have smaller := ih rest tail
      (fun h hh j hj => same h (List.mem_cons_of_mem _ hh) j (List.mem_cons_of_mem _ hj)) tailCover
    rw [agrees] at smaller
    rw [List.map_cons,List.sum_cons,smaller]
    exact (parity_partition vs g a).symm

theorem assignment_glue {q : State} (f : Names → Nat → Bool)
    (rules : ∀ g ∈ Joint.groups q, (Joint.packet q g).1.Holds (f g) ∧ (Joint.packet q g).2.eval (f g) = true)
    (empty : Satisfiable (Joint.nullary q)) :
    ∃ a, q.1.Holds a ∧ q.2.eval a = true ∧
      ∀ g ∈ Joint.groups q, ∀ v ∈ g, a v = f g v := by
  classical
  let live (v : Nat) := ∃ g ∈ Joint.groups q,v ∈ g
  let a (v : Nat) := if h : live v then f h.choose v else false
  have eq (g : Names) (hg : g ∈ Joint.groups q) (v : Nat) (vIn : v ∈ g) : a v = f g v := by
    have seen : live v := ⟨g,hg,vIn⟩
    have exactGroup := groups_overlap seen.choose_spec.1 hg seen.choose_spec.2 vIn
    simp only [a,dite_eq_left seen,exactGroup]
  obtain ⟨base,zero,zeroBody⟩ := empty
  refine ⟨a,?_,(CNF.eval_eq_true_iff ..).mpr ?_,eq⟩
  · intro e used
    by_cases blank : e.vars = []
    · have localEq : e ∈ (Joint.nullary q).1 := List.mem_filter.mpr ⟨used,by simp [blank]⟩
      simpa only [AffineEquation.Holds,blank,List.map_nil] using zero e localEq
    · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ blank
      have tagged : Joint.tag e.vars ∈ Joint.scaffold q :=
        List.mem_append_right _ (List.mem_map_of_mem used)
      have mapped (x : Nat) (hx : x ∈ e.vars) : x ∈ (Joint.tag e.vars).map Prod.fst :=
        List.mem_map_of_mem (List.mem_map_of_mem hx : (x,true) ∈ Joint.tag e.vars)
      have liveV := CNF.mem_vars.mpr ⟨_,tagged,true,List.mem_map_of_mem hv⟩
      obtain ⟨g,hg,inside⟩ := Joint.groups_cover q liveV
      have same := List.map_congr_left (g := f g) fun x hx =>
        eq g hg x (Joint.group_respects hg _ tagged v (mapped v hv) x (mapped x hx) inside)
      have pkt : e ∈ (Joint.packet q g).1 :=
        List.mem_filter.mpr ⟨used,List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inside⟩⟩
      change (e.vars.map a).sum = e.rhs
      rw [same]
      exact (rules g hg).1 e pkt
  · intro r used
    by_cases blank : r = []
    · subst r
      exact (CNF.eval_eq_true_iff ..).mp zeroBody [] (List.mem_filter.mpr ⟨used,rfl⟩)
    · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ blank
      have tagged : r ∈ Joint.scaffold q := List.mem_append_left _ used
      have liveV := CNF.mem_vars.mpr ⟨r,tagged,l.2,l.eta ▸ hl⟩
      obtain ⟨g,hg,inside⟩ := Joint.groups_cover q liveV
      have same : r.eval a = r.eval (f g) := Clause.eval_congr fun x hx =>
        eq g hg x.1 (Joint.group_respects hg r tagged l.1 (List.mem_map_of_mem hl)
          x.1 (List.mem_map_of_mem hx) inside)
      rw [same]
      exact (CNF.eval_eq_true_iff ..).mp (rules g hg).2 r (mem_local.mpr ⟨used,l,hl,inside⟩)

theorem local_plan_exact {s : State} {e : Eqn} (used : e ∈ s.1) :
    let q := without s e
    Satisfiable s ↔ Satisfiable (Joint.nullary q) ∧ Plan q e (Joint.groups q) e.rhs := by
  classical
  let q := without s e
  let gs := Joint.groups q
  change Satisfiable s ↔ Satisfiable (Joint.nullary q) ∧ Plan q e gs e.rhs
  have sum (a : Nat → Bool) : (gs.map fun g => parity (mask e g) a).sum = parity e.vars a :=
    sum_masks e.vars gs a (groups_nodup q) (fun _ hg _ hh _ => groups_overlap hg hh) (fun _ => bridge_covered s e)
  constructor
  · rintro ⟨a,models⟩
    obtain ⟨base,body,pin⟩ := (without_models used a).mp models
    refine ⟨(Joint.split_sat q).mp ⟨a,base,body⟩ _ List.mem_cons_self,
      fun g => parity (mask e g) a,fun g hg => ?_,(sum a).trans pin⟩
    exact (ask_sat ..).mpr ⟨a,fun r hr => base r (List.mem_filter.mp hr).1,
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp body _ (mem_local.mp hr).1,rfl⟩
  · rintro ⟨zero,bits,each,eq⟩
    let model (g : Names) (used : g ∈ gs) := (ask_sat ..).mp (each g used)
    let f (g : Names) : Nat → Bool := if h : g ∈ gs then (model g h).choose else fun _ => false
    have law (g : Names) (hg : g ∈ gs) :
        (Joint.packet q g).1.Holds (f g) ∧ (Joint.packet q g).2.eval (f g) = true ∧
          parity (mask e g) (f g) = bits g := by
      simpa only [f,dite_eq_left hg] using (model g hg).choose_spec
    obtain ⟨a,base,body,agreement⟩ := assignment_glue f (fun g hg => ⟨(law g hg).1,(law g hg).2.1⟩) zero
    have same : (gs.map fun g => parity (mask e g) a) = gs.map bits := by
      apply List.map_congr_left
      intro g hg
      have maps : List.map a (mask e g) = List.map (f g) (mask e g) :=
        List.map_congr_left (fun v hv => agreement g hg v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2))
      change (List.map a (mask e g)).sum = bits g
      rw [maps]
      exact (law g hg).2.2
    have tally := sum a
    rw [same,eq] at tally
    exact ⟨a,(without_models used a).mpr ⟨base,body,tally.symm⟩⟩

#print axioms without_models
#print axioms sum_masks
#print axioms local_plan_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
