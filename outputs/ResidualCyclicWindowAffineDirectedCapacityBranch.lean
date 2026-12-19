import ResidualCyclicWindowAffineDirectedCollectiveSolver
import ResidualAffineHallDemandsNative
import ResidualWidePairCapacityNative

/-! Substitute a nominated reading in the affine board and pass each remaining
odd equation to the existing checked capacity solver as one demand clause. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable deny deny_exact)

set_option maxRecDepth 17800
set_option maxHeartbeats 3700000

/-- Put nominated unit rows before ordinary affine rows so elimination uses the
fixed value itself as its pivot. -/
def pinned (s : State) (r : Clause Nat) : XORSAT.System := deny r ++ s.1

def hidden (s : State) (r : Clause Nat) : List Nat :=
  r.map Prod.fst ++ AffineAbsorption.hidden ((pinned s r,s.2),[])

def condition (s : State) (r : Clause Nat) : State :=
  (AffineRows.project (pinned s r) (hidden s r),GuardedPrivateEnvelope.assume s.2 r)

theorem assumptions_exact (r : Clause Nat) (a : Nat → Bool) :
    (AffineCertificate.assumptions r).eval a = true ↔ r.eval a = false := by
  refine ⟨?_,AffineCertificate.assumptions_false⟩
  intro all
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have read := (CNF.eval_eq_true_iff ..).mp all _
    (List.mem_map_of_mem (f := fun l : Literal Nat => [(l.1,!l.2)]) hl)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,bit] at read

theorem assume_exact (f : CNF Nat) (r : Clause Nat) (a : Nat → Bool) :
    (GuardedPrivateEnvelope.assume f r).eval a = true ↔ r.eval a = false ∧ f.eval a = true := by
  simp only [GuardedPrivateEnvelope.assume,CNF.eval_append,Bool.and_eq_true_iff,assumptions_exact]

private theorem reading_bit {r : Clause Nat} {a : Nat → Bool} (off : r.eval a = false)
    {l : Literal Nat} (used : l ∈ r) : a l.1 = !l.2 := by
  have row := (CNF.eval_eq_true_iff ..).mp (AffineCertificate.assumptions_false off) _
    (List.mem_map_of_mem (f := fun l : Literal Nat => [(l.1,!l.2)]) used)
  simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using row

theorem condition_exact (s : State) (r : Clause Nat) :
    Satisfiable (condition s r) ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false := by
  constructor
  · rintro ⟨a,affine,binary⟩
    obtain ⟨off,body⟩ := (assume_exact s.2 r a).mp binary
    obtain ⟨b,agrees,both⟩ := (AffineRows.project_exact (pinned s r) (hidden s r) a).mp affine
    obtain ⟨denied,original⟩ := (AffineRelativeBasis.holds_append ..).mp both
    have deniedB := (deny_exact r b).mp denied
    have same : s.2.eval b = s.2.eval a := by
      apply CNF.eval_congr
      intro v used
      by_cases pinnedName : v ∈ r.map Prod.fst
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pinnedName
        exact (reading_bit deniedB hl).trans (reading_bit off hl).symm
      · apply agrees
        simp [hidden,AffineAbsorption.hidden,used,pinnedName]
    exact ⟨b,original,same.trans body,deniedB⟩
  · rintro ⟨a,affine,binary,off⟩
    have all : (pinned s r).Holds a := (AffineRelativeBasis.holds_append ..).mpr
      ⟨(deny_exact r a).mpr off,affine⟩
    exact ⟨a,(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,all⟩,
      (assume_exact s.2 r a).mpr ⟨off,binary⟩⟩

theorem conditioned_scope {s : State} {r : Clause Nat} {e : AffineEquation Nat}
    (used : e ∈ (condition s r).1) : e.vars ⊆ s.2.vars := by
  intro v hv
  have known := (AffineRows.project_board (pinned s r) (hidden s r) e used).subset hv
  by_contra outside
  have cut : v ∈ hidden s r := List.mem_append_right _
    (List.mem_filter.mpr ⟨known,by simp [outside]⟩)
  exact (AffineRows.project_omits (pinned s r) (hidden s r) cut e used hv).elim

def demands (s : State) : CNF Nat := AffineHallDemands.demands s.1

def relaxed (s : State) : CNF Nat := s.2 ++ demands s

def exclusive (o : GuardImplicationTable.Oracle) (e : AffineEquation Nat) : Bool :=
  e.vars.all fun x => e.vars.all fun y =>
    x == y || GuardImplicationTable.precedes o (x,true) (y,false)

def ready (s : State) : Bool :=
  let o := GuardImplicationTable.build s.2
  s.1.all fun e => e.vars.isEmpty || (e.rhs && exclusive o e)

theorem demand_relaxation {s : State} {a : Nat → Bool} (board : s.1.Holds a) (body : s.2.eval a = true) :
    (relaxed s).eval a = true := by
  have hit : (demands s).eval a = true := AffineHallDemands.demand_sound _ board
  rw [relaxed,CNF.eval_append,body,hit]
  rfl

private theorem one_sum {xs : List Nat} {a : Nat → Bool} (unique : xs.Nodup)
    {v : Nat} (used : v ∈ xs) (on : a v = true) (off : ∀ x ∈ xs,x ≠ v → a x = false) :
    (xs.map a).sum = true := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp used with rfl | h
    · have eq : tail.map a = tail.map (fun _ => false) := List.map_congr_left fun y hy =>
        off y (List.mem_cons_of_mem _ hy) (fun same => apart (same ▸ hy))
      have zero (l : List Nat) : (l.map fun _ => false).sum = false := by
        induction l with
        | nil => rfl
        | cons y ys hy =>
          change false + (ys.map fun _ => false).sum = false
          rw [hy]
          rfl
      change a v + (tail.map a).sum = true
      rw [on,eq,zero]
      rfl
    · have neq : x ≠ v := fun q => apart (q.symm ▸ h)
      change a x + (tail.map a).sum = true
      rw [off x List.mem_cons_self neq,ih rest h (fun y hy => off y (List.mem_cons_of_mem _ hy))]
      rfl

theorem demand_exact_of_ready {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (noRepeats : ∀ e ∈ s.1,e.vars.Nodup) (ok : ready s = true) {a : Nat → Bool}
    (model : (relaxed s).eval a = true) : s.1.Holds a ∧ s.2.eval a = true := by
  obtain ⟨binary,needs⟩ := Bool.and_eq_true_iff.mp (by simpa only [relaxed,CNF.eval_append] using model)
  refine ⟨?_,binary⟩
  intro e used
  have setup := List.all_eq_true.mp ok e used
  rcases Bool.or_eq_true_iff.mp setup with empty | requirement
  · have gone : e.vars = [] := List.isEmpty_iff.mp empty
    by_cases odd : e.rhs = true
    · have listed : (AffineHallDemands.positiveDemand e) ∈ demands s :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨used,odd⟩)
      have hit := (CNF.eval_eq_true_iff ..).mp needs _ listed
      simp [AffineHallDemands.positiveDemand,gone] at hit
    · have rhs : e.rhs = false := Bool.eq_false_iff.mpr odd
      rw [AffineEquation.Holds,gone,rhs]
      rfl
  · obtain ⟨odd,mutex⟩ := Bool.and_eq_true_iff.mp requirement
    have r : AffineHallDemands.positiveDemand e ∈ demands s :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨used,odd⟩)
    obtain ⟨l,offered,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp needs _ r)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp offered
    change (e.vars.map a).sum = e.rhs
    rw [odd]
    apply one_sum (noRepeats e used) hv bit
    intro x hx distinct
    have checked := List.all_eq_true.mp (List.all_eq_true.mp mutex v hv) x hx
    have implication := (Bool.or_eq_true_iff.mp checked).resolve_left fun equal =>
      distinct ((beq_iff_eq.mp equal).symm)
    have rule := (GuardImplicationTable.precedes_exact thin (v,true) (x,false)).mp implication
    exact (Literal.eval_eq_true_iff ..).mp (rule a binary ((Literal.eval_eq_true_iff ..).mpr bit))

def decideOn (q : State) : Option Bool :=
  match WidePairSupport.Capacity.inspect (relaxed q) with
  | some true => if ready q then some true else none
  | answer => answer

def decideDenied (s : State) (r : Clause Nat) : Option Bool := decideOn (condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false := by
  let q := condition s r
  have w : ∀ c ∈ q.2,c.length ≤ 2 := GuardedPrivateEnvelope.assume_width thin r
  have unique : ∀ e ∈ q.1,e.vars.Nodup := fun e h =>
    ((AffineRows.project_board (pinned s r) (hidden s r) e h)).nodup (XORSAT.nodup_labels _)
  cases seen : WidePairSupport.Capacity.inspect (relaxed q) with
  | none => simp [decideDenied,decideOn,q,seen] at hit
  | some verdict =>
    cases verdict
    · have eq : b = false := (Option.some.inj (by simpa [decideDenied,decideOn,q,seen] using hit)).symm
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      intro found
      obtain ⟨a,board,body⟩ := (condition_exact s r).mpr found
      exact Bool.false_ne_true ((WidePairSupport.Capacity.inspect_exact seen).mpr
        ⟨a,demand_relaxation board body⟩)
    · by_cases accepted : ready q = true
      · have eq : b = true := (Option.some.inj (by simpa [decideDenied,decideOn,q,seen,accepted] using hit)).symm
        subst b
        refine ⟨fun _ => ?_,fun _ => rfl⟩
        obtain ⟨a,model⟩ := (WidePairSupport.Capacity.inspect_exact seen).mp rfl
        obtain ⟨board,body⟩ := demand_exact_of_ready w unique accepted model
        exact (condition_exact s r).mp ⟨a,board,body⟩
      · simp [decideDenied,decideOn,q,seen,accepted] at hit

#print axioms condition_exact
#print axioms conditioned_scope
#print axioms demand_exact_of_ready
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch
