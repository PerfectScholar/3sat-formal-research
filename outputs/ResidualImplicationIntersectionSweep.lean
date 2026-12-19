import ResidualImplicationIntersection
import ResidualImplicationSweep

/-! Run the complete rectangle search when the existing equal-neighborhood pass has no proposal. -/
namespace CanonicalResidual.ImplicationIntersection.Sweep

open Cslib.Logic.PL SharedImplication

abbrev State := ImplicationDiscovery.Sweep.State

def tryRectangle (s : State) : Option (CNF Nat) :=
  (find (ImplicationDiscovery.read s.2)).elim none fun b =>
    (findCenter s).map fun z => output (plan s.2 b z)

def step (s : State) : CNF Nat :=
  match ImplicationDiscovery.Sweep.tryGroup s with
  | some g => g
  | none =>
    match tryRectangle s with
    | some g => g
    | none => JointPhaseSelection.step s.2

def advance (s : State) : State := (s.1,step s)

def stopped (s : State) : Prop := ImplicationDiscovery.Sweep.stopped s ∧ tryRectangle s = none

private theorem chosen_plan {s : State} {b : Block} {z : Nat}
    (block : find (ImplicationDiscovery.read s.2) = some b) (center : findCenter s = some z) :
    tryFactor (plan s.2 b z) = some (output (plan s.2 b z)) := by
  have unused : z ∉ s.2.vars := by
    have test := List.find?_some (p := fun v => !(s.2.vars.contains v)) center
    simpa using test
  have no : z ∉ (original (plan s.2 b z)).vars := by
    intro hz
    have member := List.mem_toFinset.mpr hz
    change z ∈ (original (ImplicationDiscovery.splitPlan s.2 (inBlock b) z)).vars.toFinset at member
    rw [ImplicationDiscovery.split_vars] at member
    exact unused (List.mem_toFinset.mp member)
  have free := (fresh_iff_original (plan s.2 b z)).mpr no
  obtain ⟨shape,gain⟩ := plan_ready (find_sound block) z
  simp only [tryFactor,shape,free,gain,Bool.and_self,ite_true]

theorem tryRectangle_spec {s : State} {g : CNF Nat} (h : tryRectangle s = some g) :
    ∃ b z, find (ImplicationDiscovery.read s.2) = some b ∧ findCenter s = some z ∧
      tryFactor (plan s.2 b z) = some g := by
  cases block : find (ImplicationDiscovery.read s.2) with
  | none => simp [tryRectangle,block] at h
  | some b =>
    cases center : findCenter s with
    | none => simp [tryRectangle,block,center] at h
    | some z =>
      have emitted : some (output (plan s.2 b z)) = some g := by
        simpa only [tryRectangle,block,center,Option.elim_some,Option.map_some] using h
      exact ⟨b,z,rfl,rfl,(chosen_plan block center).trans emitted⟩

theorem tryRectangle_projection {s : State} {g : CNF Nat} (h : tryRectangle s = some g) :
    ∃ z, ∀ a : Nat → Bool, s.2.eval a = true ↔
      ∃ v : Bool, g.eval (Function.update a z v) = true := by
  obtain ⟨b,z,_,_,hit⟩ := tryRectangle_spec h
  refine ⟨z,fun a => ?_⟩
  have name : (plan s.2 b z).2.2 = z := rfl
  have projects := accepted_projection hit a
  rw [name] at projects
  simpa only [plan,ImplicationDiscovery.split_eval] using projects

theorem tryRectangle_none {f current : CNF Nat} (h : potential current ≤ potential f) :
    tryRectangle (potential f,current) = none ↔ find (ImplicationDiscovery.read current) = none := by
  cases block : find (ImplicationDiscovery.read current) with
  | none => simp [tryRectangle,block]
  | some b =>
    obtain ⟨z,center,_,_,_⟩ := findCenter_reserved f current h
    simp [tryRectangle,block,center]

private theorem old_pick_has_block {f : CNF Nat} {u : Nat} (h : ImplicationDiscovery.pick f = some u) :
    ∃ b : Block, Profitable (ImplicationDiscovery.read f) b := by
  let es := ImplicationDiscovery.block (f,u)
  obtain ⟨units,gain⟩ := ImplicationDiscovery.pick_spec h
  have count : es.dedup.length = (sources es).length * (targets es).length := of_decide_eq_true units
  have cheap : (sources es).length + (targets es).length < es.dedup.length := of_decide_eq_true gain
  refine ⟨(sources es,targets es),List.nodup_dedup _,List.nodup_dedup _,?_,cheap.trans_eq count⟩
  intro x hx y hy
  have member : (x,y) ∈ es :=
    (complete_members units _).mpr (mem_rectangle.mpr ⟨hx,hy⟩)
  exact (ImplicationDiscovery.mem_block.mp member).1

theorem stopped_iff {f current : CNF Nat} (h : potential current ≤ potential f) :
    stopped (potential f,current) ↔
      (¬ ∃ b : Block, Profitable (ImplicationDiscovery.read current) b) ∧ JointPhaseSelection.fixed current := by
  rw [stopped,ImplicationDiscovery.Sweep.stopped_iff h,tryRectangle_none h,find_none]
  constructor
  · exact fun ⟨⟨_,fixed⟩,no⟩ => ⟨no,fixed⟩
  · rintro ⟨no,fixed⟩
    refine ⟨⟨?_,fixed⟩,no⟩
    cases chosen : ImplicationDiscovery.pick current with
    | none => rfl
    | some u => exact (no (old_pick_has_block chosen)).elim

private theorem step_choice (s : State) :
    (step s = ImplicationDiscovery.Sweep.step s ∧
      (ImplicationDiscovery.Sweep.stopped s → tryRectangle s = none)) ∨
      tryRectangle s = some (step s) := by
  cases old : ImplicationDiscovery.Sweep.tryGroup s with
  | some g =>
    refine Or.inl ⟨by simp [step,old,ImplicationDiscovery.Sweep.step],?_⟩
    intro quiet
    have absurd : (some g : Option (CNF Nat)) = none := old.symm.trans quiet.1
    simp at absurd
  | none =>
    cases new : tryRectangle s with
    | none => exact Or.inl ⟨by simp [step,old,new,ImplicationDiscovery.Sweep.step],fun _ => rfl⟩
    | some g => simp [step,old,new]

theorem stopped_advance {s : State} (h : stopped s) : advance s = s := by
  have keep := JointPhaseSelection.step_stops h.1.2
  simp [advance,step,h.1.1,h.2,keep]

theorem step_decreases {s : State} (h : ¬ stopped s) : potential (step s) < potential s.2 := by
  rcases step_choice s with ⟨same,quiet⟩ | hit
  · have active : ¬ ImplicationDiscovery.Sweep.stopped s := fun old => h ⟨old,quiet old⟩
    rw [same]
    exact ImplicationDiscovery.Sweep.step_decreases active
  · obtain ⟨b,z,_,_,accepted⟩ := tryRectangle_spec hit
    exact (accepted_decreases accepted).trans_eq
      (ImplicationDiscovery.split_potential s.2 (inBlock b) z)

theorem step_rows (s : State) : (step s).length ≤ s.2.length := by
  rcases step_choice s with ⟨same,_⟩ | hit
  · rw [same]
    exact ImplicationDiscovery.Sweep.step_rows s
  · obtain ⟨b,z,_,_,accepted⟩ := tryRectangle_spec hit
    exact (accepted_length accepted).le.trans_eq (ImplicationDiscovery.split_length s.2 (inBlock b) z)

theorem step_sat (s : State) : (step s).Satisfiable ↔ s.2.Satisfiable := by
  rcases step_choice s with ⟨same,_⟩ | hit
  · rw [same]
    exact ImplicationDiscovery.Sweep.step_sat s
  · obtain ⟨z,projects⟩ := tryRectangle_projection hit
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(projects a).mpr ⟨a z,by simpa only [Function.update_eq_self] using ha⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨v,hv⟩ := (projects a).mp ha
      exact ⟨_,hv⟩

theorem step_ancestry (f current : CNF Nat) (old : ∀ r ∈ current, r.Subperm (reserve f).flatten) :
    ∀ r ∈ step (potential f,current), r.Subperm (reserve f).flatten := by
  rcases step_choice (potential f,current) with ⟨same,_⟩ | hit
  · rw [same]
    exact ImplicationDiscovery.Sweep.step_ancestry f current old
  · obtain ⟨b,z,_,name,accepted⟩ := tryRectangle_spec hit
    have within : z ≤ potential f := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some name))
    exact accepted_ancestry accepted (ImplicationDiscovery.split_ancestry current (inBlock b) z old)
      (reserve_contains within true) (reserve_contains within false)

def stateAt (f : CNF Nat) (k : Nat) : State := advance^[k] (potential f,f)
def prepare (f : CNF Nat) : CNF Nat := (stateAt f (potential f)).2

theorem state_succ (f : CNF Nat) (k : Nat) : stateAt f (k+1) = advance (stateAt f k) := by
  rw [stateAt,Function.iterate_succ_apply',stateAt]

theorem state_budget (f : CNF Nat) (k : Nat) : (stateAt f k).1 = potential f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ]; exact ih

theorem state_rank (f : CNF Nat) (k : Nat) : potential (stateAt f k).2 ≤ potential f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [state_succ]
    by_cases done : stopped (stateAt f k)
    · rwa [stopped_advance done]
    · exact (step_decreases done).le.trans ih

theorem state_sat (f : CNF Nat) (k : Nat) : (stateAt f k).2.Satisfiable ↔ f.Satisfiable := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ]; exact (step_sat (stateAt f k)).trans ih

private theorem iterate_stopped (n : Nat) (s : State) (fuel : potential s.2 ≤ n) :
    stopped (advance^[n] s) := by
  induction n generalizing s with
  | zero =>
    change stopped s
    by_contra active
    have := step_decreases active
    omega
  | succ n ih =>
    by_cases done : stopped s
    · rwa [Function.iterate_fixed (stopped_advance done) (n+1)]
    · rw [Function.iterate_succ_apply]
      apply ih
      have := step_decreases done
      change potential (step s) ≤ n
      omega

theorem prepare_fixed (f : CNF Nat) :
    (¬ ∃ b : Block, Profitable (ImplicationDiscovery.read (prepare f)) b) ∧
      JointPhaseSelection.fixed (prepare f) := by
  have h := iterate_stopped (potential f) (potential f,f) le_rfl
  change stopped (stateAt f (potential f)) at h
  have fuse : stateAt f (potential f) = (potential f,prepare f) := Prod.ext (state_budget f _) rfl
  rw [fuse] at h
  exact (stopped_iff (state_rank f _)).mp h

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  state_sat f (potential f)

theorem prepare_common_bound (f : CNF Nat) {x y : Nat} (apart : x ≠ y) :
    (common (ImplicationDiscovery.read (prepare f),(x,y))).length ≤ 2 ∧
      (common (flip (ImplicationDiscovery.read (prepare f)),(x,y))).length ≤ 2 :=
  common_bound_at_fixed (prepare_fixed f).1 apart

theorem prepare_eq_of_no_edges {f : CNF Nat} (empty : ImplicationDiscovery.read f = [])
    (old : JointPhaseSelection.fixed f) : prepare f = f := by
  have missing : find (ImplicationDiscovery.read f) = none :=
    (congrArg find empty).trans (rfl : find [] = none)
  have done : stopped (potential f,f) := (stopped_iff (f := f) le_rfl).mpr
    ⟨(find_none _).mp missing,old⟩
  unfold prepare stateAt
  rw [Function.iterate_fixed (stopped_advance done)]

end CanonicalResidual.ImplicationIntersection.Sweep

#print axioms CanonicalResidual.ImplicationIntersection.Sweep.tryRectangle_projection
#print axioms CanonicalResidual.ImplicationIntersection.Sweep.prepare_fixed
#print axioms CanonicalResidual.ImplicationIntersection.Sweep.prepare_sat
#print axioms CanonicalResidual.ImplicationIntersection.Sweep.prepare_common_bound
#print axioms CanonicalResidual.ImplicationIntersection.Sweep.prepare_eq_of_no_edges
