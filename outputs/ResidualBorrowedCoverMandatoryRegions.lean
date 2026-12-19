import ResidualBorrowedCoverPairProjectionsSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1200000

def omissions (b : Block) (live : Marks) : Mode :=
  (b.2.2.filter fun m => !live.contains m).map fun m => (m,false)

def restrictBlock (b : Block) (live : Marks) : Block :=
  (b.1,restrictJobs b.2.1 (omissions b live),b.2.2)

def forced (b : Block) : Marks := b.2.2.filter fun m => !feasible b [(m,false)]

def flags (b : Block) (live : Marks) : Marks := forced (restrictBlock b live)

def IntersectionClosed (b : Block) : Prop :=
  ∀ a ∈ Fiber b,∀ c ∈ Fiber b,(fun i => a i && c i) ∈ Fiber b

theorem restriction_scope {b : Block} (scope : Scoped b) (live : Marks) : Scoped (restrictBlock b live) :=
  fun j hj => scope j (List.mem_filter.mp hj).1

theorem restricted_full_iff {b : Block} {live : Marks} {ps : List Job} :
    Full b.1 (restrictBlock b live).2.1 ps ↔
      Full b.1 b.2.1 ps ∧ ∀ m ∈ b.2.2,m.1 ∈ ps → m ∈ live := by
  constructor
  · intro full
    refine ⟨⟨fun _ h => (List.mem_filter.mp (full.available h)).1,full.leftUnique,full.rightUnique,full.count⟩,?_⟩
    intro m hm used
    by_contra off
    have pin : (m,false) ∈ omissions b live :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hm,by simp [off]⟩)
    have check := List.all_eq_true.mp (List.mem_filter.mp (full.available used)).2 _ pin
    simp [restrictJob] at check
  · rintro ⟨full,allowed⟩
    refine restricted_full_from _ full ?_
    intro s hs
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    obtain ⟨used,negative⟩ := List.mem_filter.mp hm
    have absent : m ∉ live := by simpa using negative
    simp only [Bool.false_eq_true,false_iff]
    exact fun h => absent (allowed m used h)

theorem feasible_scope_exact {b : Block} (scope : Scoped b) (mode : Mode) :
    feasible b mode = true ↔ ∃ ps, Full b.1 (restrictJobs b.2.1 mode) ps :=
  reaches_exact (fun j hj => scope j (List.mem_filter.mp hj).1)

theorem empty_feasible {b : Block} (scope : Scoped b) :
    feasible b [] = true ↔ ∃ ps,Full b.1 b.2.1 ps := by
  have same : restrictJobs b.2.1 [] = b.2.1 := List.filter_eq_self.mpr (by simp)
  rw [feasible_scope_exact scope,same]

private theorem false_feasible {b : Block} (scope : Scoped b) (m : Mark) :
    feasible b [(m,false)] = true ↔ ∃ ps,Full b.1 b.2.1 ps ∧ m.1 ∉ ps := by
  rw [feasible_scope_exact scope]
  constructor
  · rintro ⟨ps,found⟩
    refine ⟨ps,⟨fun _ h => (List.mem_filter.mp (found.available h)).1,
      found.leftUnique,found.rightUnique,found.count⟩,?_⟩
    intro used
    have test := (List.mem_filter.mp (found.available used)).2
    simp [restrictJob] at test
  · rintro ⟨ps,found,absent⟩
    exact ⟨ps,restricted_full_from _ found (by simp [Realizes,absent])⟩

theorem forced_exact {b : Block} (scope : Scoped b) {m : Mark} (live : m ∈ b.2.2) :
    m ∈ forced b ↔ ∀ ps, Full b.1 b.2.1 ps → m.1 ∈ ps := by
  classical
  constructor
  · intro found ps exact
    have cut := (List.mem_filter.mp found).2
    by_contra off
    have yes := (false_feasible scope m).mpr ⟨ps,exact,off⟩
    simp [yes] at cut
  · intro always
    apply List.mem_filter.mpr
    refine ⟨live,?_⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    have yes : feasible b [(m,false)] = true := by simpa using no
    obtain ⟨ps,match',miss⟩ := (false_feasible scope m).mp yes
    exact miss (always ps match')

theorem forced_sub {b : Block} : forced b ⊆ b.2.2 :=
  fun _ h => (List.mem_filter.mp h).1

private theorem fiber_under_omissions {b : Block} {live : Marks} (v : Observation b) :
    v ∈ Fiber (restrictBlock b live) ↔
      v ∈ Fiber b ∧ ∀ i : Fin b.2.2.length,b.2.2[i.val] ∉ live → v i = false := by
  constructor
  · rintro ⟨ps,full,reads⟩
    obtain ⟨pure,kept⟩ := (restricted_full_iff (b := b) (live := live)).mp full
    refine ⟨⟨ps,pure,reads⟩,fun i off => Bool.eq_false_of_not_eq_true fun yes => ?_⟩
    exact off (kept _ (List.getElem_mem i.isLt) ((reads i).mp yes))
  · rintro ⟨⟨ps,full,reads⟩,off⟩
    refine ⟨ps,(restricted_full_iff (b := b) (live := live)).mpr ⟨full,?_⟩,reads⟩
    intro m hm used
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    by_contra removed
    exact Bool.false_ne_true ((off ⟨i,hi⟩ removed).symm.trans ((reads ⟨i,hi⟩).mpr used))

theorem intersection_restriction {b : Block} (closed : IntersectionClosed b) (live : Marks) :
    IntersectionClosed (restrictBlock b live) := by
  intro a ha c hc
  obtain ⟨insideA,offA⟩ := (fiber_under_omissions (b := b) (live := live) a).mp ha
  obtain ⟨insideC,_⟩ := (fiber_under_omissions (b := b) (live := live) c).mp hc
  refine (fiber_under_omissions (b := b) (live := live) (fun i => a i && c i)).mpr ⟨closed a insideA c insideC,?_⟩
  intro i off
  simp [offA i off]

private theorem finite_intersection_has_least {I : Type} [Fintype I] (r : Set (I → Bool))
    (nonempty : r.Nonempty) (closed : ∀ a ∈ r,∀ c ∈ r,(fun i => a i && c i) ∈ r)
    (wanted : I → Bool) (mandatory : ∀ i,wanted i = true ↔ ∀ a ∈ r,a i = true) :
    wanted ∈ r := by
  classical
  have witness (s : Finset I) : ∃ a ∈ r,∀ i ∈ s,a i = wanted i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a,ha⟩ := nonempty
      exact ⟨a,ha,by simp⟩
    | @insert i s fresh ih =>
      obtain ⟨a,ha,agree⟩ := ih
      by_cases essential : wanted i = true
      · exact ⟨a,ha,fun j hj => (Finset.mem_insert.mp hj).elim
          (fun eq => eq.symm ▸ ((mandatory i).mp essential a ha).trans essential.symm) (agree j)⟩
      · have off : wanted i = false := Bool.eq_false_of_not_eq_true essential
        have pick : ∃ b ∈ r,b i = false := by
          by_contra missing
          apply essential
          apply (mandatory i).mpr
          intro c hc
          exact Bool.eq_true_of_not_eq_false (fun neg => missing ⟨c,hc,neg⟩)
        obtain ⟨b,hb,now⟩ := pick
        refine ⟨fun j => a j && b j,closed a ha b hb,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | already
        · simp [now,off]
        · by_cases safe : wanted j = true
          · simp [agree j already,(mandatory j).mp safe b hb,safe]
          · simp [agree j already,Bool.eq_false_of_not_eq_true safe]
  obtain ⟨a,ha,all⟩ := witness Finset.univ
  have same : a = wanted := funext fun i => all i (Finset.mem_univ i)
  exact same ▸ ha

theorem mandatory_fiber {b : Block} (scope : Scoped b) (closed : IntersectionClosed b)
    (possible : feasible b [] = true) :
    (fun i : Fin b.2.2.length => (forced b).contains (b.2.2[i.val])) ∈ Fiber b := by
  obtain ⟨ps,full⟩ := (empty_feasible scope).mp possible
  have inhabited : (Fiber b).Nonempty :=
    ⟨fun i => ps.contains b.2.2[i.val].1,⟨ps,full,fun _ => List.contains_iff_mem⟩⟩
  apply finite_intersection_has_least (Fiber b) inhabited closed
  intro i
  rw [List.contains_iff_mem,forced_exact scope (List.getElem_mem i.isLt)]
  constructor
  · intro all v hv
    obtain ⟨w,had,flags⟩ := hv
    exact (flags i).mpr (all w had)
  · intro all w hw
    let f (j : Fin b.2.2.length) := w.contains b.2.2[j.val].1
    exact List.contains_iff_mem.mp (all f ⟨w,hw,fun _ => List.contains_iff_mem⟩)

theorem nonleast_detects_nonintersection {b : Block} (scope : Scoped b)
    (possible : feasible b [] = true)
    (fails : (fun i : Fin b.2.2.length => (forced b).contains (b.2.2[i.val])) ∉ Fiber b) :
    ¬ IntersectionClosed b := fun closed => fails (mandatory_fiber scope closed possible)

#print axioms restricted_full_iff
#print axioms forced_exact
#print axioms intersection_restriction
#print axioms mandatory_fiber
#print axioms nonleast_detects_nonintersection

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory
