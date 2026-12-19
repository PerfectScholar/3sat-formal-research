import ResidualBorrowedCoverMatchingRegionsSolver
import CslibFrontier.Logics.Propositional.CNF.Majority

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString
open CanonicalResidual.OrientedLinkBatch
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

abbrev Block := List Clause' × (List Job × Marks)

def fullMode (ms : Marks) (a : Nat → Bool) : Mode :=
  ms.map fun m => (m,a m.2)

def unary (m : Mark) : List Mode := [[(m,false)],[(m,true)]]

def binary (x y : Mark) : List Mode :=
  if x.2 < y.2 then phases.map fun (b,c) => [(x,b),(y,c)] else []

def probes (ms : Marks) : List Mode :=
  [] :: ms.flatMap fun x => unary x ++ ms.flatMap (binary x)

def feasible (b : Block) (mode : Mode) : Bool :=
  reaches b.1.length (restrictJobs b.2.1 mode)

def clauses (b : Block) : Rows :=
  ((probes b.2.2).filter fun mode => !feasible b mode).map denies

def trial (b : Block) (a : Nat → Bool) : List Job :=
  maximum (restrictJobs b.2.1 (fullMode b.2.2 a))

def marksCovered (b : Block) : Prop := ∀ m ∈ b.2.2,m.1 ∈ b.2.1

def Scoped (b : Block) : Prop := InScope b.1 b.2.1

abbrev Observation (b : Block) := Fin b.2.2.length → Bool

def restrictTo (b : Block) (a : Nat → Bool) : Observation b :=
  fun i => a (b.2.2[i.val]).2

def Fiber (b : Block) : Set (Observation b) :=
  {v | ∃ ps, Full b.1 b.2.1 ps ∧ ∀ i : Fin b.2.2.length, v i = true ↔ (b.2.2[i.val]).1 ∈ ps}

def MajorityClosed (b : Block) : Prop :=
  Cslib.Logic.IsPolymorphism (Cslib.majority 3) (Fiber b)

theorem probe_short {ms : Marks} {mode : Mode} (h : mode ∈ probes ms) :
    mode.length ≤ 2 ∧ ∀ s ∈ mode,s.1 ∈ ms := by
  rcases List.mem_cons.mp h with rfl | used
  · simp
  obtain ⟨a,ha,ats⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp ats with single | double
  · simp only [unary,List.mem_cons,List.not_mem_nil,or_false] at single
    rcases single with rfl | rfl <;> simp [ha]
  · obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp double
    unfold binary at hp
    split at hp
    · obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hp
      simp [ha,hb]
    · simp at hp

theorem clauses_width (b : Block) : ∀ r ∈ clauses b,r.length ≤ 2 := by
  intro r hr
  obtain ⟨mode,chosen,rfl⟩ := List.mem_map.mp hr
  simpa only [denies,List.length_map] using (probe_short (List.mem_filter.mp chosen).1).1

private theorem empty_probe (ms : Marks) : [] ∈ probes ms := List.mem_cons_self

private theorem unary_probe {ms : Marks} {m : Mark} (hm : m ∈ ms) (q : Bool) :
    [(m,q)] ∈ probes ms := by
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨m,hm,List.mem_append_left _ ?_⟩
  cases q <;> simp [unary]

private theorem binary_probe {ms : Marks} {x y : Mark} (hx : x ∈ ms) (hy : y ∈ ms)
    (order : x.2 < y.2) (p q : Bool) : [(x,p),(y,q)] ∈ probes ms := by
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨x,hx,List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,hy,?_⟩)⟩
  rw [binary,ite_eq_left order]
  refine List.mem_map.mpr ⟨(p,q),?_,rfl⟩
  cases p <;> cases q <;> simp [phases]

theorem feasible_of_assignment {b : Block} {a : Nat → Bool} (model : (clauses b).eval a = true)
    {mode : Mode} (listed : mode ∈ probes b.2.2) (agrees : ∀ s ∈ mode,a s.1.2 = s.2) :
    feasible b mode = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  have denied : denies mode ∈ clauses b :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,by simp [no]⟩)
  have considered := (CNF.eval_eq_true_iff ..).mp model _ denied
  rw [(denial_read mode a).mpr agrees] at considered
  contradiction

theorem probe_complete {b : Block} (scope : Scoped b) (unique : b.1.Nodup) (marks : marksCovered b)
    {mode : Mode} (inside : ∀ s ∈ mode,s.1 ∈ b.2.2) (yes : feasible b mode = true) :
    ∃ ps, Full b.1 b.2.1 ps ∧ Realizes ps mode := by
  have narrowed : InScope b.1 (restrictJobs b.2.1 mode) :=
    fun j hj => scope j (List.mem_filter.mp hj).1
  obtain ⟨ps,p⟩ := (reaches_exact narrowed).mp yes
  exact ⟨ps,restricted_full_to unique scope _ (fun s hs => marks _ (inside s hs)) p⟩

theorem clauses_from_matching {b : Block} {ps : List Job} {a : Nat → Bool}
    (scope : Scoped b) (full : Full b.1 b.2.1 ps) (assigned : ∀ m ∈ b.2.2,Status ps a m) :
    (clauses b).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨mode,denied,rfl⟩ := List.mem_map.mp hr
  obtain ⟨listed,no⟩ := List.mem_filter.mp denied
  apply Bool.eq_true_of_not_eq_false
  intro cannot
  have fits := (denial_read _ _).mp cannot
  have realization : Realizes ps mode := by
    intro s hs
    rw [← fits s hs]
    exact assigned _ ((probe_short listed).2 s hs)
  have narrowed : InScope b.1 (restrictJobs b.2.1 mode) :=
    fun j hj => scope j (List.mem_filter.mp hj).1
  have yes : feasible b mode = true :=
    (reaches_exact narrowed).mpr ⟨ps,restricted_full_from _ full realization⟩
  rw [yes] at no
  contradiction

private theorem witness_pair {b : Block} (unique : (b.2.2.map Prod.snd).Nodup) {a : Nat → Bool}
    {x y : Mark} (hx : x ∈ b.2.2) (hy : y ∈ b.2.2) :
    ∃ mode ∈ probes b.2.2, (x,a x.2) ∈ mode ∧ (y,a y.2) ∈ mode ∧
      (∀ s ∈ mode,a s.1.2 = s.2) := by
  by_cases same : x.2 = y.2
  · have eq := List.inj_on_of_nodup_map unique hx hy same
    subst y
    exact ⟨[(x,a x.2)],unary_probe hx _,by simp,by simp,by simp⟩
  · rcases lt_or_gt_of_ne same with lt | gt
    · exact ⟨[(x,a x.2),(y,a y.2)],binary_probe hx hy lt _ _,by simp,by simp,by simp⟩
    · exact ⟨[(y,a y.2),(x,a x.2)],binary_probe hy hx gt _ _,by simp,by simp,by simp⟩

theorem relaxed_pairwise {b : Block} {a : Nat → Bool} (width : (b.2.2.map Prod.snd).Nodup)
    (scope : Scoped b) (leftUnique : b.1.Nodup) (marks : marksCovered b)
    (model : (clauses b).eval a = true) :
    (Fiber b).Nonempty ∧
      ∀ i j : Fin b.2.2.length,∃ x ∈ Fiber b,x i = restrictTo b a i ∧ x j = restrictTo b a j := by
  classical
  have feasibleEmpty := feasible_of_assignment model (empty_probe b.2.2) (by simp)
  obtain ⟨ps,found,_⟩ := probe_complete scope leftUnique marks (by simp) feasibleEmpty
  refine ⟨⟨fun i => ps.contains (b.2.2[i.val]).1,⟨ps,found,fun _ => List.contains_iff_mem⟩⟩,?_⟩
  intro i j
  let mr (k : Fin b.2.2.length) := b.2.2[k.val]
  obtain ⟨mode,listed,hereI,hereJ,agree⟩ :=
    witness_pair width (x := mr i) (y := mr j) (a := a) (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)
  obtain ⟨ps,hps,known⟩ := probe_complete scope leftUnique marks (probe_short listed).2
    (feasible_of_assignment model listed agree)
  let flags (k : Fin b.2.2.length) := ps.contains (mr k).1
  have precise (k : Fin b.2.2.length) (used : (mr k,a (mr k).2) ∈ mode) :
      flags k = restrictTo b a k := by
    apply Bool.eq_iff_iff.mpr
    exact List.contains_iff_mem.trans (known _ used).symm
  exact ⟨flags,⟨ps,hps,fun _ => List.contains_iff_mem⟩,precise i hereI,precise j hereJ⟩

theorem completion_from_fiber {b : Block} {a : Nat → Bool} (scope : Scoped b)
    (yes : restrictTo b a ∈ Fiber b) :
    (trial b a).length = b.1.length := by
  obtain ⟨ps,found,recorded⟩ := yes
  have complete : Realizes ps (fullMode b.2.2 a) := by
    intro s hs
    obtain ⟨m,used,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
    exact recorded ⟨i,hi⟩
  have narrowed : InScope b.1 (restrictJobs b.2.1 (fullMode b.2.2 a)) :=
    fun j hj => scope j (List.mem_filter.mp hj).1
  exact beq_iff_eq.mp ((reaches_exact narrowed).mpr ⟨ps,restricted_full_from _ found complete⟩)

theorem completion_recovers_marks {b : Block} {a : Nat → Bool} (scope : Scoped b)
    (leftUnique : b.1.Nodup) (marks : marksCovered b) (full : (trial b a).length = b.1.length) :
    Full b.1 b.2.1 (trial b a) ∧ ∀ m ∈ b.2.2,Status (trial b a) a m := by
  have found : Full b.1 (restrictJobs b.2.1 (fullMode b.2.2 a)) (trial b a) :=
    ⟨maximum_available,maximum_left _,maximum_right _,full⟩
  have contained : ∀ s ∈ fullMode b.2.2 a,s.1.1 ∈ b.2.1 := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    exact marks _ hm
  obtain ⟨matching,realizes⟩ := restricted_full_to leftUnique scope _ contained found
  exact ⟨matching,fun m hm => realizes _ (List.mem_map_of_mem hm)⟩

theorem completion_of_majority {b : Block} {a : Nat → Bool} (width : (b.2.2.map Prod.snd).Nodup)
    (scope : Scoped b) (leftUnique : b.1.Nodup) (marks : marksCovered b)
    (closed : MajorityClosed b) (model : (clauses b).eval a = true) :
    (trial b a).length = b.1.length := by
  obtain ⟨someOffer,agrees⟩ := relaxed_pairwise width scope leftUnique marks model
  exact completion_from_fiber scope (mem_of_pairwise_of_majority closed someOffer (restrictTo b a) agrees)

theorem majority_local_exact {b : Block} {a : Nat → Bool} (width : (b.2.2.map Prod.snd).Nodup)
    (scope : Scoped b) (leftUnique : b.1.Nodup) (marks : marksCovered b) (closed : MajorityClosed b) :
    (clauses b).eval a = true ↔ restrictTo b a ∈ Fiber b := by
  constructor
  · intro model
    obtain ⟨someOffer,agrees⟩ := relaxed_pairwise width scope leftUnique marks model
    exact mem_of_pairwise_of_majority closed someOffer (restrictTo b a) agrees
  · rintro ⟨ps,found,recorded⟩
    refine clauses_from_matching scope found fun m hm => ?_
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    exact recorded ⟨i,hi⟩

theorem failed_majority_of_pairwise {b : Block} {a : Nat → Bool} (width : (b.2.2.map Prod.snd).Nodup)
    (scope : Scoped b) (leftUnique : b.1.Nodup) (marks : marksCovered b)
    (model : (clauses b).eval a = true) (failed : (trial b a).length ≠ b.1.length) :
    ¬ MajorityClosed b := fun closed => failed (completion_of_majority width scope leftUnique marks closed model)

private noncomputable def extendObservation (b : Block) (v : Observation b) (k : Nat) : Bool :=
  if h : ∃ i : Fin b.2.2.length, b.2.2[i.val].2 = k then v (Classical.choose h) else false

private theorem extend_exact (b : Block) (width : (b.2.2.map Prod.snd).Nodup) (v : Observation b) :
    restrictTo b (extendObservation b v) = v := by
  funext i
  have found : ∃ j : Fin b.2.2.length, b.2.2[j.val].2 = b.2.2[i.val].2 := ⟨i,rfl⟩
  change extendObservation b v b.2.2[i.val].2 = v i
  rw [extendObservation,dite_eq_left found]
  have same : Classical.choose found = i := by
    apply Fin.ext
    exact (width.getElem_inj_iff (hi := by simp) (hj := by simp)).mp (by simpa only [List.getElem_map] using Classical.choose_spec found)
  rw [same]

theorem local_projection_iff_majority {b : Block} (width : (b.2.2.map Prod.snd).Nodup)
    (scope : Scoped b) (leftUnique : b.1.Nodup) (marks : marksCovered b) :
    (∀ a,(clauses b).eval a = true ↔ restrictTo b a ∈ Fiber b) ↔ MajorityClosed b := by
  constructor
  · intro spec
    apply (isPolymorphism_majority_iff (Fiber b)).mpr
    intro x hx y hy z hz
    let ex := extendObservation b x
    let ey := extendObservation b y
    let ez := extendObservation b z
    have rX : restrictTo b ex = x := extend_exact b width x
    have rY : restrictTo b ey = y := extend_exact b width y
    have rZ : restrictTo b ez = z := extend_exact b width z
    have satX := (spec ex).mpr (rX.symm ▸ hx)
    have satY := (spec ey).mpr (rY.symm ▸ hy)
    have satZ := (spec ez).mpr (rZ.symm ▸ hz)
    have keep := (isPolymorphism_majority_iff _).mp (CNF.isPolymorphism_majority (clauses_width b))
      ex satX ey satY ez satZ
    have result := (spec (median ex ey ez)).mp keep
    have med : restrictTo b (median ex ey ez) = median (restrictTo b ex) (restrictTo b ey) (restrictTo b ez) := rfl
    rwa [med,rX,rY,rZ] at result
  · intro closed a
    exact majority_local_exact width scope leftUnique marks closed

#print axioms local_projection_iff_majority
#print axioms clauses_width
#print axioms relaxed_pairwise
#print axioms majority_local_exact
#print axioms failed_majority_of_pairwise

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection
