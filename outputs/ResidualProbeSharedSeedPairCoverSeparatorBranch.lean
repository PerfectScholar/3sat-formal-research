import ResidualProbeSharedSeedPairCoverSeparatorWitness

/-! Keep only partial cuts obtained by hitting connected obstruction packets. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness

open Cslib.Logic.PL Cslib.Complexity Function
open CoverSeparator (remaining screen)

abbrev Cuts := List (List Nat)

def alive (region cut : List Nat) : List Nat := (remaining region cut).dedup

theorem mem_alive {region cut : List Nat} {x : Nat} :
    x ∈ alive region cut ↔ x ∈ region ∧ x ∉ cut := by
  simp [alive,remaining]

theorem alive_dedup (region cut : List Nat) : alive region cut.dedup = alive region cut := by
  unfold alive
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp

theorem screen_obstruction {cap : Nat} {g : Edges} {region cut : List Nat} :
    screen cap g region cut = true ↔ obstruction cap g (alive region cut) = none := by
  rw [obstruction_none]
  change (CoverAdditive.parts g (alive region cut.dedup)).all _ = true ↔ _
  rw [alive_dedup]

def children (cap : Nat) (g : Edges) (region cut : List Nat) : Cuts :=
  (obstruction cap g (alive region cut)).elim [cut] (fun xs => xs.map (· :: cut))

def layer (cap : Nat) (g : Edges) (region : List Nat) (cuts : Cuts) : Cuts :=
  cuts.flatMap (children cap g region)

def paths (width cap : Nat) (g : Edges) (region : List Nat) : Cuts :=
  (layer cap g region)^[width] [[]]

def find (width cap : Nat) (g : Edges) (region : List Nat) : Option (List Nat) :=
  (paths width cap g region).find? (screen cap g region)

structure Legal (cap : Nat) (g : Edges) (region cut : List Nat) (level : Nat) : Prop where
  unique : cut.Nodup
  inside : cut ⊆ region
  bounded : cut.length ≤ level
  full_or_done : cut.length = level ∨ screen cap g region cut = true

theorem children_legal {cap i : Nat} {g : Edges} {region cut child : List Nat}
    (legal : Legal cap g region cut i) (there : child ∈ children cap g region cut) :
    Legal cap g region child (i+1) := by
  cases h : obstruction cap g (alive region cut) with
  | none =>
    have eq : child = cut := List.mem_singleton.mp (by simpa only [children,h,Option.elim_none] using there)
    subst child
    exact ⟨legal.unique,legal.inside,legal.bounded.trans (Nat.le_succ _),.inr (screen_obstruction.mpr h)⟩
  | some xs =>
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (by simpa only [children,h,Option.elim_some] using there)
    obtain ⟨inside,missing⟩ := mem_alive.mp ((obstruction_some h).inside hv)
    have level := legal.full_or_done.resolve_right (fun good =>
      Option.some_ne_none _ (h.symm.trans (screen_obstruction.mp good)))
    exact ⟨List.nodup_cons.mpr ⟨missing,legal.unique⟩,
      fun _ member => (List.mem_cons.mp member).elim (fun eq => eq ▸ inside) (legal.inside ·),
      Nat.succ_le_succ legal.bounded,.inl (congrArg Nat.succ level)⟩

theorem paths_legal {width cap : Nat} {g : Edges} {region cut : List Nat} (member : cut ∈ paths width cap g region) :
    Legal cap g region cut width := by
  induction width generalizing cut with
  | zero =>
    have eq : cut = [] := List.mem_singleton.mp member
    subst cut
    exact ⟨by simp,List.nil_subset _,Nat.zero_le _,.inl rfl⟩
  | succ i ih =>
    unfold paths at member
    rw [iterate_succ_apply'] at member
    obtain ⟨previous,before,after⟩ := List.mem_flatMap.mp member
    exact children_legal (ih before) after

theorem paths_compatible (width : Nat) {cap : Nat} {g : Edges} {region solution : List Nat}
    (good : screen cap g region solution = true) :
    ∃ cut ∈ paths width cap g region, cut ⊆ solution := by
  induction width with
  | zero => exact ⟨[],List.mem_cons_self ..,List.nil_subset _⟩
  | succ i ih =>
    obtain ⟨cut,member,sub⟩ := ih
    change ∃ child ∈ (layer cap g region)^[i+1] [[]], child ⊆ solution
    rw [iterate_succ_apply']
    have step {child : List Nat} (there : child ∈ children cap g region cut) :
        child ∈ layer cap g region (paths i cap g region) :=
      List.mem_flatMap.mpr ⟨cut,member,there⟩
    cases probe : obstruction cap g (alive region cut) with
    | none =>
      exact ⟨cut,step (by simp [children,probe]),sub⟩
    | some xs =>
      have packet := obstruction_some probe
      obtain ⟨v,hv,member⟩ := witness_hits packet (fun _ h => (mem_alive.mp h).1) good
      refine ⟨v :: cut,step ?_,?_⟩
      · simp only [children,probe,Option.elim_some]
        exact List.mem_map_of_mem hv
      · exact fun _ x => (List.mem_cons.mp x).elim (fun eq => eq ▸ member) (sub ·)

theorem find_some {width cap : Nat} {g : Edges} {region cut : List Nat}
    (found : find width cap g region = some cut) :
    cut ⊆ region ∧ cut.length ≤ width ∧ screen cap g region cut = true := by
  have plan := paths_legal (List.mem_of_find?_eq_some found)
  exact ⟨plan.inside,plan.bounded,List.find?_some found⟩

theorem find_complete {width cap : Nat} {g : Edges} {region solution : List Nat}
    (size : solution.length ≤ width) (good : screen cap g region solution = true) :
    ∃ cut ∈ paths width cap g region, screen cap g region cut = true := by
  obtain ⟨cut,here,sub⟩ := paths_compatible width good
  have legal := paths_legal here
  refine ⟨cut,here,?_⟩
  cases probe : obstruction cap g (alive region cut) with
  | none => exact screen_obstruction.mpr probe
  | some xs =>
    have bad : ¬ screen cap g region cut = true := fun ok =>
      Option.some_ne_none _ (probe.symm.trans (screen_obstruction.mp ok))
    have level := legal.full_or_done.resolve_right bad
    have packet := obstruction_some probe
    obtain ⟨v,hv,inSolution⟩ := witness_hits packet (fun _ h => (mem_alive.mp h).1) good
    have absent := (mem_alive.mp (packet.inside hv)).2
    have extra : (v :: cut).Nodup := List.nodup_cons.mpr ⟨absent,legal.unique⟩
    have below := extra.length_le_of_subset (show v :: cut ⊆ solution from
      fun _ used => (List.mem_cons.mp used).elim (fun eq => eq ▸ inSolution) (sub ·))
    simp only [List.length_cons,level] at below
    omega

theorem find_none {width cap : Nat} {g : Edges} {region : List Nat} :
    find width cap g region = none ↔
      ∀ solution ⊆ region, solution.length ≤ width → screen cap g region solution = false := by
  constructor
  · intro h solution _ size
    rw [Bool.eq_false_iff]
    intro good
    obtain ⟨cut,there,ok⟩ := find_complete size good
    exact List.find?_eq_none.mp h cut there ok
  · intro h
    cases result : find width cap g region with
    | none => rfl
    | some cut =>
      obtain ⟨inside,size,ok⟩ := find_some result
      simp [h cut inside size] at ok

theorem children_bound (cap : Nat) (g : Edges) (region cut : List Nat) :
    (children cap g region cut).length ≤ cap+1 := by
  unfold children
  cases h : obstruction cap g (alive region cut) with
  | none => simp
  | some xs => simp [(obstruction_some h).exactSize]

theorem layer_bound (cap : Nat) (g : Edges) (region : List Nat) (cuts : Cuts) :
    (layer cap g region cuts).length ≤ cuts.length*(cap+1) := by
  induction cuts with
  | nil => simp [layer]
  | cons cut tail ih =>
    change (children cap g region cut ++ layer cap g region tail).length ≤ (cut :: tail).length*(cap+1)
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (children_bound ..) ih).trans_eq (Nat.add_comm ..)

theorem paths_bound (width cap : Nat) (g : Edges) (region : List Nat) :
    (paths width cap g region).length ≤ (cap+1)^width := by
  induction width with
  | zero => simp [paths]
  | succ i ih =>
    have h : paths (i+1) cap g region = layer cap g region (paths i cap g region) := by
      simp [paths,iterate_succ_apply']
    rw [h,pow_succ]
    exact (layer_bound ..).trans (Nat.mul_le_mul_right _ ih)

theorem visit_bound (width cap : Nat) (g : Edges) (region : List Nat) :
    (∑ i ∈ Finset.range (width+1), (paths i cap g region).length) ≤ (width+1)*(cap+1)^width := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (width+1), (cap+1)^width :=
      Finset.sum_le_sum (fun i hi => (paths_bound ..).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    _ = _ := by simp

abbrev Query := (Edges × List Nat) × Nat

def permitted (p : Query) : Bool := decide (2^p.2 ≤ p.1.2.length+1)

def safeWidth (p : Query) : Nat := if permitted p then p.2 else 0

def boundedFind (cap : Nat) (p : Query) : Option (List Nat) :=
  if permitted p then find (safeWidth p) cap p.1.1 p.1.2 else none

theorem safeWidth_le (p : Query) : safeWidth p ≤ p.2 := by
  unfold safeWidth
  split <;> omega

theorem safeWidth_pow (p : Query) : 2^safeWidth p ≤ p.1.2.length+1 := by
  unfold safeWidth
  split
  · exact of_decide_eq_true ‹permitted p = true›
  · simp

theorem boundedFind_correct {cap : Nat} {p : Query} (ready : permitted p = true) :
    boundedFind cap p = none ↔ ∀ solution ⊆ p.1.2, solution.length ≤ p.2 →
      screen cap p.1.1 p.1.2 solution = false := by
  simpa only [boundedFind,safeWidth,ready,ite_true] using find_none (width := p.2) (cap := cap)
    (g := p.1.1) (region := p.1.2)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness
