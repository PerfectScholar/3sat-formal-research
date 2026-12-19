import ResidualIncidencePhaseIdentificationDirectedReachability

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000

abbrev State := List Nat × List Rule

def ready (seen : List Nat) (e : Rule) : Bool := seen.contains e.1 && !seen.contains e.2.1

def front (es : List Rule) (seen : List Nat) : Option Rule := es.find? (ready seen)

def extend (s : State) (e : Rule) : State := (e.2.1 :: s.1,e :: s.2)

def step (es : List Rule) (s : State) : State :=
  ((front es s.1).map (extend s)).getD s

def initial (names : List Nat) (es : List Rule) : State := (roots names es,[])

def rounds (names : List Nat) (es : List Rule) : State :=
  let start := initial names es
  (step es)^[names.length - start.1.length] start

def forest (names : List Nat) (es : List Rule) : List Rule := (rounds names es).2.reverse

def InScope (names : List Nat) (es : List Rule) : Prop :=
  ∀ e ∈ es,e.1 ∈ names ∧ e.2.1 ∈ names

structure Valid (names : List Nat) (es : List Rule) (s : State) : Prop where
  stays : s.1 ⊆ names
  distinct : s.1.Nodup
  used : ∀ e ∈ s.2,e ∈ es ∧ e.1 ∈ s.1 ∧ e.1 ≠ e.2.1
  order : s.2.Pairwise (fun l r => r.1 ≠ l.2.1)
  reached : ∀ v,v ∈ s.1 ↔ v ∈ roots names es ∨ v ∈ targets s.2
  counted : s.1.length = (roots names es).length + s.2.length
  distinctTargets : (targets s.2).Nodup

private theorem frontier_spec {es : List Rule} {seen : List Nat} {e : Rule} (hit : front es seen = some e) :
    e ∈ es ∧ e.1 ∈ seen ∧ e.2.1 ∉ seen := by
  have passed : ready seen e = true := List.find?_some hit
  obtain ⟨parent,target⟩ := Bool.and_eq_true_iff.mp passed
  have absent : seen.contains e.2.1 = false := by simpa only [Bool.not_eq_true'] using target
  exact ⟨List.mem_of_find?_eq_some hit,List.contains_iff_mem.mp parent,
    fun used => Bool.false_ne_true (absent.symm.trans (List.contains_iff_mem.mpr used))⟩

private theorem valid_initial {names : List Nat} (nd : names.Nodup) (es : List Rule) :
    Valid names es (initial names es) := by
  refine ⟨fun _ h => (roots_mem.mp h).1,roots_nodup nd es,?_,.nil,?_,by simp [initial],.nil⟩
  · simp [initial]
  · simp [initial,targets]

private theorem valid_step {names : List Nat} {es : List Rule} {s : State}
    (limited : InScope names es) (v : Valid names es s) : Valid names es (step es s) := by
  cases next : front es s.1 with
  | none => simpa [step,next] using v
  | some e =>
    obtain ⟨available,openParent,new⟩ := frontier_spec next
    have apart : e.1 ≠ e.2.1 := fun eq => new (eq ▸ openParent)
    rw [show step es s = extend s e by simp [step,next]]
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact (limited e available).2
      · exact v.stays old
    · exact List.nodup_cons.mpr ⟨new,v.distinct⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · exact ⟨available,List.mem_cons_of_mem _ openParent,apart⟩
      · obtain ⟨inGraph,inSeen,other⟩ := v.used r old
        exact ⟨inGraph,List.mem_cons_of_mem _ inSeen,other⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun r hr eq => new (eq ▸ (v.used r hr).2.1),v.order⟩
    · intro x
      simp only [extend,targets,List.map_cons,List.mem_cons,v.reached x]
      tauto
    · simp only [extend,List.length_cons,v.counted]
      omega
    · exact List.nodup_cons.mpr
        ⟨fun h => new ((v.reached _).mpr (.inr h)),v.distinctTargets⟩

private theorem valid_round {names : List Nat} {es : List Rule} (nd : names.Nodup)
    (limited : InScope names es) (i : Nat) :
    Valid names es ((step es)^[i] (initial names es)) := by
  induction i with
  | zero => exact valid_initial nd es
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact valid_step limited ih

private theorem fixed_iterate (es : List Rule) (s : State) (n : Nat)
    (no : front es s.1 = none) : (step es)^[n] s = s := by
  have stay : step es s = s := by simp [step,no]
  exact Function.iterate_fixed stay n

private theorem no_front_when_done {names : List Nat} {es : List Rule} (limited : InScope names es)
    (n : Nat) (s : State) (ok : Valid names es s) (fuel : names.length ≤ n + s.1.length) :
    front es ((step es)^[n] s).1 = none := by
  induction n generalizing s with
  | zero =>
    change front es s.1 = none
    cases next : front es s.1 with
    | none => rfl
    | some e =>
      have later := valid_step limited ok
      have size := List.Nodup.length_le_of_subset later.distinct later.stays
      have grew : (step es s).1.length = s.1.length + 1 := by simp [step,next,extend]
      omega
  | succ n ih =>
    cases next : front es s.1 with
    | none => rw [fixed_iterate es s _ next,next]
    | some e =>
      have later := valid_step limited ok
      have grew : (step es s).1.length = s.1.length + 1 := by simp [step,next,extend]
      rw [Function.iterate_succ_apply]
      exact ih (step es s) later (by omega)

private theorem closed_at_end {es : List Rule} {s : State} (noneLeft : front es s.1 = none)
    {x y : Nat} (start : x ∈ s.1) (path : Reach es x y) : y ∈ s.1 := by
  induction path with
  | refl => exact start
  | tail _ arc ih =>
    obtain ⟨e,he,rfl,rfl⟩ := arc
    by_contra off
    have opens : ready s.1 e = true := by simp [ready,ih,off]
    exact (List.find?_eq_none.mp noneLeft e he) opens

theorem forest_spec {names : List Nat} {es : List Rule} (nd : names.Nodup) (limited : InScope names es) :
    (∀ e ∈ forest names es,e ∈ es ∧ e.1 ≠ e.2.1) ∧
      (forest names es).Pairwise (fun l r => l.1 ≠ r.2.1) ∧
      (targets (forest names es)).Nodup ∧
      names.length = (roots names es).length + (forest names es).length := by
  have valid : Valid names es (rounds names es) := valid_round nd limited _
  have initialSize : (initial names es).1.length ≤ names.length := List.length_filter_le ..
  have terminal : front es (rounds names es).1 = none :=
    no_front_when_done limited (names.length - (initial names es).1.length) _ (valid_initial nd es) (by omega)
  have includes : names ⊆ (rounds names es).1 := by
    intro v live
    obtain ⟨u,root,route⟩ := roots_cover names es v live
    exact closed_at_end terminal ((valid.reached u).mpr (.inl root)) route
  have count : (rounds names es).1.length = names.length :=
    Nat.le_antisymm (List.Nodup.length_le_of_subset valid.distinct valid.stays)
      (List.Nodup.length_le_of_subset nd includes)
  refine ⟨fun e he => ⟨(valid.used e (List.mem_reverse.mp he)).1,
    (valid.used e (List.mem_reverse.mp he)).2.2⟩,?_,?_,?_⟩
  · exact List.pairwise_reverse.mpr valid.order
  · simpa only [forest,targets,List.map_reverse,List.nodup_reverse] using valid.distinctTargets
  · have cnt : (rounds names es).1.length = (roots names es).length + (rounds names es).2.length := valid.counted
    rw [count] at cnt
    simpa only [forest,List.length_reverse] using cnt

private theorem representative_reaches {es plan : List Rule} (inside : plan ⊆ es) (v : Nat) :
    Reach es (address plan v).1 v := by
  induction plan with
  | nil => exact Relation.ReflTransGen.refl
  | cons e rest ih =>
    change Reach es (redirect e (address rest v)).1 v
    have later := ih (fun r hr => inside (List.mem_cons_of_mem _ hr))
    by_cases changes : (address rest v).1 = e.2.1
    · simp only [redirect,changes,ite_true]
      exact later.head ⟨e,inside (by simp),rfl,changes.symm⟩
    · simpa only [redirect,changes,ite_false] using later

private theorem path_source {es : List Rule} {names : List Nat} (limited : InScope names es)
    {s v : Nat} (target : v ∈ names) (path : Reach es s v) : s ∈ names := by
  rcases path.cases_head with rfl | ⟨u,first,_⟩
  · exact target
  · obtain ⟨e,he,rfl,_⟩ := first
    exact (limited e he).1

theorem survivors_cover {names : List Nat} {es other : List Rule} (limited : InScope names es)
    (inside : other ⊆ es) (apart : ∀ e ∈ other,e.1 ≠ e.2.1)
    (order : other.Pairwise (fun l r => l.1 ≠ r.2.1)) :
    Covers es names (names.filter fun u => !(targets other).contains u) := by
  intro v live
  have route := representative_reaches inside v
  have off := address_avoids apart order v
  exact ⟨_,List.mem_filter.mpr ⟨path_source limited live route,by simp [off]⟩,route⟩

/-- The bound is on chosen targets of safe directed schedules, before further formula simplification. -/
theorem forest_maximum {names : List Nat} {es other : List Rule} (nd : names.Nodup) (limited : InScope names es)
    (inside : other ⊆ es) (apart : ∀ e ∈ other,e.1 ≠ e.2.1)
    (order : other.Pairwise (fun l r => l.1 ≠ r.2.1)) :
    (targets other).toFinset.card ≤ (forest names es).length := by
  let survivors := names.filter fun u => !(targets other).contains u
  have least := roots_minimum nd (starters := survivors) (fun _ h => (List.mem_filter.mp h).1)
    (survivors_cover limited inside apart order)
  have gone : (targets other).toFinset ⊆ names.toFinset := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (limited e (inside he)).2
  have sd : survivors.toFinset = names.toFinset \ (targets other).toFinset := by
    ext v
    simp [survivors]
  have size := (forest_spec nd limited).2.2.2
  have live := Finset.card_sdiff_of_subset gone
  rw [sd] at least
  have bounded := Finset.card_le_card gone
  rw [List.toFinset_card_of_nodup nd] at live bounded
  omega

def representatives (names : List Nat) (moves : List Rule) : List Nat :=
  names.map fun v => (address moves v).1

/-- Even with repeated writes and arbitrary ordering, an overwrite only follows a certified arc. -/
theorem representatives_minimum {names : List Nat} {es moves : List Rule}
    (nd : names.Nodup) (limited : InScope names es) (inside : moves ⊆ es) :
    (roots names es).length ≤ (representatives names moves).toFinset.card := by
  apply roots_minimum nd (es := es)
  · intro r used
    obtain ⟨v,live,rfl⟩ := List.mem_map.mp used
    exact path_source limited live (representative_reaches inside v)
  · intro v live
    exact ⟨_,List.mem_map_of_mem live,representative_reaches inside v⟩

theorem forest_representatives_optimal {names : List Nat} {es : List Rule}
    (nd : names.Nodup) (limited : InScope names es) :
    (representatives names (forest names es)).toFinset.card = (roots names es).length := by
  obtain ⟨checked,order,noDuplicate,count⟩ := forest_spec nd limited
  have inside : forest names es ⊆ es := fun _ h => (checked _ h).1
  have absent := address_avoids (fun e he => (checked e he).2) order
  have gone : (targets (forest names es)).toFinset ⊆ names.toFinset := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (limited e (inside he)).2
  have includes : (representatives names (forest names es)).toFinset ⊆
      names.toFinset \ (targets (forest names es)).toFinset := by
    intro r hr
    obtain ⟨v,live,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    exact Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (path_source limited live (representative_reaches inside v)),
        fun hit => absent v (List.mem_toFinset.mp hit)⟩
  have upper := Finset.card_le_card includes
  have size : (names.toFinset \ (targets (forest names es)).toFinset).card = (roots names es).length := by
    calc
      _ = names.toFinset.card - (targets (forest names es)).toFinset.card := Finset.card_sdiff_of_subset gone
      _ = names.length - (forest names es).length := by
        rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup noDuplicate,targets,List.length_map]
      _ = _ := by omega
  exact Nat.le_antisymm (size ▸ upper) (representatives_minimum nd limited inside)

#print axioms forest_spec
#print axioms survivors_cover
#print axioms forest_maximum
#print axioms representatives_minimum
#print axioms forest_representatives_optimal

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability
