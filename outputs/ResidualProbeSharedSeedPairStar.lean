import ResidualProbeSharedSeedPairStarEligibility

/-! Restore an entire star through one decision about its center. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star

open Cslib.Logic.PL Cslib.Complexity
open _root_.CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components
  (split split_edges split_disjoint sumCosts exact_append sum_costs_cons sum_costs_none)
open Pivot (Exact drop drop_iff neighbors neighbors_iff)

theorem star_cover (es : Edges) (u : Nat) (s : Finset Nat) :
    edgeCover es s ↔ edgeCover (drop es [u]) s ∧
      (u ∈ s ∨ (neighbors es u).toFinset ⊆ s) := by
  constructor
  · intro all
    refine ⟨fun e h => all e (drop_iff.mp h).1,?_⟩
    by_cases center : u ∈ s
    · exact Or.inl center
    · apply Or.inr
      intro v used
      rcases neighbors_iff.mp (List.mem_toFinset.mp used) with forward | reverse
      · exact (all _ forward).resolve_left center
      · exact (all _ reverse).resolve_right center
  · rintro ⟨relaxed,choice⟩ ⟨a,b⟩ present
    by_cases left : a = u
    · subst a
      exact choice.elim Or.inl
        (fun tips => Or.inr (tips (List.mem_toFinset.mpr (neighbors_iff.mpr (Or.inl present)))))
    by_cases right : b = u
    · subst b
      exact choice.elim Or.inr
        (fun tips => Or.inl (tips (List.mem_toFinset.mpr (neighbors_iff.mpr (Or.inr present)))))
    exact relaxed _ (drop_iff.mpr ⟨present,by simpa using left,by simpa using right⟩)

theorem shared_erasure_subset {es relaxed : Edges} {u : Nat}
    (missing : ∀ e ∈ es,e ∉ relaxed → e.1 = u ∨ e.2 = u) : drop es [u] ⊆ relaxed := by
  intro e he
  obtain ⟨used,left,right⟩ := drop_iff.mp he
  by_contra omitted
  exact (missing e used omitted).elim
    (fun eq => left (List.mem_singleton.mpr eq))
    (fun eq => right (List.mem_singleton.mpr eq))

theorem relaxation_gap {es : Edges} {u before after : Nat}
    (relaxed : Exact (drop es [u]) before) (full : Exact es after) :
    before ≤ after ∧ after ≤ before + 1 ∧
      (after = before ↔ ∃ s : Finset Nat,edgeCover (drop es [u]) s ∧ s.card = before ∧
        (u ∈ s ∨ (neighbors es u).toFinset ⊆ s)) := by
  obtain ⟨s,_,cover,card⟩ := relaxed.1
  obtain ⟨t,_,whole,tcard⟩ := full.1
  have lower : before ≤ after := tcard ▸ relaxed.2 t ((star_cover es u t).mp whole).1
  have patched : edgeCover es (insert u s) := (star_cover es u _).mpr
    ⟨fun e h => (cover e h).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem,
      Or.inl (Finset.mem_insert_self _ _)⟩
  have upper : after ≤ before+1 := (full.2 _ patched).trans (card ▸ Finset.card_insert_le _ _)
  refine ⟨lower,upper,?_,?_⟩
  · intro eq
    obtain ⟨covers,picks⟩ := (star_cover es u t).mp whole
    exact ⟨t,covers,tcard.trans eq,picks⟩
  · rintro ⟨r,covers,size,picks⟩
    exact Nat.le_antisymm (size ▸ full.2 r ((star_cover es u r).mpr ⟨covers,picks⟩)) lower

private theorem omit_sub {es : Edges} {u : Nat} :
    drop es (neighbors es u) ⊆ drop es [u] := by
  intro ⟨a,b⟩ used
  obtain ⟨inside,left,right⟩ := drop_iff.mp used
  refine drop_iff.mpr ⟨inside,?_,?_⟩
  · intro h
    have eq : a = u := List.mem_singleton.mp h
    subst a
    exact right (neighbors_iff.mpr (Or.inl inside))
  · intro h
    have eq : b = u := List.mem_singleton.mp h
    subst b
    exact left (neighbors_iff.mpr (Or.inr inside))

def forceCost (es : Edges) (force : List Nat) : Option Nat :=
  (Edge.minimum (drop es force)).map fun k => force.length + k

def atStar (es : Edges) (u : Nat) : Option Nat :=
  (forceCost es [u]).bind fun taken =>
    let tips := neighbors es u
    if tips.contains u then some taken
    else (forceCost es tips).map (min taken)

def choice (es : Edges) : Option Nat :=
  (vertices es).find? fun u => test (drop es [u])

theorem choice_some {es : Edges} {u : Nat} (chosen : choice es = some u) :
    u ∈ vertices es ∧ ready (drop es [u]) :=
  ⟨List.mem_of_find?_eq_some chosen,(test_exact _).mp
    (List.find?_some (p := fun x => test (drop es [x])) chosen)⟩

theorem choice_none {es : Edges} : choice es = none ↔ ∀ u ∈ vertices es,¬ ready (drop es [u]) := by
  simp only [choice,List.find?_eq_none,← test_exact]

theorem choice_complete {es relaxed : Edges} {u : Nat} (inside : u ∈ vertices es)
    (missing : ∀ e ∈ es,e ∉ relaxed → e.1 = u ∨ e.2 = u) (ok : ready relaxed) :
    ∃ v,choice es = some v := by
  have success := ready_mono (shared_erasure_subset missing) ok
  cases h : choice es with
  | none => exact ((choice_none.mp h) u inside success).elim
  | some v => exact ⟨v,rfl⟩

theorem at_star_available {es : Edges} {u : Nat} (base : ready (drop es [u])) :
    ∃ d,atStar es u = some d := by
  obtain ⟨a,take⟩ := ready_of_minimum.mpr base
  by_cases loop : u ∈ neighbors es u
  · exact ⟨1+a,by simp [atStar,forceCost,take,loop]⟩
  · obtain ⟨b,skipCenter⟩ := ready_of_minimum.mpr (ready_mono omit_sub base)
    exact ⟨min (1+a) ((neighbors es u).length+b),by simp [atStar,forceCost,take,skipCenter,loop]⟩

theorem at_star_exact {es : Edges} {u d : Nat} (inside : u ∈ vertices es)
    (value : atStar es u = some d) : Exact es d := by
  have forceSpec {xs : List Nat} {k : Nat} (unique : xs.Nodup) (sub : xs ⊆ vertices es)
      (found : Edge.minimum (drop es xs) = some k) :=
    Pivot.force_exact unique sub (Edge.minimum_exact found)
  cases a : Edge.minimum (drop es [u]) with
  | none => simp [atStar,forceCost,a] at value
  | some m =>
    obtain ⟨⟨s,good,_,cover,size⟩,lowerL⟩ := forceSpec (xs := [u]) (by simp) (by simpa) a
    change s.card = 1 + m at size
    have takeLower (t : Finset Nat) (hit : edgeCover es t) (used : u ∈ t) : 1+m ≤ t.card :=
      lowerL t hit (by simpa)
    by_cases loop : u ∈ neighbors es u
    · have eq : 1+m = d := by simpa [atStar,forceCost,a,loop] using value
      refine eq ▸ ⟨⟨s,good,cover,size⟩,fun t hits => ?_⟩
      have self : (u,u) ∈ es := by simpa using neighbors_iff.mp loop
      exact takeLower t hits ((hits _ self).elim id id)
    · cases b : Edge.minimum (drop es (neighbors es u)) with
      | none => simp [atStar,forceCost,a,b,loop] at value
      | some n =>
        obtain ⟨⟨s',good',_,cover',size'⟩,lowerR⟩ := forceSpec (Pivot.neighbors_nodup es u)
          (fun _ h => (List.mem_filter.mp h).1) b
        have eq : min (1+m) ((neighbors es u).length+n) = d := by
          simpa [atStar,forceCost,a,b,loop] using value
        refine eq ▸ ⟨?_,fun t hits => ?_⟩
        · rcases Nat.le_total (1+m) ((neighbors es u).length+n) with le | le
          · exact ⟨s,good,cover,size.trans (Nat.min_eq_left le).symm⟩
          · exact ⟨s',good',cover',size'.trans (Nat.min_eq_right le).symm⟩
        · rcases ((star_cover es u t).mp hits).2 with left | right
          · exact (min_le_left ..).trans (takeLower t hits left)
          · exact (min_le_right ..).trans (lowerR t hits right)

def localMinimum (es : Edges) : Option Nat :=
  (Edge.localMinimum es).orElse fun _ => (choice es).bind (atStar es)

theorem local_exact {es : Edges} {n : Nat} (answer : localMinimum es = some n) : Exact es n := by
  cases base : Edge.localMinimum es with
  | some k =>
    have eq : k = n := by simpa [localMinimum,base] using answer
    exact eq ▸ Edge.local_exact base
  | none =>
    cases chosen : choice es with
    | none => simp [localMinimum,base,chosen] at answer
    | some u => exact at_star_exact (choice_some chosen).1 (by simpa [localMinimum,base,chosen] using answer)

theorem local_none (es : Edges) : localMinimum es = none ↔
    Edge.localMinimum es = none ∧ ∀ u ∈ vertices es,¬ ready (drop es [u]) := by
  rw [← choice_none]
  cases base : Edge.localMinimum es with
  | some k => simp [localMinimum,base]
  | none =>
    cases chosen : choice es with
    | none => simp [localMinimum,base,chosen]
    | some e =>
      obtain ⟨n,value⟩ := at_star_available (choice_some chosen).2
      simp [localMinimum,base,chosen,value]

private theorem sum_exact {parts : List Edges} {n : Nat}
    (separate : parts.Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset)
    (answer : sumCosts (parts.map localMinimum) = some n) : Exact parts.flatten n := by
  induction parts generalizing n with
  | nil =>
    have zero : 0 = n := by simpa [sumCosts] using answer
    subst n
    exact ⟨⟨∅,Finset.empty_subset _,by simp [edgeCover],rfl⟩,fun _ _ => Nat.zero_le _⟩
  | cons part tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp separate
    have apart : Disjoint (vertices part).toFinset (vertices tail.flatten).toFinset := by
      refine Finset.disjoint_left.mpr fun v front later => ?_
      obtain ⟨e,he,eq⟩ := vertices_iff.mp (List.mem_toFinset.mp later)
      obtain ⟨b,mem,edge⟩ := List.mem_flatten.mp he
      exact Finset.disjoint_left.mp (head b mem) front (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,eq⟩))
    rw [List.map_cons,sum_costs_cons] at answer
    cases a : localMinimum part with
    | none => simp [a] at answer
    | some m =>
      cases b : sumCosts (tail.map localMinimum) with
      | none => simp [a,b] at answer
      | some k =>
        have eq : m+k = n := by simpa [a,b] using answer
        exact eq ▸ exact_append apart (local_exact a) (ih rest b)

def minimum (es : Edges) : Option Nat := sumCosts ((split es).map localMinimum)

theorem minimum_exact {es : Edges} {n : Nat} (answer : minimum es = some n) : Exact es n := by
  obtain ⟨⟨s,within,cover,count⟩,lower⟩ := sum_exact (split_disjoint es) answer
  have same (t : Finset Nat) : edgeCover (split es).flatten t ↔ edgeCover es t := by simp only [edgeCover,split_edges]
  exact ⟨⟨s,(fun _ hx => List.mem_toFinset.mpr
    (Pivot.vertices_mono (fun e he => (split_edges es e).mp he) (List.mem_toFinset.mp (within hx)))),
    (same _).mp cover,count⟩,fun t hit => lower t ((same _).mpr hit)⟩

theorem minimum_none (es : Edges) : minimum es = none ↔
    ∃ part ∈ split es,Edge.localMinimum part = none ∧ ∀ u ∈ vertices part,¬ ready (drop part [u]) := by
  simp [minimum,sum_costs_none,List.mem_map,local_none]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let forced := singles rows
  let live := residual rows forced
  if rows.any List.isEmpty then Edge.within q
  else if pairOnly live then (minimum (edges live)).map fun n => decide (forced.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Edge.within_exact q answer
  · split at answer
    · rename_i shape
      cases h : minimum (edges (residual (normalized q.1) (singles (normalized q.1)))) with
      | none => simp [h] at answer
      | some n =>
        simp only [h,Option.map_some,Option.some.injEq] at answer
        rw [← answer,decide_eq_true_eq,optimum_grouped (Components.optimum_of_exact shape (minimum_exact h))]
    · contradiction

def attempt (q : Instance × Input) : Option Bool :=
  if q.1 == grouped q.2.1 q.2.2 q.1.2.2 then within (q.2,q.1.2.2) else none

theorem attempt_exact (q : Instance × Input) {b : Bool} (answer : attempt q = some b) :
    b = true ↔ q.1 ∈ SmallRefutation := by
  unfold attempt at answer
  split at answer
  · rename_i eq
    exact (within_exact _ answer).trans
      (Iff.of_eq (congrArg (fun x => x ∈ SmallRefutation) (beq_iff_eq.mp eq).symm))
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star
