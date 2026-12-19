import ResidualProbeSharedSeedPairCrownNative

/-! Recover an exact bipartite cover by committing a cheaper endpoint of a live edge. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.MatchingCover

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff)
open Function

def choose (es : Edges) (e : Nat × Nat) : Nat :=
  if (pairMinimum (drop es [e.1])).getD es.length ≤ (pairMinimum (drop es [e.2])).getD es.length
  then e.1 else e.2

abbrev State := Edges × List Nat

def tick (q : State) : State :=
  match q.1 with
  | [] => q
  | e :: _ =>
    let v := choose q.1 e
    (drop q.1 [v],v :: q.2)

def recover (es : Edges) : List Nat :=
  ((tick^[es.length]) (es,[])).2

theorem choose_side (es : Edges) (e : Nat × Nat) : choose es e = e.1 ∨ choose es e = e.2 := by
  unfold choose
  split <;> simp

private theorem choose_vertex {es : Edges} {e : Nat × Nat} (he : e ∈ es) :
    choose es e ∈ vertices es :=
  vertices_iff.mpr ⟨e,he,choose_side es e⟩

private theorem drop_smaller {es : Edges} {e : Nat × Nat} (he : e ∈ es) :
    (drop es [choose es e]).length < es.length := by
  refine List.length_filter_lt_length_iff_exists.mpr ⟨e,he,?_⟩
  rcases choose_side es e with h | h <;> simp [h]

private theorem drop_bipartite {es : Edges} (bip : Bipartite es) (u : Nat) :
    Bipartite (drop es [u]) :=
  Pivot.bipartite_mono (fun _ h => (drop_iff.mp h).1) bip

private theorem some_minimum {es : Edges} (bip : Bipartite es) : ∃ n,pairMinimum es = some n := by
  cases h : pairMinimum es with
  | none => exact (((pair_minimum_none es).mp h) bip).elim
  | some n => exact ⟨n,rfl⟩

private theorem conditioned {es : Edges} {u n : Nat} (known : Exact (drop es [u]) n)
    {s : Finset Nat} (hit : edgeCover es s) (used : u ∈ s) : 1+n ≤ s.card := by
  have outside : edgeCover (drop es [u]) (s.erase u) := by
    intro e he
    obtain ⟨old,a,b⟩ := drop_iff.mp he
    exact (hit _ old).imp
      (fun h => Finset.mem_erase.mpr ⟨fun eq => a (List.mem_singleton.mpr eq),h⟩)
      (fun h => Finset.mem_erase.mpr ⟨fun eq => b (List.mem_singleton.mpr eq),h⟩)
  have bound := known.2 _ outside
  have count := Finset.card_erase_add_one used
  omega

theorem choose_lower {es : Edges} {e : Nat × Nat} (bip : Bipartite es) (edge : e ∈ es) {n : Nat}
    (best : Exact (drop es [choose es e]) n) :
    ∀ s : Finset Nat,edgeCover es s → 1+n ≤ s.card := by
  obtain ⟨a,ha⟩ := some_minimum (drop_bipartite bip e.1)
  obtain ⟨b,hb⟩ := some_minimum (drop_bipartite bip e.2)
  have unique {g : Edges} {r t : Nat} (one : Exact g r) (two : Exact g t) : r = t := by
    obtain ⟨s,_,hit,size⟩ := one.1
    obtain ⟨w,_,hitW,sizeW⟩ := two.1
    exact Nat.le_antisymm (sizeW ▸ one.2 w hitW) (size ▸ two.2 s hit)
  have left := pair_minimum_exact ha
  have right := pair_minimum_exact hb
  by_cases le : a ≤ b
  · have chosen : choose es e = e.1 := by simp [choose,ha,hb,le]
    have target : n = a := unique (chosen ▸ best) left
    intro s all
    rcases all e edge with l | r
    · exact target.symm ▸ conditioned left all l
    · have bound := conditioned right all r
      omega
  · have chosen : choose es e = e.2 := by simp [choose,ha,hb,le]
    have target : n = b := unique (chosen ▸ best) right
    intro s all
    rcases all e edge with l | r
    · have bound := conditioned left all l
      omega
    · exact target.symm ▸ conditioned right all r

theorem tick_sublist (q : State) : (tick q).1.Sublist q.1 := by
  cases h : q.1 with
  | nil => simp [tick,h]
  | cons e tail => simp [tick,h,drop]

theorem tick_count (q : State) :
    (tick q).1.length+(tick q).2.length ≤ q.1.length+q.2.length := by
  cases h : q.1 with
  | nil => simp [tick,h]
  | cons e tail =>
    have used : e ∈ q.1 := by simp [h]
    have less : (drop (e :: tail) [choose (e :: tail) e]).length < tail.length+1 := by
      simpa only [h,List.length_cons] using drop_smaller used
    simp only [tick,h,List.length_cons]
    omega

theorem tick_names (q : State) : (tick q).2 ⊆ q.2 ++ vertices q.1 := by
  cases h : q.1 with
  | nil => intro x hx; exact List.mem_append_left _ (by simpa [tick,h] using hx)
  | cons e tail =>
    intro x hx
    have parts : x = choose (e :: tail) e ∨ x ∈ q.2 := List.mem_cons.mp (by simpa [tick,h] using hx)
    rcases parts with rfl | part
    · exact List.mem_append_right _ (by simpa [h] using choose_vertex (es := e :: tail) List.mem_cons_self)
    · exact List.mem_append_left _ part

theorem reflect {es : Edges} (bip : Bipartite es) (fuel : Nat) (enough : es.length ≤ fuel)
    (seen : List Nat) :
    ∃ s : List Nat,s.Nodup ∧ s ⊆ vertices es ∧ edgeCover es s.toFinset ∧ Exact es s.length ∧
      (tick^[fuel]) (es,seen) = ([],s ++ seen) := by
  induction fuel generalizing es seen with
  | zero =>
    have empty : es = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst es
    exact ⟨[],by simp,by simp,by simp [edgeCover],⟨⟨∅,by simp,by simp [edgeCover],by simp⟩,by simp⟩,rfl⟩
  | succ fuel ih =>
    cases es with
    | nil =>
      have fixed : tick ([],seen) = ([],seen) := rfl
      exact ⟨[],by simp,by simp,by simp [edgeCover],⟨⟨∅,by simp,by simp [edgeCover],by simp⟩,by simp⟩,
        by simpa using iterate_fixed fixed (fuel+1)⟩
    | cons e rest =>
      let g := e :: rest
      let u := choose g e
      have hLess := drop_smaller (es := g) (e := e) List.mem_cons_self
      have fits : (drop g [u]).length ≤ fuel := by
        change (drop g [u]).length < g.length at hLess
        change g.length ≤ fuel+1 at enough
        omega
      obtain ⟨s,unique,legal,hitRest,best,eq⟩ := ih (drop_bipartite bip u) fits (u :: seen)
      have no : u ∉ s := by
        intro h
        obtain ⟨f,hf,endp⟩ := vertices_iff.mp (legal h)
        obtain ⟨_,left,right⟩ := drop_iff.mp hf
        exact endp.elim (fun same => left (List.mem_singleton.mpr same.symm))
          (fun same => right (List.mem_singleton.mpr same.symm))
      have here : u ∈ vertices g := choose_vertex List.mem_cons_self
      obtain ⟨⟨t,within,_,covers,cost⟩,_⟩ := Pivot.force_exact (force := [u])
        (by simp) (by simpa) best
      refine ⟨s ++ [u],?_,?_,?_,?_,?_⟩
      · rw [List.nodup_append]
        exact ⟨unique,by simp,fun a ha b hb eq =>
          no (((List.mem_singleton.mp hb).symm.trans eq.symm) ▸ ha)⟩
      · intro v hv
        rcases List.mem_append.mp hv with prior | new
        · exact Pivot.vertices_mono (fun _ h => (drop_iff.mp h).1) (legal prior)
        · exact (List.mem_singleton.mp new).symm ▸ here
      · intro f hf
        by_cases a : f.1 = u
        · exact .inl (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton.mpr a)))
        by_cases b : f.2 = u
        · exact .inr (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton.mpr b)))
        exact (hitRest f (drop_iff.mpr ⟨hf,by simpa using a,by simpa using b⟩)).imp
          (fun h => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)))
          (fun h => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)))
      · refine ⟨⟨t,within,covers,by simpa [Nat.add_comm] using cost⟩,?_⟩
        intro r hit
        simpa [Nat.add_comm] using choose_lower bip List.mem_cons_self best r hit
      · rw [iterate_succ_apply]
        change (tick^[fuel]) (drop g [u],u :: seen) = _
        rw [eq,List.append_assoc]
        rfl

theorem recover_size {es : Edges} (bip : Bipartite es) :
    (recover es).Nodup ∧ recover es ⊆ vertices es ∧ edgeCover es (recover es).toFinset ∧
      Exact es (recover es).length := by
  obtain ⟨s,no,inside,cover,best,done⟩ := reflect bip es.length le_rfl []
  have eq : recover es = s := by simpa only [recover,List.append_nil] using congrArg Prod.snd done
  exact eq.symm ▸ ⟨no,inside,cover,best⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.MatchingCover
