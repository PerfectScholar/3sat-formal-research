import ResidualChoiceFrontierMajorityValueSplitMergeNative

/-! A shortest walk between opposite terminals needs no other terminal. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing

inductive Route (es : Edges) : Nat → Nat → List Nat → Prop
  | stay (v : Nat) : Route es v v [v]
  | push {u v w : Nat} {xs : List Nat} : Arc es u v → Route es v w xs → Route es u w (u::xs)

theorem route_endpoints {es : Edges} {u v : Nat} {xs : List Nat} (path : Route es u v xs) :
    u ∈ xs ∧ v ∈ xs := by
  induction path with
  | stay v => simp
  | push _ _ ih => exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ ih.2⟩

theorem route_scope {es : Edges} {u v : Nat} {xs : List Nat} (path : Route es u v xs)
    {s : List Nat} (last : v ∈ s)
    (arc_scope : ∀ x y,Arc es x y → x ∈ s) : xs ⊆ s := by
  induction path with
  | stay v => intro x hx; exact (List.mem_singleton.mp hx).symm ▸ last
  | push arc _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact arc_scope _ _ arc
    · exact ih last tail

private theorem route_next {es : Edges} {u v w : Nat} {xs : List Nat} (path : Route es u v xs)
    (arc : Arc es v w) : Route es u w (xs++[w]) := by
  induction path with
  | stay v => exact .push arc (.stay w)
  | push h _ ih => exact .push h (ih arc)

theorem route_of_walk {es : Edges} {u v : Nat} (w : Walk es u v) : ∃ xs,Route es u v xs := by
  induction w with
  | refl => exact ⟨_,.stay _⟩
  | tail _ edge ih =>
    obtain ⟨xs,route⟩ := ih
    exact ⟨_,route_next route edge⟩

theorem route_to_walk {es : Edges} {u v : Nat} {xs : List Nat} (p : Route es u v xs) :
    Walk es u v := by
  induction p with
  | stay v => exact .refl
  | push h _ ih => exact (Relation.ReflTransGen.single h).trans ih

theorem route_mono {es more : Edges} {u v : Nat} {xs : List Nat} (p : Route es u v xs)
    (step : ∀ x y,x ∈ xs → y ∈ xs → Arc es x y → Arc more x y) : Route more u v xs := by
  induction p with
  | stay v => exact .stay v
  | push arc tail ih =>
    exact .push (step _ _ List.mem_cons_self (List.mem_cons_of_mem _ (route_endpoints tail).1) arc)
      (ih (fun x y hx hy h => step x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) h))

theorem route_split {es : Edges} {u v x : Nat} {xs : List Nat} (p : Route es u v xs) (inRoute : x ∈ xs) :
    ∃ a b,Route es u x a ∧ Route es x v b ∧ a.length+b.length=xs.length+1 := by
  induction p with
  | stay u =>
    have h : x = u := List.mem_singleton.mp inRoute
    subst x
    exact ⟨[u],[u],.stay u,.stay u,rfl⟩
  | @push u v w xs arc tail ih =>
    rcases List.mem_cons.mp inRoute with first | passed
    · subst x
      exact ⟨[u],u::xs,.stay u,.push arc tail,by simp [Nat.add_comm]⟩
    · obtain ⟨a,b,into,outOf,measure⟩ := ih passed
      exact ⟨u::a,b,.push arc into,outOf,by simp only [List.length_cons]; omega⟩

private theorem nontrivial_route {es : Edges} {u v : Nat} {xs : List Nat} (p : Route es u v xs)
    (diff : u ≠ v) : 2 ≤ xs.length := by
  cases p with
  | stay x => exact (diff rfl).elim
  | push arc tail =>
    have nonempty := List.length_pos_of_mem (route_endpoints tail).1
    simp only [List.length_cons]
    omega

theorem short_terminal_route {es : Edges} {start stop : List Nat} {u v : Nat}
    (hu : u ∈ start) (hv : v ∈ stop) (w : Walk es u v) :
    ∃ u' ∈ start,∃ v' ∈ stop,∃ xs,Route es u' v' xs ∧
      ∀ x ∈ xs,x ∈ start ∨ x ∈ stop → x = u' ∨ x = v' := by
  classical
  let found (n : Nat) := ∃ x ∈ start,∃ y ∈ stop,∃ xs,Route es x y xs ∧ xs.length = n
  obtain ⟨seed,first⟩ := route_of_walk w
  have available : ∃ n,found n := ⟨seed.length,u,hu,v,hv,seed,first,rfl⟩
  obtain ⟨left,hLeft,right,hRight,xs,path,length⟩ := Nat.find_spec available
  refine ⟨left,hLeft,right,hRight,xs,path,?_⟩
  intro x hx terminal
  by_cases isLeft : x = left
  · exact .inl isLeft
  by_cases isRight : x = right
  · exact .inr isRight
  obtain ⟨a,b,into,outOf,measure⟩ := route_split path hx
  rcases terminal with startHere | stopHere
  · have longer := nontrivial_route into (Ne.symm isLeft)
    have small : b.length < Nat.find available := by omega
    exact (Nat.find_min available small ⟨x,startHere,right,hRight,b,outOf,rfl⟩).elim
  · have longer := nontrivial_route outOf isRight
    have small : a.length < Nat.find available := by omega
    exact (Nat.find_min available small ⟨left,hLeft,x,stopHere,a,into,rfl⟩).elim

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing
