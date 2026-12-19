import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeSweep

/-! Forward reachability using the existing reverse marking routine. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

set_option maxHeartbeats 1150000
set_option maxRecDepth 4500

def reverseEdge (e : Edge) : Edges :=
  e.2.elim [] (fun t => [((t,0),some e.1.1)])

def fromRoots (pool : Edges) (roots : List Nat) : Edges :=
  roots.map (fun r => ((r,0),none)) ++ pool.flatMap reverseEdge

inductive Reached (pool : Edges) (roots : List Nat) : Nat → Prop where
  | seed {r : Nat} (used : r ∈ roots) : Reached pool roots r
  | next {e : Edge} {t : Nat} (used : e ∈ pool)
      (prior : Reached pool roots e.1.1) (target : e.2 = some t) : Reached pool roots t

private theorem reversed_origin {pool : Edges} {roots : List Nat} {e : Edge}
    (used : e ∈ fromRoots pool roots) :
    (∃ r ∈ roots,e = ((r,0),none)) ∨
      ∃ prior ∈ pool,∃ t,prior.2 = some t ∧ e = ((t,0),some prior.1.1) := by
  rcases List.mem_append.mp used with root | reversed
  · obtain ⟨r,inside,rfl⟩ := List.mem_map.mp root
    exact .inl ⟨r,inside,rfl⟩
  · obtain ⟨prior,inside,eq⟩ := List.mem_flatMap.mp reversed
    cases target : prior.2 with
    | none => simp [reverseEdge,target] at eq
    | some t =>
      exact .inr ⟨prior,inside,t,target,by simpa [reverseEdge,target] using eq⟩

private theorem reached_of_route {pool : Edges} {roots : List Nat} {n r : Nat}
    (path : CanReach (fromRoots pool roots) n r) : Reached pool roots r := by
  induction n generalizing r with
  | zero => exact path.elim
  | succ n ih =>
    rcases path with prior | ⟨e,used,source,ends⟩
    · exact ih prior
    · rcases reversed_origin used with ⟨s,hs,rfl⟩ | ⟨old,ho,t,target,rfl⟩
      · exact source ▸ Reached.seed hs
      · exact source ▸ Reached.next ho (ih ends) target

private theorem route_of_reached {pool : Edges} {roots : List Nat} {r : Nat}
    (reached : Reached pool roots r) : ∃ n,CanReach (fromRoots pool roots) n r := by
  induction reached with
  | @seed r hr =>
    have edge : ((r,0),none) ∈ fromRoots pool roots :=
      List.mem_append_left _ (List.mem_map_of_mem hr)
    exact ⟨1,.inr ⟨_,edge,rfl,True.intro⟩⟩
  | @next e t used prior dest ih =>
    obtain ⟨n,route⟩ := ih
    have edge : ((t,0),some e.1.1) ∈ fromRoots pool roots :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,used,by simp [reverseEdge,dest]⟩)
    exact ⟨n+1,.inr ⟨_,edge,rfl,route⟩⟩

theorem marks_forward_exact (pool : Edges) (roots : List Nat) (r : Nat) :
    known (close (fromRoots pool roots)) r = true ↔ Reached pool roots r := by
  rw [close_all_routes]
  exact ⟨fun ⟨_,path⟩ => reached_of_route path,route_of_reached⟩

theorem Reached.least {pool : Edges} {roots : List Nat} {r : Nat}
    (reached : Reached pool roots r) {P : Nat → Prop}
    (hasRoots : ∀ r ∈ roots,P r)
    (closed : ∀ e ∈ pool,∀ t,e.2 = some t → P e.1.1 → P t) : P r := by
  induction reached with
  | seed used => exact hasRoots _ used
  | next used prior target ih => exact closed _ used _ target ih

theorem Reached.no_terminal {pool : Edges} {roots : List Nat} {r : Nat}
    (reached : Reached pool roots r)
    (cannot : ∀ r ∈ roots,¬ ∃ n,CanReach pool n r) : ¬ ∃ n,CanReach pool n r := by
  apply reached.least cannot
  intro e used t target bad ⟨n,route⟩
  exact bad ⟨n+1,.inr ⟨e,used,rfl,by simpa [target] using route⟩⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
