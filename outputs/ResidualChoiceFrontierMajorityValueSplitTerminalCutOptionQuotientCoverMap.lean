import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionQuotient

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Quotient

open SignedSharing (Triple)
open Merge (Edges connected connected_exact)
open IncidentEquality.Batch (aliases renameQuery representative representative_exact)

def mapLink (ρ : Nat → Nat) (e : Link) : Link := edge (ρ e.1) (ρ e.2)

theorem mapLink_edge (ρ : Nat → Nat) (x y : Nat) :
    mapLink ρ (edge x y) = edge (ρ x) (ρ y) := by
  rcases Nat.le_total x y with xy | yx
  · simp [mapLink,edge,min_eq_left xy,max_eq_right xy]
  · simp [mapLink,edge,min_eq_right yx,max_eq_left yx,min_comm,max_comm]

private def live (q : Query) (r : Triple) : Prop :=
  r ∈ q.1 ∧ alreadyTrue q.2 r = false ∧
    (options q.2 r).1 ∉ (prepare q).1 ∧ (options q.2 r).2 ∉ (prepare q).1

private theorem live_exact {q : Query} {c : Clause} :
    c ∈ (prepare q).2 ↔ ∃ r,live q r ∧ c = options q.2 r := by
  change c ∈ residual (obligations q) (prepare q).1 ↔ _
  simp only [residual,List.mem_filter,Bool.not_eq_true',Bool.or_eq_false_iff,List.contains_eq_mem,
    decide_eq_false_iff_not,obligations,List.mem_map,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨r,⟨used,on⟩,rfl⟩,a,b⟩
    exact ⟨r,⟨used,on,a,b⟩,rfl⟩
  · rintro ⟨r,⟨used,on,a,b⟩,rfl⟩
    exact ⟨⟨r,⟨used,on⟩,rfl⟩,a,b⟩

private theorem live_nonunit {q : Query} {r : Triple} (h : live q r) :
    (options q.2 r).1 ≠ (options q.2 r).2 := by
  intro same
  apply h.2.2.1
  have member : options q.2 r ∈ obligations q :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨h.1,by simp [h.2.1]⟩)
  have unit : options q.2 r ∈ (obligations q).filter (fun c => c.1 == c.2) :=
    List.mem_filter.mpr ⟨member,beq_iff_eq.mpr same⟩
  exact List.mem_dedup.mpr (List.mem_map_of_mem unit)

private theorem live_denied {q : Query} {r : Triple} (h : live q r) :
    edge r.1 r.2.1 ≠ edge q.2.1 q.2.2 ∧ edge r.1 r.2.2 ≠ edge q.2.1 q.2.2 := by
  have nonunit := live_nonunit h
  by_cases left : edge r.1 r.2.1 = edge q.2.1 q.2.2
  · simp [options,left] at nonunit
  · by_cases right : edge r.1 r.2.2 = edge q.2.1 q.2.2
    · simp [options,left,right] at nonunit
    · exact ⟨left,right⟩

private theorem live_raw {q : Query} {r : Triple} (h : live q r) :
    options q.2 r = (edge r.1 r.2.1,edge r.1 r.2.2) := by
  simp [options,(live_denied h).1,(live_denied h).2]

private theorem name_same_of_edge {es : Edges} {x y : Nat} (used : edge x y ∈ es) :
    representative es x = representative es y := by
  apply (representative_exact es x y).mpr
  apply Relation.ReflTransGen.single
  rcases Nat.le_total x y with xy | yx
  · exact .inl (by simpa [edge,min_eq_left xy,max_eq_right xy] using used)
  · exact .inr (by simpa [edge,min_eq_right yx,max_eq_left yx] using used)

private theorem lift_live {q : Query} {r : Triple} (used : r ∈ q.1)
    (h : live (contract q) (Pivot.rename (representative (prepare q).1) r)) :
    live q r ∧
      options (contract q).2 (Pivot.rename (representative (prepare q).1) r) =
        Prod.map (mapLink (representative (prepare q).1)) (mapLink (representative (prepare q).1))
          (options q.2 r) := by
  let ρ := representative (prepare q).1
  have green : alreadyTrue (ρ q.2.1,ρ q.2.2) (Pivot.rename ρ r) = false := h.2.1
  have fresh : ρ r.1 ≠ ρ r.2.1 ∧ ρ r.1 ≠ ρ r.2.2 ∧
      edge (ρ r.2.1) (ρ r.2.2) ≠ edge (ρ q.2.1) (ρ q.2.2) := by
    simpa only [alreadyTrue,Ports.Closure.tautology,Bool.or_eq_false_iff,beq_eq_false_iff_ne,and_assoc,
      Pivot.rename] using green
  have preserves {x y u v : Nat} (same : edge x y = edge u v) :
      edge (ρ x) (ρ y) = edge (ρ u) (ρ v) := by
    simpa only [mapLink_edge] using congrArg (mapLink ρ) same
  have original : alreadyTrue q.2 r = false := by
    simp only [alreadyTrue,Ports.Closure.tautology,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
    exact ⟨⟨fun same => fresh.1 (congrArg ρ same),fun same => fresh.2.1 (congrArg ρ same)⟩,
      fun same => fresh.2.2 (preserves same)⟩
  have denied := live_denied h
  change edge (ρ r.1) (ρ r.2.1) ≠ edge (ρ q.2.1) (ρ q.2.2) ∧
    edge (ρ r.1) (ρ r.2.2) ≠ edge (ρ q.2.1) (ρ q.2.2) at denied
  have originalRaw : options q.2 r = (edge r.1 r.2.1,edge r.1 r.2.2) := by
    have left : edge r.1 r.2.1 ≠ edge q.2.1 q.2.2 := fun same => denied.1 (preserves same)
    have right : edge r.1 r.2.2 ≠ edge q.2.1 q.2.2 := fun same => denied.2 (preserves same)
    simp [options,left,right]
  have previous : live q r := by
    refine ⟨used,original,?_,?_⟩
    · rw [originalRaw]
      exact fun seen => fresh.1 (name_same_of_edge seen)
    · rw [originalRaw]
      exact fun seen => fresh.2.1 (name_same_of_edge seen)
  refine ⟨previous,?_⟩
  rw [live_raw h,originalRaw]
  simp only [Prod.map,Pivot.rename,mapLink_edge]

theorem residual_image (q : Query) :
    (prepare (contract q)).2 ⊆
      (prepare q).2.map (Prod.map (mapLink (representative (prepare q).1))
        (mapLink (representative (prepare q).1))) := by
  intro c seen
  obtain ⟨s,hs,eq⟩ := live_exact.mp seen
  obtain ⟨r,used,rfl⟩ : ∃ r ∈ q.1, Pivot.rename (representative (prepare q).1) r = s :=
    List.mem_map.mp hs.1
  obtain ⟨original,image⟩ := lift_live used hs
  exact List.mem_map.mpr ⟨options q.2 r,live_exact.mpr ⟨r,original,rfl⟩,(eq.trans image).symm⟩

theorem cover_image {q : Query} {cover : Edges} (old : Covers (prepare q).2 cover) :
    Covers (prepare (contract q)).2 (cover.map (mapLink (representative (prepare q).1))) := by
  intro c seen
  obtain ⟨d,used,rfl⟩ := List.mem_map.mp (residual_image q seen)
  exact (old d used).imp (fun ha => List.mem_map_of_mem (f := mapLink _) ha)
    (fun hb => List.mem_map_of_mem (f := mapLink _) hb)

theorem cover_bound_preserved {q : Query} {cap : Nat}
    (old : ∃ cover,Covers (prepare q).2 cover ∧ cover.length ≤ cap) :
    ∃ cover,Covers (prepare (contract q)).2 cover ∧ cover.length ≤ cap := by
  obtain ⟨cover,known,bound⟩ := old
  exact ⟨_,cover_image known,by simpa only [List.length_map] using bound⟩

theorem solve_extends {q : Query} {cap : Nat} {answer : Bool}
    (old : Options.solve cap q = some answer) : solve cap q = some answer := by
  have present : ∃ b, solve cap q = some b := by
    by_cases joined : connected (prepare q).1 q.2.1 q.2.2 = true
    · have pins : (contract q).2.1 = (contract q).2.2 :=
        (representative_exact ..).mpr ((connected_exact ..).mp joined)
      have after : connected (prepare (contract q)).1 (contract q).2.1 (contract q).2.2 = true := by
        rw [pins]
        exact (connected_exact ..).mpr .refl
      exact ⟨false,by simp [solve,Options.solve,attempt,snapshot,after]⟩
    · cases coverCase : findCover cap (prepare q).2 with
      | none => simp [Options.solve,attempt,snapshot,joined,coverCase] at old
      | some cover =>
        exact solve_complete_at_cover (cover_bound_preserved ⟨cover,findCover_sound coverCase⟩)
  obtain ⟨b,hit⟩ := present
  have agrees := (solve_sound hit).trans (Options.solve_sound old).symm
  have same : b = answer := by cases b <;> cases answer <;> simp_all
  exact same ▸ hit

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Quotient
