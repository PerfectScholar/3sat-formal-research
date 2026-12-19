import ResidualNAEQuadraticCliqueSymmetricPairTernaryEliminate
import ResidualChoiceWidthTwoGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

open CanonicalResidual.ProjectionWidth.ChoicePair.WidthGraph

set_option maxHeartbeats 2600000

def adjacent (rs : List Factor) (u v : Nat) : Prop :=
  ∃ r ∈ rs, r.1 = (u,v) ∨ r.1 = (v,u)

private theorem adjacent_symmetric (rs : List Factor) : Std.Symm (adjacent rs) := by
  constructor
  intro u v h
  obtain ⟨r,hr,edge⟩ := h
  exact ⟨r,hr,edge.symm⟩

theorem on_subset {rs : List Factor} {p v : Nat} (h : v ∈ live (incident rs p)) : v ∈ live rs := by
  obtain ⟨r,hr,edge⟩ := live_iff.mp h
  exact live_iff.mpr ⟨r,(List.mem_filter.mp hr).1,edge⟩

theorem off_subset {rs : List Factor} {p v : Nat} (h : v ∈ live (outside rs p)) :
    v ∈ live rs ∧ v ≠ p := by
  obtain ⟨r,hr,edge⟩ := live_iff.mp h
  have ⟨same,test⟩ := List.mem_filter.mp hr
  refine ⟨live_iff.mpr ⟨r,same,edge⟩,?_⟩
  intro eq
  subst v
  rcases edge with ep | ep <;> simp [touches,ep] at test

private theorem neighbors_exact (rs : List Factor) (p q : Nat) :
    q ∈ neighbors (incident rs p) p ↔ q ∈ near (live rs).toFinset (adjacent rs) p := by
  rw [mem_near,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨present,notSame⟩ := List.mem_filter.mp h
    have neq : q ≠ p := by simpa using notSame
    obtain ⟨r,hr,atQ⟩ := live_iff.mp present
    obtain ⟨hr,atP⟩ := List.mem_filter.mp hr
    have ends : r.1.1 = p ∨ r.1.2 = p := by simpa [touches] using atP
    refine ⟨on_subset present,neq,r,hr,?_⟩
    rcases ends with t | t <;> rcases atQ with s | s
    · exact (neq (s.trans t)).elim
    · exact .inl (Prod.ext t s.symm)
    · exact .inr (Prod.ext s.symm t)
    · exact (neq (s.trans t)).elim
  · rintro ⟨_,neq,r,hr,link⟩
    refine List.mem_filter.mpr ⟨live_iff.mpr ⟨r,?_,?_⟩,by simpa using neq⟩
    · exact List.mem_filter.mpr ⟨hr,by rcases link with h | h <;> simp [touches,h]⟩
    · rcases link with h | h <;> simp [h]

theorem neighbors_nodup (rs : List Factor) (p : Nat) : (neighbors rs p).Nodup :=
  (List.nodup_eraseDups _).filter _

theorem degree_eq (rs : List Factor) (p : Nat) :
    (neighbors (incident rs p) p).length = (near (live rs).toFinset (adjacent rs) p).card := by
  have hs : (neighbors (incident rs p) p).toFinset = near (live rs).toFinset (adjacent rs) p := by
    ext v
    exact List.mem_toFinset.trans (neighbors_exact rs p v)
  rw [← hs,List.toFinset_card_of_nodup (neighbors_nodup _ _)]

theorem eliminate_shape {s r : State} {p : Nat} (hit : eliminate s p = some r) :
    (neighbors (incident s.2 p) p = [] ∧ r = (s.1 + localMinimum (incident s.2 p) p p p 0 0,outside s.2 p)) ∨
    (∃ x y, x ∈ neighbors (incident s.2 p) p ∧ y ∈ neighbors (incident s.2 p) p ∧
      r = (s.1,((x,y),profile (incident s.2 p) p x y)::outside s.2 p)) := by
  dsimp only [eliminate] at hit
  split at hit
  next row =>
    cases Option.some.inj hit
    exact .inl ⟨row,rfl⟩
  next x row =>
    cases Option.some.inj hit
    exact .inr ⟨x,x,by simp [row],by simp [row],rfl⟩
  next x y row =>
    cases Option.some.inj hit
    exact .inr ⟨x,y,by simp [row],by simp [row],rfl⟩
  next => cases hit

theorem eliminate_degree {s r : State} {p : Nat} (hit : eliminate s p = some r) :
    (neighbors (incident s.2 p) p).length ≤ 2 := by
  dsimp only [eliminate] at hit
  split at hit
  next h => simp [h]
  next x h => simp [h]
  next x y h => simp [h]
  next => cases hit

theorem can_eliminate (s : State) (p : Nat) (small : (neighbors (incident s.2 p) p).length ≤ 2) :
    (eliminate s p).isSome = true := by
  dsimp only [eliminate]
  generalize neighbors (incident s.2 p) p = ns at small ⊢
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at small

theorem eliminate_live {s r : State} {p v : Nat} (hit : eliminate s p = some r) (h : v ∈ live r.2) :
    v ∈ live s.2 ∧ v ≠ p := by
  rcases eliminate_shape hit with ⟨_,rfl⟩ | ⟨x,y,hx,hy,rfl⟩
  · exact off_subset h
  · obtain ⟨row,inRows,edge⟩ := live_iff.mp h
    rcases List.mem_cons.mp inRows with rfl | rest
    · change v = x ∨ v = y at edge
      rcases edge with rfl | rfl
      · obtain ⟨a,b⟩ := List.mem_filter.mp hx
        exact ⟨on_subset a,by simpa using b⟩
      · obtain ⟨a,b⟩ := List.mem_filter.mp hy
        exact ⟨on_subset a,by simpa using b⟩
    · exact off_subset (live_iff.mpr ⟨row,rest,edge⟩)

private theorem edges_under_fill {s r : State} {p u v : Nat} (h : eliminate s p = some r)
    (same : adjacent r.2 u v) : fill (adjacent s.2) p u v := by
  obtain ⟨row,hr,link⟩ := same
  rcases eliminate_shape h with ⟨_,rfl⟩ | ⟨x,y,hx,hy,rfl⟩
  · exact .inl ⟨row,(List.mem_filter.mp hr).1,link⟩
  · rcases List.mem_cons.mp hr with rfl | rest
    · have xEdge := (mem_near.mp ((neighbors_exact s.2 p x).mp hx)).2.2
      have yEdge := (mem_near.mp ((neighbors_exact s.2 p y).mp hy)).2.2
      apply Or.inr
      rcases link with h | h
      · change (x,y) = (u,v) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨(adjacent_symmetric _).symm _ _ xEdge,yEdge⟩
      · change (x,y) = (v,u) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨(adjacent_symmetric _).symm _ _ yEdge,xEdge⟩
    · exact .inl ⟨row,(List.mem_filter.mp rest).1,link⟩

private theorem live_empty_iff (rs : List Factor) : live rs = [] ↔ rs = [] := by
  cases rs with
  | nil => simp [live]
  | cons r rs =>
    constructor
    · intro h
      have seen : r.1.1 ∈ live (r::rs) := live_iff.mpr ⟨r,List.mem_cons_self,.inl rfl⟩
      rw [h] at seen
      exact (List.not_mem_nil seen).elim
    · intro h
      cases h

theorem width_end {s : State} (h : WidthTwo (live s.2).toFinset (adjacent s.2))
    (n : Nat) (space : (live s.2).length ≤ n) : (step^[n] s).2 = [] := by
  classical
  induction n generalizing s with
  | zero =>
    have empty : live s.2 = [] := List.length_eq_zero_iff.mp (by omega)
    exact (live_empty_iff _).mp empty
  | succ n ih =>
    by_cases empty : live s.2 = []
    · have no : next s = none := by simp [next,empty]
      have fixed : step s = s := by simp [step,no]
      rw [Function.iterate_fixed fixed]
      exact (live_empty_iff _).mp empty
    · have alive : (live s.2).toFinset.Nonempty := by
        cases hv : live s.2 with
        | nil => exact (empty hv).elim
        | cons v tail => exact ⟨v,by simp⟩
      obtain ⟨p,listed,small⟩ := exists_low h alive
      have size : (neighbors (incident s.2 p) p).length ≤ 2 := by rwa [degree_eq]
      cases found : next s with
      | none =>
        have rejected := List.findSome?_eq_none_iff.mp found p (List.mem_toFinset.mp listed)
        have possible := can_eliminate s p size
        rw [rejected] at possible
        cases possible
      | some r =>
        obtain ⟨v,hv,move⟩ := next_spec found
        have width := width_fill_of_low h (adjacent_symmetric s.2)
          (List.mem_toFinset.mpr hv) (by rw [← degree_eq]; exact eliminate_degree move)
        have cover : (live r.2).toFinset ⊆ (live s.2).toFinset.erase v := by
          intro x hx
          obtain ⟨seen,apart⟩ := eliminate_live move (List.mem_toFinset.mp hx)
          exact Finset.mem_erase.mpr ⟨apart,List.mem_toFinset.mpr seen⟩
        have rwidth : WidthTwo (live r.2).toFinset (adjacent r.2) :=
          under_subgraph width cover (fun _ _ _ _ _ e => edges_under_fill move e)
        have rsize : (live r.2).length ≤ n := by
          have bound := Finset.card_le_card cover
          rw [List.toFinset_card_of_nodup (show (live r.2).Nodup from List.nodup_eraseDups _),
            Finset.card_erase_of_mem (List.mem_toFinset.mpr hv),
            List.toFinset_card_of_nodup (show (live s.2).Nodup from List.nodup_eraseDups _)] at bound
          have active : 0 < (live s.2).length := List.length_pos_of_mem hv
          omega
        rw [Function.iterate_succ_apply,show step s = r from by simp [step,found]]
        exact ih rwidth rsize

theorem width_two_resolved (s : State) (h : WidthTwo (live s.2).toFinset (adjacent s.2)) :
    ∃ m, minimumValue s = some m := by
  have flat (rs : List Factor) : (rs.flatMap (fun r => [r.1.1,r.1.2])).length = 2*rs.length := by
    induction rs with
    | nil => simp
    | cons p tail ih => simp [ih,Nat.mul_succ]
  have fuel : (live s.2).length ≤ 2*s.2.length := by
    rw [← flat]
    exact (List.eraseDups_sublist _).length_le
  have empty := width_end h (2*s.2.length) fuel
  exact ⟨(run s).1,by simp [minimumValue,run,empty]⟩

#print axioms eliminate_live
#print axioms width_two_resolved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile
