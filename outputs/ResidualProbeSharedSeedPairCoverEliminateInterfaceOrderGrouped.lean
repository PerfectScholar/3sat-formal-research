import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrder

/-! Sufficient conditions for the existing scheduler on disjoint bounded groups of variables. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface

open Cslib.Logic.PL
open CoverEliminate.Scope (Scopes)
open Blocks (Together together_trim names_self boundary_iff trim trim_inside)

def Respects {K : Type} (group : Nat → K) (members : K → List Nat) (ss : Scopes) : Prop :=
  (∀ v ∈ Scope.names ss, v ∈ members (group v)) ∧
    ∀ x y, Together ss x y → group x = group y

theorem Respects.of_subset {K : Type} {group : Nat → K} {members : K → List Nat} {small large : Scopes}
    (certificate : Respects group members large) (subset : small ⊆ large) : Respects group members small := by
  constructor
  · intro x hx
    obtain ⟨r,hr,here⟩ := Scope.mem_names.mp hx
    exact certificate.1 x (Scope.mem_names.mpr ⟨r,subset hr,here⟩)
  · rintro x y ⟨r,hr,hx,hy⟩
    exact certificate.2 x y ⟨r,subset hr,hx,hy⟩

private theorem Respects.trim {K : Type} {group : Nat → K} {members : K → List Nat}
    {ss : Scopes} (certificate : Respects group members ss) (v : Nat) :
    Respects group members (trim ss v) := by
  refine ⟨fun x hx => certificate.1 x (trim_inside hx),?_⟩
  intro x y related
  rcases (together_trim.mp related).2.2 with old | ⟨left,right⟩
  · exact certificate.2 x y old
  · exact (certificate.2 x v left).trans (certificate.2 y v right).symm

theorem boundary_of_grouping {K : Type} {group : Nat → K} {members : K → List Nat}
    {w v : Nat} {ss : Scopes} (certificate : Respects group members ss)
    (small : ∀ i, (members i).length ≤ w+1) (live : v ∈ Scope.names ss) :
    (Scope.boundary ss v).length ≤ w := by
  have apart : v ∉ Scope.boundary ss v := fun hx => (boundary_iff.mp hx).2 rfl
  have distinct : (v :: Scope.boundary ss v).Nodup :=
    List.nodup_cons.mpr ⟨apart,Scope.boundary_nodup ss v⟩
  have contained : v :: Scope.boundary ss v ⊆ members (group v) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | next
    · exact certificate.1 _ live
    · have eq := certificate.2 x v (boundary_iff.mp next).1
      exact eq ▸ certificate.1 x (Scope.boundary_inside ss v next)
  have bounded := (distinct.length_le_of_subset contained).trans (small (group v))
  simpa only [List.length_cons,Nat.succ_le_succ_iff] using bounded

private theorem private_trim_shorter {held : List Nat} {ss : Scopes} {v : Nat}
    (live : v ∈ Scope.names ss) (private_ : v ∉ held) :
    (Held.privateNames held (trim ss v)).length < (Held.privateNames held ss).length := by
  have left : (Held.privateNames held (trim ss v)).Nodup := (List.nodup_dedup _).filter _
  have subset : Held.privateNames held (trim ss v) ⊆
      (Held.privateNames held ss).filter (· != v) := by
    intro x hx
    obtain ⟨here,notHeld⟩ := Held.mem_privateOf.mp hx
    exact List.mem_filter.mpr ⟨Held.mem_privateOf.mpr ⟨trim_inside here,notHeld⟩,
      bne_iff_ne.mpr (together_trim.mp (names_self.mp here)).1⟩
  have absent : ((Held.privateNames held ss).filter (· != v)).length <
      (Held.privateNames held ss).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨v,Held.mem_privateOf.mpr ⟨live,private_⟩,by simp⟩
  exact (left.length_le_of_subset subset).trans_lt absent

private theorem record_exhausts {K : Type} {group : Nat → K} {members : K → List Nat}
    {held : List Nat} {w : Nat} (small : ∀ i, (members i).length ≤ w+1)
    {n : Nat} {state : Scopes × List Nat} (certificate : Respects group members state.1)
    (fuel : (Held.privateNames held state.1).length ≤ n) :
    Held.privateNames held (((Held.record held w)^[n]) state).1 = [] := by
  induction n generalizing state with
  | zero =>
    change Held.privateNames held state.1 = []
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases go : Held.pick held w state.1 with
    | none =>
      have empty : Held.privateNames held state.1 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v used
        have bounded := boundary_of_grouping certificate small (Held.mem_privateOf.mp used).1
        exact (List.find?_eq_none.mp go v used) (decide_eq_true bounded)
      have same : Held.record held w state = state := by simp [Held.record,go]
      rw [same]
      exact ih certificate (by simp [empty])
    | some v =>
      have next : Held.record held w state = (trim state.1 v,v :: state.2) := by simp [Held.record,go]
      rw [next]
      obtain ⟨live,private_,_⟩ := Held.pick_valid go
      have shorter := private_trim_shorter live private_
      apply ih (certificate.trim v)
      change (Held.privateNames held (trim state.1 v)).length ≤ n
      omega

theorem sweep_of_grouping {K : Type} {group : Nat → K} {members : K → List Nat}
    {held : List Nat} {w : Nat} {ss : Scopes}
    (certificate : Respects group members ss) (small : ∀ i, (members i).length ≤ w+1) :
    (Held.sweep held w ss).isSome = true := by
  have empty := record_exhausts (held := held) small (state := (ss,[])) certificate (Nat.le_refl _)
  simp [Held.sweep,Held.trace,empty]

theorem schedule_of_grouping {K : Type} {group : Nat → K} {members : K → List Nat}
    {w : Nat} {ss : Scopes} {held : List Nat}
    (certificate : Respects group members ss) (small : ∀ i, (members i).length ≤ w+1)
    (heldSmall : held.length ≤ w+1) (active : held ⊆ Scope.names ss)
    (order : held.Pairwise (· < ·)) : (schedule held.length w ss).isSome = true := by
  cases built : schedule held.length w ss with
  | some route => rfl
  | none =>
    have h : atInterface w ss held = none := (schedule_none.mp built) held rfl active order
    have ready : (atInterface w ss held).isSome = true := by
      rw [atInterface_ready]
      refine ⟨⟨(List.dedup_sublist _).length_le.trans heldSmall,
        fun x hx => active (List.mem_dedup.mp hx)⟩,?_⟩
      intro block hb
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
      have inside : Held.mount held.dedup ss g ⊆ ss := fun _ hr => (Held.mem_mount.mp hr).1
      have sweep := sweep_of_grouping (held := held.dedup) (certificate.of_subset inside) small
      obtain ⟨path,pathEq⟩ := Option.isSome_iff_exists.mp sweep
      simp [Held.repair,pathEq]
    rw [h] at ready
    contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface
