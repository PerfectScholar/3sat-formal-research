import ResidualProbeSharedSeedPairJointClosureNative

/-! All dominators of one witness can be selected through at most one exchange. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff neighbors neighbors_iff)

def around (es : Edges) (v : Nat) : List Nat := v :: neighbors es v

def Dominates (es : Edges) (u v : Nat) : Prop :=
  u ≠ v ∧ u ∉ neighbors es u ∧ around es u ⊆ around es v

def check (es : Edges) (u v : Nat) : Bool :=
  (u != v) && (!(neighbors es u).contains u && (around es u).all (around es v).contains)

theorem check_exact {es : Edges} {u v : Nat} :
    check es u v = true ↔ Dominates es u v := by
  simp [check,Dominates,Bool.and_eq_true,List.all_eq_true]
  intro _ _
  exact ⟨fun h _ hx => h _ hx,fun h _ hx => h hx⟩

theorem dominated_neighbor {es : Edges} {u v : Nat} (d : Dominates es u v) :
    u ∈ neighbors es v := by
  have used := d.2.2 (show u ∈ around es u from List.mem_cons_self)
  exact (List.mem_cons.mp used).resolve_left d.1

theorem dominator_neighbor {es : Edges} {u v : Nat} (d : Dominates es u v) :
    v ∈ neighbors es u :=
  neighbors_iff.mpr (neighbors_iff.mp (dominated_neighbor d)).symm

theorem shared_targets_adjacent {es : Edges} {u a b : Nat}
    (left : Dominates es u a) (right : Dominates es u b) (different : a ≠ b) :
    a ∈ neighbors es b := by
  have near := dominator_neighbor left
  exact (List.mem_cons.mp (right.2.2 (List.mem_cons_of_mem _ near))).resolve_left different

def targets (es : Edges) (u : Nat) : List Nat :=
  (vertices es).filter fun v => check es u v

theorem target_iff {es : Edges} {u v : Nat} :
    v ∈ targets es u ↔ Dominates es u v := by
  simp only [targets,List.mem_filter,check_exact]
  exact ⟨And.right,fun cert => ⟨(List.mem_filter.mp (dominator_neighbor cert)).1,cert⟩⟩

theorem cover_neighbor {es : Edges} {s : Finset Nat} (all : edgeCover es s)
    {v x : Nat} (missing : v ∉ s) (next : x ∈ neighbors es v) : x ∈ s := by
  rcases neighbors_iff.mp next with forward | reverse
  · exact (all _ forward).resolve_left missing
  · exact (all _ reverse).resolve_right missing

private theorem exchange {es : Edges} {s : Finset Nat} {u v : Nat}
    (d : Dominates es u v) (all : edgeCover es s) (outside : v ∉ s) :
    edgeCover es (insert v (s.erase u)) ∧ (insert v (s.erase u)).card ≤ s.card := by
  have donor := cover_neighbor all outside (dominated_neighbor d)
  have coverEndpoint {x y : Nat} (near : y ∈ neighbors es x) (selected : x ∈ s) :
      x ∈ insert v (s.erase u) ∨ y ∈ insert v (s.erase u) := by
    by_cases erased : x = u
    · subst x
      have inside := d.2.2 (show y ∈ around es u from List.mem_cons_of_mem _ near)
      rcases List.mem_cons.mp inside with equals | neighbor
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl equals))
      · have retained := cover_neighbor all outside neighbor
        have notDonor : y ≠ u := fun h => d.2.1 (h ▸ near)
        exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨notDonor,retained⟩))
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨erased,selected⟩))
  refine ⟨?_,(Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one donor)⟩
  intro e used
  rcases all e used with left | right
  · exact coverEndpoint (neighbors_iff.mpr (Or.inl used)) left
  · exact (coverEndpoint (neighbors_iff.mpr (Or.inr used)) right).symm

theorem at_most_one_missing {es : Edges} {u : Nat} {s : Finset Nat} (all : edgeCover es s)
    {a b : Nat} (left : a ∈ targets es u) (right : b ∈ targets es u)
    (omitA : a ∉ s) (omitB : b ∉ s) : a = b := by
  by_contra different
  exact omitA (cover_neighbor all omitB
    (shared_targets_adjacent (target_iff.mp left) (target_iff.mp right) different))

theorem repair_batch {es : Edges} {u : Nat} {s : Finset Nat} (all : edgeCover es s) :
    ∃ t : Finset Nat,edgeCover es t ∧ (targets es u).toFinset ⊆ t ∧ t.card ≤ s.card := by
  classical
  by_cases contained : (targets es u).toFinset ⊆ s
  · exact ⟨s,all,contained,le_rfl⟩
  · have existsMissing : ∃ v ∈ (targets es u).toFinset,v ∉ s := by
      by_contra h
      exact contained (fun v used => by by_contra omitted; exact h ⟨v,used,omitted⟩)
    obtain ⟨v,member,missing⟩ := existsMissing
    have vTarget := List.mem_toFinset.mp member
    have ⟨cover,count⟩ := exchange (target_iff.mp vTarget) all missing
    refine ⟨insert v (s.erase u),cover,?_ ,count⟩
    intro b hb
    have bTarget := List.mem_toFinset.mp hb
    by_cases identical : b = v
    · exact Finset.mem_insert.mpr (Or.inl identical)
    · have picked : b ∈ s := by
        by_contra skipped
        exact identical (at_most_one_missing all bTarget vTarget skipped missing)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(target_iff.mp bTarget).1.symm,picked⟩)

theorem batch_exact {es : Edges} {u n : Nat} (best : Exact (drop es (targets es u)) n) :
    Exact es ((targets es u).length+n) := by
  obtain ⟨⟨s,inside,_,hit,cost⟩,lower⟩ :=
    Pivot.force_exact ((List.nodup_dedup _).filter _) (fun _ h => (List.mem_filter.mp h).1) best
  refine ⟨⟨s,inside,hit,cost⟩,fun t covered => ?_⟩
  obtain ⟨r,works,pins,noIncrease⟩ := repair_batch (u := u) covered
  exact (lower r works pins).trans noIncrease

def chooseWitness (es : Edges) : Option Nat :=
  (vertices es).find? fun u => !(targets es u).isEmpty

def extra (es : Edges) : Option Packet :=
  (chooseWitness es).map fun u =>
    let selected := targets es u
    (drop es selected,selected.length)

theorem witness_positive {es : Edges} {u : Nat} (result : chooseWitness es = some u) :
    0 < (targets es u).length := by
  have test := List.find?_some (p := fun u => !(targets es u).isEmpty) result
  exact List.length_pos_iff.mpr (by simpa using test)

theorem witness_none (es : Edges) : chooseWitness es = none ↔
    ∀ u ∈ vertices es,∀ v,¬ Dominates es u v := by
  rw [chooseWitness,List.find?_eq_none]
  constructor
  · intro no u member v d
    have empty : targets es u = [] := by simpa using no u member
    have used := target_iff.mpr d
    rw [empty] at used
    exact List.not_mem_nil used
  · intro no u seen
    have empty : targets es u = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun v used => no u seen v (target_iff.mp used))
    simp [empty]

private theorem drops_avoid {es : Edges} {force : List Nat} {x : Nat}
    (here : x ∈ vertices (drop es force)) : x ∈ vertices es ∧ x ∉ force := by
  obtain ⟨e,present,endp⟩ := vertices_iff.mp here
  obtain ⟨edge,left,right⟩ := drop_iff.mp present
  exact ⟨vertices_iff.mpr ⟨e,edge,endp⟩,endp.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)⟩

theorem extra_rule {es : Edges} {q : Packet} (answer : extra es = some q) : Joint.Rule es q := by
  cases chosen : chooseWitness es with
  | none => simp [extra,chosen] at answer
  | some u =>
    have eq : (drop es (targets es u),(targets es u).length) = q := by simpa [extra,chosen] using answer
    subst q
    refine ⟨List.length_filter_le _ _,fun _ h => (drops_avoid h).1,?_,witness_positive chosen,batch_exact⟩
    let left := (vertices (drop es (targets es u))).toFinset
    let right := (targets es u).toFinset
    have apart : Disjoint left right := Finset.disjoint_left.mpr
      (fun _ h j => (drops_avoid (List.mem_toFinset.mp h)).2 (List.mem_toFinset.mp j))
    have sub : left ∪ right ⊆ (vertices es).toFinset :=
      Finset.union_subset (fun _ h => List.mem_toFinset.mpr (drops_avoid (List.mem_toFinset.mp h)).1)
        (fun _ h => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1)
    have size := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint apart] at size
    have vcard (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    have tcard : (targets es u).toFinset.card = (targets es u).length :=
      List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
    simpa only [left,right,vcard,tcard] using size

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood
