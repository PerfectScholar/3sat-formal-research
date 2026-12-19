import ResidualProbeSharedSeedPairDoubleCoverCutPremium

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices

open Pivot (drop drop_iff)

def demand (g : Edges) (boundary selected : List Nat) : List Nat :=
  (vertices g).filter fun x => !boundary.contains x &&
    boundary.any (fun v => !selected.contains v && adjacent g v x)

theorem demand_exact {g : Edges} {boundary selected : List Nat} {x : Nat} :
    x ∈ demand g boundary selected ↔
      x ∉ boundary ∧ ∃ v ∈ boundary, v ∉ selected ∧ ((v,x) ∈ g ∨ (x,v) ∈ g) := by
  simp only [demand,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.any_eq_true,adjacent,Bool.or_eq_true,List.contains_iff_mem]
  constructor
  · exact And.right
  · rintro ⟨notB,v,hv,away,edge⟩
    have live : x ∈ vertices g := edge.elim (fun used => vertices_iff.mpr ⟨(v,x),used,.inr rfl⟩)
      (fun used => vertices_iff.mpr ⟨(x,v),used,.inl rfl⟩)
    exact ⟨live,notB,v,hv,away,edge⟩

theorem demand_nodup (g : Edges) (boundary selected : List Nat) :
    (demand g boundary selected).Nodup :=
  (List.nodup_dedup _).filter _

def internalOK (g : Edges) (boundary selected : List Nat) : Bool :=
  g.all fun e => !(boundary.contains e.1 && boundary.contains e.2) ||
    selected.contains e.1 || selected.contains e.2

theorem internal_ok_exact {g : Edges} {boundary selected : List Nat} :
    internalOK g boundary selected = true ↔
      ∀ e ∈ g, e.1 ∈ boundary → e.2 ∈ boundary → e.1 ∈ selected ∨ e.2 ∈ selected := by
  simp only [internalOK,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · intro passes e he a b
    rcases passes e he with (uncovered | x) | y
    · exact (uncovered ⟨a,b⟩).elim
    · exact .inl x
    · exact .inr y
  · intro covers e he
    by_cases a : e.1 ∈ boundary
    · by_cases b : e.2 ∈ boundary
      · exact (covers e he a b).elim (fun x => .inl (.inr x)) Or.inr
      · exact .inl (.inl (fun h => b h.2))
    · exact .inl (.inl (fun h => a h.1))

def InPhase (g : Edges) (boundary selected : List Nat) (k : Nat) : Prop :=
  internalOK g boundary selected = true ∧ selected.length ≤ k ∧
    ForcedWithin (drop g boundary) (demand g boundary selected) (k-selected.length)

theorem cover_from_phase {g : Edges} {boundary selected : List Nat} {k : Nat}
    (phase : InPhase g boundary selected k) : Tie.FixedPoint.within (g,k) := by
  obtain ⟨internal,paid,t,hit,required,cap⟩ := phase
  refine ⟨selected.toFinset ∪ t,?_,?_⟩
  · intro e he
    by_cases a : e.1 ∈ boundary
    · by_cases b : e.2 ∈ boundary
      · exact ((internal_ok_exact.mp internal) e he a b).imp
          (fun x => Finset.mem_union_left _ (List.mem_toFinset.mpr x))
          (fun x => Finset.mem_union_left _ (List.mem_toFinset.mpr x))
      · by_cases x : e.1 ∈ selected
        · exact .inl (Finset.mem_union_left _ (List.mem_toFinset.mpr x))
        · have z : e.2 ∈ demand g boundary selected := demand_exact.mpr ⟨b,e.1,a,x,.inl (by simpa using he)⟩
          exact .inr (Finset.mem_union_right _ (required (List.mem_toFinset.mpr z)))
    · by_cases b : e.2 ∈ boundary
      · by_cases y : e.2 ∈ selected
        · exact .inr (Finset.mem_union_left _ (List.mem_toFinset.mpr y))
        · have z : e.1 ∈ demand g boundary selected := demand_exact.mpr ⟨a,e.2,b,y,.inr (by simpa using he)⟩
          exact .inl (Finset.mem_union_right _ (required (List.mem_toFinset.mpr z)))
      · exact (hit e (drop_iff.mpr ⟨he,a,b⟩)).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · have union := Finset.card_union_le selected.toFinset t
    have size := List.toFinset_card_le selected
    omega

theorem phase_from_cover {g : Edges} {boundary selected : List Nat} {k : Nat} {s : Finset Nat}
    (unique : selected.Nodup) (choice_eq : s ∩ boundary.toFinset = selected.toFinset)
    (hit : edgeCover g s) (cap : s.card ≤ k) : InPhase g boundary selected k := by
  let t := s \ boundary.toFinset
  have charge := Finset.card_sdiff_add_card_inter s boundary.toFinset
  rw [choice_eq,List.toFinset_card_of_nodup unique] at charge
  change t.card+selected.length = s.card at charge
  have pair {x : Nat} (found : x ∈ s) (inB : x ∈ boundary) : x ∈ selected := by
    have both := Finset.mem_inter.mpr ⟨found,List.mem_toFinset.mpr inB⟩
    rw [choice_eq] at both
    exact List.mem_toFinset.mp both
  refine ⟨internal_ok_exact.mpr (fun e he a b => (hit e he).imp (fun x => pair x a) (fun y => pair y b)),
    by omega,t,?_,?_,by omega⟩
  · intro e he
    obtain ⟨old,a,b⟩ := drop_iff.mp he
    exact (hit e old).imp (fun x => Finset.mem_sdiff.mpr ⟨x,fun h => a (List.mem_toFinset.mp h)⟩)
      (fun y => Finset.mem_sdiff.mpr ⟨y,fun h => b (List.mem_toFinset.mp h)⟩)
  · intro x need
    obtain ⟨out,v,hv,omitted,edge⟩ := demand_exact.mp (List.mem_toFinset.mp need)
    have absent : v ∉ s := fun found => omitted (pair found hv)
    have chosen := edge.elim (fun e => (hit _ e).resolve_left absent) (fun e => (hit _ e).resolve_right absent)
    exact Finset.mem_sdiff.mpr ⟨chosen,fun h => out (List.mem_toFinset.mp h)⟩

def masks (u v : Nat) : List (List Nat) := [[u,v],[u],[v],[]]

theorem two_cut_phases (g : Edges) {u v : Nat} (distinct : u ≠ v) (k : Nat) :
    Tie.FixedPoint.within (g,k) ↔ ∃ selected ∈ masks u v, InPhase g [u,v] selected k := by
  constructor
  · rintro ⟨s,hit,count⟩
    by_cases a : u ∈ s <;> by_cases b : v ∈ s
    · refine ⟨[u,v],by simp [masks],phase_from_cover (by simp [distinct]) ?_ hit count⟩
      ext x
      simp only [Finset.mem_inter,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨And.right,fun hx => ⟨hx.elim (·.symm ▸ a) (·.symm ▸ b),hx⟩⟩
    · refine ⟨[u],by simp [masks],phase_from_cover (by simp) ?_ hit count⟩
      ext x
      by_cases eq : x = u
      · simp [eq,a]
      · by_cases eq' : x = v <;> simp [eq,eq',b,Ne.symm distinct]
    · refine ⟨[v],by simp [masks],phase_from_cover (by simp) ?_ hit count⟩
      ext x
      by_cases eq : x = v
      · simp [eq,b]
      · by_cases eq' : x = u <;> simp [eq,eq',a,distinct]
    · refine ⟨[],by simp [masks],phase_from_cover (by simp) ?_ hit count⟩
      ext x
      by_cases eq : x = u <;> by_cases eq' : x = v <;> simp [eq,eq',a,b]
  · rintro ⟨selected,_,phase⟩
    exact cover_from_phase phase

theorem cut_base_lower {g : Edges} {boundary : List Nat} {k : Nat} (yes : Tie.FixedPoint.within (g,k)) :
    Articulation.baseCost (drop g boundary) ≤ k := by
  obtain ⟨s,cover,size⟩ := yes
  exact ((Articulation.optimum_base (drop g boundary)).2 s (fun e he => cover e (drop_iff.mp he).1)).trans size

theorem cut_full_payment (g : Edges) (boundary : List Nat) (k : Nat)
    (room : Articulation.baseCost (drop g boundary)+boundary.length ≤ k) : Tie.FixedPoint.within (g,k) := by
  obtain ⟨s,_,cover,size⟩ := (Articulation.optimum_base (drop g boundary)).1
  have internal : internalOK g boundary boundary = true := internal_ok_exact.mpr fun _ _ x _ => .inl x
  have empty : demand g boundary boundary = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro x hx
    obtain ⟨_,v,hv,missing,_⟩ := demand_exact.mp hx
    exact missing hv
  apply cover_from_phase (boundary := boundary) (selected := boundary)
  refine ⟨internal,by omega,s,cover,?_,by omega⟩
  simp [empty]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices
