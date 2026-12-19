import ResidualProbeSharedSeedPairCoverProfitDemandEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite

open TwinQuotient (WeightedQuery)
open CoverPlateau (LocalCover LocalMin inner demand score)
open CoverFrontier (NamedChoices Proper Certified Saves ids gadget retable total sumGains)
open DemandUnions (Names)

theorem local_min_exists (g w : Edges) (xs : Names) (outside : Finset Nat) :
    ∃ c, LocalMin g w xs (demand g xs outside) c := by
  classical
  let pool := xs.toFinset.powerset.filter (LocalCover g xs (demand g xs outside))
  have all : LocalCover g xs (demand g xs outside) xs.toFinset := by
    refine ⟨Finset.Subset.rfl,fun _ h => List.mem_toFinset.mpr (CoverPlateau.mem_demand.mp h).1,?_⟩
    intro e he
    exact .inl (List.mem_toFinset.mpr (CoverPlateau.mem_inner.mp he).2.1)
  obtain ⟨s,hs,least⟩ := Finset.exists_min_image pool (score w)
    ⟨xs.toFinset,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,all⟩⟩
  refine ⟨score w s,⟨s,(Finset.mem_filter.mp hs).2,rfl⟩,?_⟩
  intro t ht
  exact least t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.1,ht⟩)

structure ProxyMin (edges weights : Edges) (keys outside : Finset Nat) (cost : Nat) : Prop where
  exists_cover : ∃ s, s ⊆ keys ∧ edgeCover edges (outside ∪ s) ∧ score weights s = cost
  lower : ∀ s, s ⊆ keys → edgeCover edges (outside ∪ s) → cost ≤ score weights s

theorem ProxyMin.retable_eq {edges before after : Edges} {keys outside : Finset Nat} {cost : Nat}
    (h : ProxyMin edges before keys outside cost)
    (same : ∀ s ⊆ keys, score after s = score before s) :
    ProxyMin edges after keys outside cost := by
  obtain ⟨s,scope,hit,value⟩ := h.exists_cover
  exact ⟨⟨s,scope,hit,(same s scope).trans value⟩,
    fun t fits covered => (h.lower t fits covered).trans_eq (same t fits).symm⟩

theorem proxy_min {q : WeightedQuery} {xs : Names} {rows : NamedChoices} {high localCost : Nat}
    {outside : Finset Nat} (active : outside ⊆ (vertices q.1.1).toFinset)
    (good : Proper q.1.1 xs rows) (info : Certified q xs high (rows.map Prod.snd))
    (oldMin : LocalMin q.1.1 q.1.2 xs (demand q.1.1 xs outside) localCost) :
    ∃ cost, ProxyMin (gadget rows) (retable q.1.2 rows) (ids rows) outside cost ∧
      cost + high = localCost + sumGains rows := by
  let all := total q.1.2 rows
  let saving := high-localCost
  have feasible : localCost ≤ high := by
    obtain ⟨s,hit,cost⟩ := (info outside 0).mp (.inl rfl)
    exact (oldMin.lower s hit).trans (by omega)
  obtain ⟨original,hit,value⟩ := oldMin.exists_cover
  have allowed : Saves (rows.map Prod.snd) outside saving := (info outside saving).mpr
    ⟨original,hit,by dsimp [saving]; omega⟩
  obtain ⟨t,scope,covers,bound⟩ :=
    (CoverFrontier.gadget_exact (table := q.1.2) good active saving).mp allowed
  change score (retable q.1.2 rows) t + saving ≤ all at bound
  have lower (s : Finset Nat) (fits : s ⊆ ids rows) (hit : edgeCover (gadget rows) (outside ∪ s)) :
      all-saving ≤ score (retable q.1.2 rows) s := by
    let d := all - score (retable q.1.2 rows) s
    have small : score (retable q.1.2 rows) s ≤ all := Finset.sum_le_sum_of_subset fits
    have proof := (CoverFrontier.gadget_exact (table := q.1.2) good active d).mpr
      ⟨s,fits,hit,by change score (retable q.1.2 rows) s + d ≤ all; dsimp [d]; omega⟩
    obtain ⟨old,works,limit⟩ := (info outside d).mp proof
    have best := oldMin.lower old works
    dsimp [saving,d] at *
    omega
  have exactCost : score (retable q.1.2 rows) t = all-saving := by
    have bottom := lower t scope covers
    omega
  have allEq : all = sumGains rows := CoverFrontier.total_eq good.unique
  refine ⟨all-saving,⟨⟨t,scope,covers,exactCost⟩,lower⟩,?_⟩
  have sum : all-saving+high = localCost+all := by dsimp [saving] at *; omega
  exact sum.trans (congrArg (localCost+·) allEq)

def Supported (active keys : Finset Nat) (edges : Edges) : Prop :=
  ∀ e ∈ edges, (e.1 ∈ active ∨ e.1 ∈ keys) ∧ (e.2 ∈ active ∨ e.2 ∈ keys)

theorem gadget_supported {active : Finset Nat} {rows : NamedChoices}
    (visible : ∀ r ∈ rows, r.2.1.toFinset ⊆ active) :
    Supported active (ids rows) (gadget rows) := by
  intro ⟨a,b⟩ he
  rcases List.mem_append.mp he with inside | attach
  · obtain ⟨ha,hb,_⟩ := CoverFrontier.mem_clique.mp inside
    exact ⟨.inr ha,.inr hb⟩
  · obtain ⟨r,hr,rfl,hb⟩ := CoverFrontier.mem_links.mp attach
    exact ⟨.inr (CoverFrontier.mem_ids.mpr ⟨r,hr,rfl⟩),.inl (visible _ hr (List.mem_toFinset.mpr hb))⟩

theorem proxy_append {active a b outside : Finset Nat} {left right w : Edges} {ca cb : Nat}
    (safe : Disjoint active (a ∪ b)) (apart : Disjoint a b)
    (leftScope : Supported active a left) (rightScope : Supported active b right)
    (oldLeft : ProxyMin left w a outside ca) (oldRight : ProxyMin right w b outside cb) :
    ProxyMin (left++right) w (a ∪ b) outside (ca+cb) := by
  have restrict {key parent : Finset Nat} {g : Edges}
      (frame : Supported active key g) (avoid : Disjoint active parent) (s : Finset Nat) (sup : s ⊆ parent)
      (hit : edgeCover g (outside ∪ s)) :
      edgeCover g (outside ∪ (s ∩ key)) := by
    intro e he
    have narrow {x : Nat} (location : x ∈ active ∨ x ∈ key) (answer : x ∈ outside ∪ s) :
        x ∈ outside ∪ (s ∩ key) := by
      rcases Finset.mem_union.mp answer with exterior | interior
      · exact Finset.mem_union_left _ exterior
      · have keyIn := location.resolve_left (fun outer => Finset.disjoint_left.mp avoid outer (sup interior))
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨interior,keyIn⟩)
    exact (hit e he).imp (narrow (frame e he).1) (narrow (frame e he).2)
  constructor
  · obtain ⟨s,hs,ls,cs⟩ := oldLeft.exists_cover
    obtain ⟨t,ht,rt,ct⟩ := oldRight.exists_cover
    refine ⟨s ∪ t,Finset.union_subset (hs.trans Finset.subset_union_left) (ht.trans Finset.subset_union_right),?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with l | r
      · have sub : outside ∪ s ⊆ outside ∪ (s ∪ t) :=
          Finset.union_subset Finset.subset_union_left (Finset.subset_union_left.trans Finset.subset_union_right)
        exact (ls e l).imp (fun h => sub h) (fun h => sub h)
      · have sub : outside ∪ t ⊆ outside ∪ (s ∪ t) :=
          Finset.union_subset Finset.subset_union_left (Finset.subset_union_right.trans Finset.subset_union_right)
        exact (rt e r).imp (fun h => sub h) (fun h => sub h)
    · exact (Finset.sum_union (apart.mono hs ht)).trans (congrArg₂ (· + ·) cs ct)
  · intro s hs hit
    have ls := restrict leftScope safe s hs (fun e he => hit e (List.mem_append_left _ he))
    have rt := restrict rightScope safe s hs (fun e he => hit e (List.mem_append_right _ he))
    have one := oldLeft.lower _ Finset.inter_subset_right ls
    have two := oldRight.lower _ Finset.inter_subset_right rt
    have dis := apart.mono (Finset.inter_subset_right (s₁ := s) (s₂ := a))
      (Finset.inter_subset_right (s₁ := s) (s₂ := b))
    have same : (s ∩ a) ∪ (s ∩ b) = s := by
      ext x
      simp only [Finset.mem_union,Finset.mem_inter]
      exact ⟨fun h => h.elim And.left And.left,fun h => (Finset.mem_union.mp (hs h)).imp
        (fun a => ⟨h,a⟩) (fun b => ⟨h,b⟩)⟩
    have mass : score w (s ∩ a) + score w (s ∩ b) = score w s := by
      calc
        _ = score w ((s ∩ a) ∪ (s ∩ b)) :=
          (Finset.sum_union (f := TwinQuotient.readWeight w) dis).symm
        _ = _ := congrArg (score w) same
    exact (Nat.add_le_add one two).trans_eq mass

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite
