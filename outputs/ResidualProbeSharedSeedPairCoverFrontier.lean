import ResidualProbeSharedSeedPairCoverPlateauSearch

/-! Retain the distinct positive local savings that can be optimal at some exterior. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open CoverPlateau (LocalCover LocalMin ports need demand allNeed score costRows listScore readCost)
open TwinQuotient (WeightedQuery)
open WeightedTwins (adjacent_iff)

abbrev Choice := List Nat × Nat
abbrev Choices := List Choice

def Compatible (row : Choice) (outside : Finset Nat) : Prop := row.1.toFinset ⊆ outside

def Saves (rows : Choices) (outside : Finset Nat) (d : Nat) : Prop :=
  d = 0 ∨ ∃ row ∈ rows, Compatible row outside ∧ d ≤ row.2

def Dominates (a b : Choice) : Prop := Compatible a b.1.toFinset ∧ b.2 ≤ a.2

def Strict (a b : Choice) : Prop := Dominates a b ∧ ¬ Dominates b a

def contained (xs ys : List Nat) : Bool := xs.all ys.contains

theorem contained_iff {xs ys : List Nat} :
    contained xs ys = true ↔ xs.toFinset ⊆ ys.toFinset := by
  simp [contained,List.all_eq_true,Finset.subset_iff]

def dominates (a b : Choice) : Bool := contained a.1 b.1 && decide (b.2 ≤ a.2)

theorem dominates_iff {a b : Choice} : dominates a b = true ↔ Dominates a b := by
  simp [dominates,Dominates,Compatible,contained_iff]

def strictly (a b : Choice) : Bool := dominates a b && !dominates b a

theorem strictly_iff {a b : Choice} : strictly a b = true ↔ Strict a b := by
  have negative : (!dominates b a) = true ↔ ¬Dominates b a := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr dominates_iff
  simp only [strictly,Bool.and_eq_true,dominates_iff,negative,Strict]

def frontier (rows : Choices) : Choices :=
  rows.dedup.filter fun r => decide (0 < r.2) && !(rows.any fun s => strictly s r)

theorem mem_frontier {rows : Choices} {r : Choice} :
    r ∈ frontier rows ↔ r ∈ rows ∧ 0 < r.2 ∧ ∀ s ∈ rows, ¬Strict s r := by
  have noBetter : (!(rows.any fun s => strictly s r)) = true ↔ ∀ s ∈ rows, ¬Strict s r := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    constructor
    · intro none s hs better
      exact none (List.any_eq_true.mpr ⟨s,hs,strictly_iff.mpr better⟩)
    · intro none yes
      obtain ⟨s,hs,better⟩ := List.any_eq_true.mp yes
      exact none s hs (strictly_iff.mp better)
  simp only [frontier,List.mem_filter,List.mem_dedup,Bool.and_eq_true,decide_eq_true_eq,noBetter]

theorem dominates_trans {a b c : Choice} (ab : Dominates a b) (bc : Dominates b c) : Dominates a c :=
  ⟨ab.1.trans bc.1,bc.2.trans ab.2⟩

theorem frontier_dominates {rows : Choices} {r : Choice} (inside : r ∈ rows) (positive : 0 < r.2) :
    ∃ s ∈ frontier rows, Dominates s r := by
  classical
  let cap := ∑ x ∈ rows.toFinset, x.2
  let measure (x : Choice) := cap-x.2+x.1.toFinset.card
  let options := rows.toFinset.filter fun x => Dominates x r
  have keeps {x : Choice} : x ∈ options ↔ x ∈ rows ∧ Dominates x r := by simp [options]
  have existsOption : options.Nonempty := ⟨r,keeps.mpr ⟨inside,Finset.Subset.rfl,le_rfl⟩⟩
  obtain ⟨s,hs,least⟩ := Finset.exists_min_image options measure existsOption
  obtain ⟨inRows,dom⟩ := keeps.mp hs
  refine ⟨s,mem_frontier.mpr ⟨inRows,positive.trans_le dom.2,?_⟩,dom⟩
  intro t ht better
  have capT : t.2 ≤ cap :=
    Finset.single_le_sum (f := Prod.snd) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr ht)
  have capS : s.2 ≤ cap := (better.1.2).trans capT
  have gain := better.1.2
  have cardLe := Finset.card_le_card better.1.1
  have tooSmall : measure t < measure s := by
    dsimp [measure]
    by_cases more : s.2 < t.2
    · omega
    · have reverseLe : t.2 ≤ s.2 := by omega
      have different : ¬ s.1.toFinset ⊆ t.1.toFinset := fun inc => better.2 ⟨inc,reverseLe⟩
      have strict := Finset.card_lt_card (ssubset_of_subset_of_ne better.1.1 (fun eq =>
        different (eq ▸ Finset.Subset.rfl)))
      omega
  exact (Nat.not_lt_of_ge (least t (keeps.mpr ⟨ht,dominates_trans better.1 dom⟩))) tooSmall

theorem frontier_exact (rows : Choices) (outside : Finset Nat) (d : Nat) :
    Saves (frontier rows) outside d ↔ Saves rows outside d := by
  constructor
  · rintro (zero | ⟨row,h,ok,gain⟩)
    · exact .inl zero
    · exact .inr ⟨row,(mem_frontier.mp h).1,ok,gain⟩
  · rintro (zero | ⟨row,h,ok,gain⟩)
    · exact .inl zero
    by_cases pos : 0 < row.2
    · obtain ⟨kept,inside,better⟩ := frontier_dominates h pos
      exact .inr ⟨kept,inside,better.1.trans ok,gain.trans better.2⟩
    · exact .inl (by omega)

theorem exposed_choice {rows summary : Choices} {r : Choice} (h : r ∈ frontier rows)
    (sub : summary ⊆ rows) (replay : Saves summary r.1.toFinset r.2) :
    ∃ s ∈ summary, s.1.toFinset = r.1.toFinset ∧ s.2 = r.2 := by
  have ⟨_,positive,noBetter⟩ := mem_frontier.mp h
  rcases replay with eq | ⟨s,hs,compatible,gain⟩
  · omega
  have dom : Dominates s r := ⟨compatible,gain⟩
  have same := Classical.byContradiction (fun reverse => noBetter s (sub hs) ⟨dom,reverse⟩)
  exact ⟨s,hs,Finset.Subset.antisymm compatible same.1,Nat.le_antisymm same.2 gain⟩

theorem frontier_idempotent (rows : Choices) : frontier (frontier rows) = frontier rows := by
  change ((frontier rows).dedup.filter fun r =>
    decide (0 < r.2) && !((frontier rows).any fun s => strictly s r)) = frontier rows
  have unique : (frontier rows).Nodup := (List.nodup_dedup _).filter _
  rw [List.dedup_eq_self.mpr unique]
  apply List.filter_eq_self.mpr
  intro r hr
  have info := mem_frontier.mp hr
  have none : ((frontier rows).any fun s => strictly s r) = false := by
    rw [Bool.eq_false_iff]
    intro accepted
    obtain ⟨s,hs,strict⟩ := List.any_eq_true.mp accepted
    exact info.2.2 _ (mem_frontier.mp hs).1 (strictly_iff.mp strict)
  simp [none,info.2.1]

def conflicts (g : Edges) (xs chosen : List Nat) : List Nat :=
  (ports g xs).filter fun z => !(contained (need g xs z) chosen)

theorem mem_conflicts {g : Edges} {xs chosen : List Nat} {z : Nat} :
    z ∈ conflicts g xs chosen ↔ z ∈ ports g xs ∧ ¬ (need g xs z).toFinset ⊆ chosen.toFinset := by
  have fails : (!(contained (need g xs z) chosen)) = true ↔
      ¬ (need g xs z).toFinset ⊆ chosen.toFinset := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr contained_iff
  simp only [conflicts,List.mem_filter,fails]

theorem conflicts_exact (g : Edges) (xs chosen : List Nat) (outside : Finset Nat) :
    Compatible (conflicts g xs chosen,0) outside ↔ demand g xs outside ⊆ chosen.toFinset := by
  classical
  change (conflicts g xs chosen).toFinset ⊆ outside ↔ _
  constructor
  · intro h x hx
    obtain ⟨inside,z,hz,missing,edge⟩ := CoverPlateau.mem_demand.mp hx
    by_contra absent
    have needX := List.mem_toFinset.mpr (CoverPlateau.mem_need.mpr ⟨inside,edge⟩)
    exact missing (h (List.mem_toFinset.mpr (mem_conflicts.mpr ⟨hz,fun sub => absent (sub needX)⟩)))
  · intro h z hz
    obtain ⟨port,fail⟩ := mem_conflicts.mp (List.mem_toFinset.mp hz)
    by_contra missing
    apply fail
    intro x hx
    obtain ⟨inside,edge⟩ := CoverPlateau.mem_need.mp (List.mem_toFinset.mp hx)
    exact h (CoverPlateau.mem_demand.mpr ⟨inside,z,port,missing,edge⟩)

def ceiling (cap : Nat) (q : WeightedQuery) (xs : List Nat) : Nat :=
  readCost (costRows cap q xs) (listScore q.1.2 xs) (allNeed q.1.1 xs)

def savingsRows (cap : Nat) (q : WeightedQuery) (xs : List Nat) : Choices :=
  let high := ceiling cap q xs
  (costRows cap q xs).map fun p => (conflicts q.1.1 xs p.1,high-p.2)

def Certified (q : WeightedQuery) (xs : List Nat) (high : Nat) (rows : Choices) : Prop :=
  ∀ outside d, Saves rows outside d ↔
    ∃ s, LocalCover q.1.1 xs (demand q.1.1 xs outside) s ∧ score q.1.2 s + d ≤ high

theorem costRows_exact {cap : Nat} {q : WeightedQuery} {xs : List Nat} {s : Finset Nat}
    (distinct : xs.Nodup) (fit : xs.length ≤ cap) :
    LocalCover q.1.1 xs ∅ s ↔ ∃ row ∈ costRows cap q xs,
      row.1.toFinset = s ∧ row.2 = score q.1.2 s := by
  simp only [costRows,Pendant.alternatives_complete fit,List.mem_map,List.mem_filter,List.mem_sublists',
    Pendant.hits_exact]
  constructor
  · rintro ⟨legal,_,hit⟩
    classical
    let chosen := xs.filter fun x => decide (x ∈ s)
    have same : chosen.toFinset = s := by
      ext x
      simp only [chosen,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (legal h),h⟩⟩
    exact ⟨(chosen,listScore q.1.2 chosen),⟨chosen,⟨List.filter_sublist,same.symm ▸ hit⟩,rfl⟩,
      same,(CoverPlateau.listScore_eq _ (distinct.filter _)).trans (congrArg (score q.1.2) same)⟩
  · rintro ⟨_,⟨chosen,⟨sub,hit⟩,rfl⟩,rfl,_⟩
    exact ⟨fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h)),Finset.empty_subset _,hit⟩

theorem savings_certified {cap : Nat} {q : WeightedQuery} {xs : List Nat}
    (distinct : xs.Nodup) (fit : xs.length ≤ cap) :
    Certified q xs (ceiling cap q xs) (savingsRows cap q xs) := by
  intro outside d
  let high := ceiling cap q xs
  have total : LocalMin q.1.1 q.1.2 xs (allNeed q.1.1 xs).toFinset high :=
    CoverPlateau.readCost_exact distinct fit (fun _ h => (CoverPlateau.mem_allNeed.mp h).1)
  constructor
  · intro permits
    by_cases zero : d = 0
    · obtain ⟨s,localHit,cost⟩ := total.exists_cover
      refine ⟨s,CoverPlateau.localCover_shrink localHit ?_,by omega⟩
      intro x hx
      obtain ⟨inside,z,hz,_,edge⟩ := CoverPlateau.mem_demand.mp hx
      exact List.mem_toFinset.mpr (CoverPlateau.mem_allNeed.mpr ⟨inside,z,hz,edge⟩)
    · obtain ⟨r,inRows,compatible,gain⟩ := permits.resolve_left zero
      obtain ⟨row,rowIn,rfl⟩ := List.mem_map.mp inRows
      obtain ⟨s,details,rfl⟩ := List.mem_map.mp rowIn
      obtain ⟨sub,hit⟩ := List.mem_filter.mp details
      have selection : s.Sublist xs := List.mem_sublists'.mp ((Pendant.alternatives_complete fit) ▸ sub)
      have cost := CoverPlateau.listScore_eq q.1.2 (selection.nodup distinct)
      have demandOK := (conflicts_exact q.1.1 xs s outside).mp compatible
      refine ⟨s.toFinset,⟨fun _ h => List.mem_toFinset.mpr (selection.subset (List.mem_toFinset.mp h)),
        demandOK,Pendant.hits_exact.mp hit⟩,?_⟩
      change d ≤ high-listScore q.1.2 s at gain
      omega
  · rintro ⟨s,localHit,limit⟩
    obtain ⟨row,inRows,eq,cost⟩ := (costRows_exact distinct fit).mp
      (CoverPlateau.localCover_shrink localHit (Finset.empty_subset _))
    refine .inr ⟨(conflicts q.1.1 xs row.1,high-row.2),List.mem_map.mpr ⟨row,inRows,rfl⟩,?_,?_⟩
    · apply (conflicts_exact q.1.1 xs row.1 outside).mpr
      rw [eq]
      exact localHit.2.1
    · change score q.1.2 s + d ≤ high at limit
      omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier
