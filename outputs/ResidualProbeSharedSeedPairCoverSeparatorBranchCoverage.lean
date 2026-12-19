import ResidualProbeSharedSeedPairCoverSeparatorUniform

/-! Connected graphs with arbitrarily large minimum cuts in the logarithmic range. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Coverage

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk)
open CoverSeparator (screen)
open CoverPlateau (score)
open TwinQuotient (WeightedQuery readWeight weightedWithin)

def matching (k : Nat) : Edges := (List.range k).map fun i => (i,k+i)

def links (k : Nat) : Edges := (List.range (k-1)).map fun i => (i,i+1)

def fan (k : Nat) : Edges := (List.range (2^k)).map fun i => (0,2*k+i)

def hubs (k : Nat) : Edges := (matching k ++ links k) ++ fan k

theorem matching_in {k i : Nat} (hi : i < k) : (i,k+i) ∈ hubs k :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem from_hub {k : Nat} (positive : 0 < k) {e : Nat × Nat} (inGraph : e ∈ hubs k) : e.1 < k := by
  rcases List.mem_append.mp inGraph with before | leaf
  · rcases List.mem_append.mp before with spoke | chain
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp spoke
      exact List.mem_range.mp hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp chain
      have range := List.mem_range.mp hi
      omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp leaf
    exact positive

theorem all_connected {k x : Nat} (positive : 0 < k) (active : x ∈ vertices (hubs k)) :
    Walk (hubs k) 0 x := by
  have reach (i : Nat) (hi : i < k) : Walk (hubs k) 0 i := by
    induction i with
    | zero => exact .refl
    | succ i prior =>
      have range : i < k-1 := by omega
      have step : (i,i+1) ∈ hubs k := List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr range,rfl⟩))
      exact (prior (by omega)).tail (.inl step)
  obtain ⟨e,he,ends⟩ := vertices_iff.mp active
  have start := reach e.1 (from_hub positive he)
  exact ends.elim (fun eq => eq ▸ start) (fun eq => eq ▸ start.tail (.inl he))

theorem hubs_size {k : Nat} (positive : 0 < k) :
    (vertices (hubs k)).length = 2*k+2^k := by
  have nonnegative : 0 ≤ 2^k := Nat.zero_le _
  have first {e : Nat × Nat} (he : e ∈ hubs k) : e.1 < 2*k+2^k := by
    have left := from_hub positive he
    omega
  have last {e : Nat × Nat} (he : e ∈ hubs k) : e.2 < 2*k+2^k := by
    rcases List.mem_append.mp he with before | leaf
    · rcases List.mem_append.mp before with spoke | chain
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp spoke
        have bound := List.mem_range.mp hi
        change k+i < _
        omega
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp chain
        have bound := List.mem_range.mp hi
        change i+1 < _
        omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp leaf
      have bound := List.mem_range.mp hi
      change 2*k+i < _
      omega
  have names : (vertices (hubs k)).toFinset = Finset.range (2*k+2^k) := by
    ext x
    rw [List.mem_toFinset,Finset.mem_range]
    constructor
    · intro active
      obtain ⟨e,he,side⟩ := vertices_iff.mp active
      exact side.elim (fun eq => eq ▸ first he) (fun eq => eq ▸ last he)
    · intro size
      by_cases small : x < k
      · exact vertices_iff.mpr ⟨(x,k+x),matching_in small,.inl rfl⟩
      · by_cases medium : x < 2*k
        · have eq : k+(x-k) = x := by omega
          exact vertices_iff.mpr ⟨(x-k,k+(x-k)),matching_in (by omega),.inr eq.symm⟩
        · have eq : 2*k+(x-2*k) = x := by omega
          have bound : x-2*k < 2^k := by omega
          exact vertices_iff.mpr ⟨(0,2*k+(x-2*k)),
            List.mem_append_right _ (List.mem_map.mpr ⟨x-2*k,List.mem_range.mpr bound,rfl⟩),.inr eq.symm⟩
  have distinct : (vertices (hubs k)).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup distinct,names,Finset.card_range]

theorem hubs_cut_valid {k : Nat} (positive : 0 < k) :
    screen 1 (hubs k) (vertices (hubs k)) (List.range k) = true := by
  let survivors := (CoverSeparator.remaining (vertices (hubs k)) (List.range k).dedup).dedup
  have noEdges : CoverPlateau.inner (hubs k) survivors = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨before,inside,_⟩ := CoverPlateau.mem_inner.mp he
    have keep := (mem_alive.mp inside).2
    exact keep (List.mem_dedup.mpr (List.mem_range.mpr (from_hub positive before)))
  have empty : Components.split [] = [] := rfl
  have names : vertices ([] : Edges) = [] := rfl
  change (CoverAdditive.parts (hubs k) survivors).all _ = true
  rw [CoverAdditive.parts,noEdges,CoverAdditive.partition,empty]
  simp [CoverAdditive.isolated,names]

private theorem cover_choices {k : Nat} {s : Finset Nat} (all : ∀ i < k, i ∈ s ∨ k+i ∈ s) :
    ∃ picked, picked ⊆ s ∧ picked ⊆ (vertices (hubs k)).toFinset ∧ picked.card = k := by
  let chosen (i : Nat) := if i ∈ s then i else k+i
  let picked := (Finset.range k).image chosen
  have legal {x : Nat} (hx : x ∈ picked) :
      ∃ i < k, x = chosen i := by
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hx
    exact ⟨i,Finset.mem_range.mp hi,eq.symm⟩
  refine ⟨picked,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := legal hx
    unfold chosen
    split
    · assumption
    · exact (all i hi).resolve_left ‹i ∉ s›
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := legal hx
    have edge := matching_in hi
    unfold chosen
    split
    · exact List.mem_toFinset.mpr (vertices_iff.mpr ⟨(i,k+i),edge,.inl rfl⟩)
    · exact List.mem_toFinset.mpr (vertices_iff.mpr ⟨(i,k+i),edge,.inr rfl⟩)
  · have inj : Set.InjOn chosen (↑(Finset.range k) : Set Nat) := by
      intro i hi j hj eq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      unfold chosen at eq
      split at eq <;> split at eq <;> omega
    rw [show picked.card = ((Finset.range k).image chosen).card from rfl,
      Finset.card_image_of_injOn inj,Finset.card_range]

theorem hubs_cut_lower {k : Nat} {cut : List Nat}
    (valid : screen 1 (hubs k) (vertices (hubs k)) cut = true) :
    k ≤ cut.length := by
  have choice (i : Nat) (hi : i < k) : i ∈ cut.toFinset ∨ k+i ∈ cut.toFinset := by
    have match_ := matching_in hi
    have first := vertices_iff.mpr ⟨(i,k+i),match_,.inl rfl⟩
    have second := vertices_iff.mpr ⟨(i,k+i),match_,.inr rfl⟩
    have h : Witness 1 (hubs k) (vertices (hubs k)) [i,k+i] :=
      ⟨rfl,by simp; omega,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | rest
          · exact first
          · obtain rfl := List.mem_singleton.mp rest
            exact second,
        .attach (.single (k+i)) ⟨k+i,by simp,.inr match_⟩⟩
    obtain ⟨x,hx,hcut⟩ := witness_hits h (fun _ h => h) valid
    rcases List.mem_cons.mp hx with rfl | rest
    · exact .inl (List.mem_toFinset.mpr hcut)
    · obtain rfl := List.mem_singleton.mp rest
      exact .inr (List.mem_toFinset.mpr hcut)
  obtain ⟨s,sub,_,count⟩ := cover_choices choice
  rw [← count]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

def input (k budget : Nat) : WeightedInput :=
  ((((hubs k),(vertices (hubs k)).map fun x => (x,1)),budget),k)

private theorem hubs_weight {k x : Nat} (hx : x ∈ vertices (hubs k)) :
    readWeight ((vertices (hubs k)).map fun x => (x,1)) x = 1 := by
  let table := (vertices (hubs k)).map fun x => (x,1)
  change readWeight table x = 1
  unfold readWeight
  cases chosen : table.find? (fun p => p.1 == x) with
  | none =>
    have row : (x,1) ∈ table := List.mem_map.mpr ⟨x,hx,rfl⟩
    exact (List.find?_eq_none.mp chosen _ row (by simp)).elim
  | some row =>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some chosen)
    rfl

private theorem hubs_score {k : Nat} {s : Finset Nat} (inside : s ⊆ (vertices (hubs k)).toFinset) :
    score ((vertices (hubs k)).map fun x => (x,1)) s = s.card := by
  calc
    _ = ∑ _ ∈ s, (1 : Nat) :=
      Finset.sum_congr rfl fun _ hx => hubs_weight (List.mem_toFinset.mp (inside hx))
    _ = _ := by simp

theorem hubs_cost {k budget : Nat} (positive : 0 < k) : weightedWithin (input k budget).1 ↔ k ≤ budget := by
  constructor
  · rintro ⟨s,hit,limit⟩
    have choices (i : Nat) (hi : i < k) : i ∈ s ∨ k+i ∈ s := hit (i,k+i) (matching_in hi)
    obtain ⟨picked,sub,active,count⟩ := cover_choices choices
    have price : score (input k budget).1.1.2 picked = k := (hubs_score active).trans count
    have lower : score (input k budget).1.1.2 picked ≤ score (input k budget).1.1.2 s :=
      Finset.sum_le_sum_of_subset sub
    rw [price] at lower
    exact lower.trans limit
  · intro bound
    let s := Finset.range k
    have active : s ⊆ (vertices (hubs k)).toFinset := fun i hi =>
      List.mem_toFinset.mpr (vertices_iff.mpr ⟨(i,k+i),matching_in (Finset.mem_range.mp hi),.inl rfl⟩)
    refine ⟨s,fun e he => .inl (Finset.mem_range.mpr (from_hub positive he)),?_⟩
    change score ((vertices (hubs k)).map fun x => (x,1)) s ≤ budget
    rwa [hubs_score active,show s.card = k from Finset.card_range k]

theorem hubs_permitted (k budget : Nat) : permitted (cutQuery (input k budget)) = true := by
  let leaves := (List.range (2^k)).map (2*k+·)
  have unique : leaves.Nodup := List.nodup_range.map
    (show Function.Injective (fun x : Nat => 2*k+x) by intro a b eq; exact Nat.add_left_cancel eq)
  have active : leaves ⊆ vertices (hubs k) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact vertices_iff.mpr ⟨(0,2*k+i),List.mem_append_right _
      (List.mem_map.mpr ⟨i,hi,rfl⟩),.inr rfl⟩
  have enough := unique.length_le_of_subset active
  change decide (2^k ≤ (vertices (hubs k)).length+1) = true
  apply decide_eq_true
  exact (show 2^k ≤ (vertices (hubs k)).length from by simpa [leaves] using enough).trans (Nat.le_succ _)

theorem hubs_solve_some {k : Nat} (positive : 0 < k) (budget : Nat) :
    (boundedSolve 1 (input k budget)).isSome = true := by
  cases h : boundedSolve 1 (input k budget) with
  | none =>
    have misses := (boundedSolve_none (hubs_permitted k budget)).mp h
    have rootIn : List.range k ⊆ vertices (hubs k) := fun _ hi =>
      vertices_iff.mpr ⟨_,matching_in (List.mem_range.mp hi),.inl rfl⟩
    have no := misses (List.range k) rootIn (by simp [input])
    simp [input,hubs_cut_valid positive] at no
  | some result => rfl

theorem hubs_solve {k budget : Nat} (positive : 0 < k) :
    boundedSolve 1 (input k budget) = some (decide (k ≤ budget)) := by
  have yes := hubs_solve_some positive budget
  cases result : boundedSolve 1 (input k budget) with
  | none => simp [result] at yes
  | some answer =>
    have eq : answer = decide (k ≤ budget) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using ((boundedSolve_exact result).trans (hubs_cost positive))
    exact congrArg some eq

theorem hubs_run {k budget : Nat} (positive : 0 < k) :
    run 1 (input k budget).1 = some (decide (k ≤ budget)) := by
  cases result : run 1 (input k budget).1 with
  | none =>
    have rejects := run_none.mp result
    have rootIn : List.range k ⊆ vertices (hubs k) := fun _ hi =>
      vertices_iff.mpr ⟨_,matching_in (List.mem_range.mp hi),.inl rfl⟩
    have allowed : 2^k ≤ (vertices (hubs k)).length+1 := of_decide_eq_true (hubs_permitted k budget)
    have no := rejects (List.range k) rootIn (by simpa)
    simp [input,hubs_cut_valid positive] at no
  | some answer =>
    have eq : answer = decide (k ≤ budget) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using ((run_exact result).trans (hubs_cost positive))
    exact congrArg some eq

theorem small_control :
    boundedSolve 1 (CoverSeparator.Coverage.triangle 2,2) = some true ∧
    boundedSolve 1 (CoverSeparator.Coverage.triangle 1,2) = some false ∧
    boundedSolve 1 (CoverSeparator.Coverage.triangle 2,1) = none ∧
    boundedSolve 1 (CoverSeparator.Coverage.triangle 2,3) = none ∧
    run 1 (CoverSeparator.Coverage.triangle 2) = some true := by
  decide +kernel

theorem zero_cap_control :
    obstruction 0 [] [0,1] = some [0] ∧
      obstruction 1 [] [0,1] = none ∧
      find 2 0 [] [0,1,2] = none ∧ (find 3 0 [] [0,1,2]).isSome = true := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Coverage
