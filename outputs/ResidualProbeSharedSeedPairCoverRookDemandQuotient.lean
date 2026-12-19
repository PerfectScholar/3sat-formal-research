import ResidualProbeSharedSeedPairCoverRookNestedCut

/-! Keep just the least already-paid cost for each future demand. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandQuotient

open CoverPlateau (minFold minFold_spec)

abbrev Row := List Nat × Nat
abbrev Table := List Row

def key (domain required : List Nat) : List Nat := domain.filter required.contains

theorem key_mem {domain required : List Nat} {x : Nat} :
    x ∈ key domain required ↔ x ∈ domain ∧ x ∈ required := by simp [key]

def normalize (domain : List Nat) (rows : Table) : Table :=
  rows.map fun r => (key domain r.1,r.2)

def keys (rows : Table) : List (List Nat) := (rows.map Prod.fst).dedup

def prices (rows : Table) (k : List Nat) : List Nat := (rows.filter fun r => r.1 == k).map Prod.snd

theorem prices_mem {rows : Table} {k : List Nat} {n : Nat} :
    n ∈ prices rows k ↔ (k,n) ∈ rows := by
  simp only [prices,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨s,m⟩,⟨h,eq⟩,same⟩
    cases eq
    cases same
    exact h
  · exact fun h => ⟨(k,n),⟨h,rfl⟩,rfl⟩

def least (rows : Table) (k : List Nat) : Nat :=
  let ns := prices rows k
  minFold ns (ns.headD 0)

theorem least_spec {rows : Table} {k : List Nat} (h : k ∈ keys rows) :
    (k,least rows k) ∈ rows ∧ ∀ n, (k,n) ∈ rows → least rows k ≤ n := by
  obtain ⟨⟨s,n⟩,raw,eq⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  cases eq
  have nonempty : prices rows s ≠ [] := fun no => by
    have member : n ∈ prices rows s := prices_mem.mpr raw
    simp [no] at member
  have fallback : (prices rows s).headD 0 ∈ prices rows s := by
    cases list : prices rows s with
    | nil => exact (nonempty list).elim
    | cons x tail => simp
  obtain ⟨seen,lower⟩ := minFold_spec (prices rows s) ((prices rows s).headD 0)
  have chosen : minFold (prices rows s) ((prices rows s).headD 0) ∈ prices rows s :=
    (List.mem_cons.mp seen).elim (fun eq => by rw [eq]; exact fallback) id
  exact ⟨prices_mem.mp chosen,
    fun _ member => lower _ (List.mem_cons_of_mem _ (prices_mem.mpr member))⟩

def merge (rows : Table) : Table := (keys rows).map fun k => (k,least rows k)

def compact (domain : List Nat) (rows : Table) : Table := merge (normalize domain rows)

def Cheaper (before after : Table) : Prop :=
  ∀ r ∈ before, ∃ t ∈ after, t.1 = r.1 ∧ t.2 ≤ r.2

theorem Cheaper.trans {xs ys zs : Table} (first : Cheaper xs ys) (second : Cheaper ys zs) : Cheaper xs zs := by
  intro r hr
  obtain ⟨t,ht,eq,le⟩ := first r hr
  obtain ⟨u,hu,same,less⟩ := second t ht
  exact ⟨u,hu,same.trans eq,less.trans le⟩

theorem merge_cheaper (rows : Table) : Cheaper rows (merge rows) := by
  intro r h
  have listed : r.1 ∈ keys rows := List.mem_dedup.mpr (List.mem_map_of_mem h)
  exact ⟨(r.1,least rows r.1),List.mem_map_of_mem listed,rfl,(least_spec listed).2 _ h⟩

theorem merge_sub (rows : Table) : merge rows ⊆ rows := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  exact (least_spec hk).1

theorem merge_reverse (rows : Table) : Cheaper (merge rows) rows :=
  fun r h => ⟨r,merge_sub rows h,rfl,Nat.le_refl _⟩

theorem compact_bound (domain : List Nat) (rows : Table) : (compact domain rows).length ≤ 2^domain.length := by
  have sub : keys (normalize domain rows) ⊆ domain.sublists' := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp hr
    exact List.mem_sublists'.mpr List.filter_sublist
  simpa only [compact,merge,keys,List.length_map,List.length_sublists'] using
    (List.nodup_dedup _).length_le_of_subset sub

def advance (transition : List Nat → Table) (rows : Table) : Table :=
  rows.flatMap (fun r => (transition r.1).map fun t => (t.1,r.2+t.2))

theorem normalize_cheaper {xs ys : Table} (h : Cheaper xs ys) (domain : List Nat) :
    Cheaper (normalize domain xs) (normalize domain ys) := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,eq,le⟩ := h x hx
  exact ⟨(key domain y.1,y.2),List.mem_map_of_mem hy,congrArg (key domain) eq,le⟩

theorem advance_cheaper {xs ys : Table} (h : Cheaper xs ys) (transition : List Nat → Table) :
    Cheaper (advance transition xs) (advance transition ys) := by
  intro r hr
  obtain ⟨x,hx,next⟩ := List.mem_flatMap.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp next
  obtain ⟨y,hy,eq,le⟩ := h x hx
  have same : t ∈ transition y.1 := eq.symm ▸ ht
  exact ⟨(t.1,y.2+t.2),List.mem_flatMap.mpr ⟨y,hy,List.mem_map_of_mem same⟩,rfl,Nat.add_le_add_right le _⟩

abbrev Stage := List Nat × (List Nat → Table)

def fullRun (stages : List Stage) (seed : Table) : Table :=
  stages.foldl (fun rows stage => normalize stage.1 (advance stage.2 rows)) seed

def compactRun (stages : List Stage) (seed : Table) : Table :=
  stages.foldl (fun rows stage => compact stage.1 (advance stage.2 rows)) seed

theorem run_equiv {xs ys : Table} (stageList : List Stage) (forward : Cheaper xs ys)
    (backward : Cheaper ys xs) :
    Cheaper (fullRun stageList xs) (compactRun stageList ys) ∧
    Cheaper (compactRun stageList ys) (fullRun stageList xs) := by
  induction stageList generalizing xs ys with
  | nil => exact ⟨forward,backward⟩
  | cons step rest ih =>
    exact ih (Cheaper.trans (normalize_cheaper (advance_cheaper forward step.2) step.1)
      (merge_cheaper (normalize step.1 (advance step.2 ys))))
      (Cheaper.trans (merge_reverse (normalize step.1 (advance step.2 ys)))
        (normalize_cheaper (advance_cheaper backward step.2) step.1))

theorem terminal_cheaper {xs ys : Table} (sub : Cheaper xs ys) (future : List Nat → Nat) {budget : Nat}
    (h : ∃ r ∈ xs, r.2 + future r.1 ≤ budget) : ∃ r ∈ ys, r.2 + future r.1 ≤ budget := by
  obtain ⟨r,hr,cost⟩ := h
  obtain ⟨t,ht,eq,le⟩ := sub r hr
  exact ⟨t,ht,(Nat.add_le_add_right le _).trans (by simpa only [eq] using cost)⟩

theorem run_exact (stageList : List Stage) (seed : Table) (future : List Nat → Nat) (budget : Nat) :
    (∃ r ∈ fullRun stageList seed, r.2 + future r.1 ≤ budget) ↔
      ∃ r ∈ compactRun stageList seed, r.2 + future r.1 ≤ budget := by
  have same : Cheaper seed seed := fun r h => ⟨r,h,rfl,Nat.le_refl _⟩
  obtain ⟨forward,backward⟩ := run_equiv stageList same same
  exact ⟨terminal_cheaper forward future,terminal_cheaper backward future⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandQuotient
