import ResidualProbeSharedSeedPairCoverRookLayout

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout

def rank (keys : List Nat) (key : Nat) : Nat :=
  ((List.range keys.length).find? (fun i => keys.getD i 0 == key)).getD keys.length

theorem rank_spec {keys : List Nat} {key : Nat} (present : key ∈ keys) :
    rank keys key < keys.length ∧ keys.getD (rank keys key) 0 = key := by
  obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp present
  have yes : keys.getD i 0 = key := by simpa [List.getD,List.getElem?_eq_getElem hi] using atI
  cases h : (List.range keys.length).find? (fun j => keys.getD j 0 == key) with
  | none =>
    have miss := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    rw [beq_iff_eq.mpr yes] at miss
    simp at miss
  | some j =>
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have value := beq_iff_eq.mp (List.find?_some (p := fun j => keys.getD j 0 == key) h)
    simpa only [rank,h,Option.getD_some] using And.intro inside value

theorem rank_eq_iff {keys : List Nat} {a b : Nat} (first : a ∈ keys) (second : b ∈ keys) :
    rank keys a = rank keys b ↔ a = b := by
  refine ⟨fun h => ?_,fun h => congrArg (rank keys) h⟩
  exact (rank_spec first).2.symm.trans ((congrArg (fun i => keys.getD i 0) h).trans (rank_spec second).2)

def denseCell (cs : Layout) (c : Cell) : Cell :=
  (c.1,(rank (cs.map fun a => a.2.1) c.2.1,rank (cs.map fun a => a.2.2) c.2.2))

def dense (cs : Layout) : Layout := cs.map (denseCell cs)

theorem dense_labels (cs : Layout) : labels (dense cs) = labels cs := by
  simp [dense,labels,List.map_map,denseCell,Function.comp_def]

theorem dense_conflict {cs : Layout} {a b : Cell} (ha : a ∈ cs) (hb : b ∈ cs) :
    conflict (denseCell cs a) (denseCell cs b) = true ↔ conflict a b = true := by
  simp only [conflict_iff,denseCell]
  rw [rank_eq_iff (List.mem_map_of_mem ha) (List.mem_map_of_mem hb),
    rank_eq_iff (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)]

theorem dense_good {cs : Layout} (names : (labels cs).Nodup) (cells : (places cs).Nodup) :
    Good (dense cs) := by
  refine ⟨by simpa only [dense_labels] using names,?_⟩
  constructor
  · simp only [places,dense,List.map_map]
    apply List.Nodup.map_on _ (List.Nodup.of_map Prod.fst names)
    intro a ha b hb matchCoord
    have ea := (rank_eq_iff (List.mem_map_of_mem (f := fun c : Cell => c.2.1) ha)
      (List.mem_map_of_mem hb)).mp (congrArg Prod.fst matchCoord)
    have eb := (rank_eq_iff (List.mem_map_of_mem (f := fun c : Cell => c.2.2) ha)
      (List.mem_map_of_mem hb)).mp (congrArg Prod.snd matchCoord)
    exact List.inj_on_of_nodup_map cells ha hb (Prod.ext ea eb)
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    constructor
    · simpa only [dense,denseCell,List.length_map] using
        (rank_spec (List.mem_map_of_mem (f := fun c : Cell => c.2.1) ha)).1
    · simpa only [dense,denseCell,List.length_map] using
        (rank_spec (List.mem_map_of_mem (f := fun c : Cell => c.2.2) ha)).1

def FitsLayout (g : Edges) (cs : Layout) : Prop :=
  (labels cs).Nodup ∧ (places cs).Nodup ∧
    (∀ e ∈ g, ∃ a ∈ cs, ∃ b ∈ cs, a.1 = e.1 ∧ b.1 = e.2 ∧ conflict a b = true) ∧
    ∀ a ∈ cs, ∀ b ∈ cs, conflict a b = true → (a.1,b.1) ∈ g ∨ (b.1,a.1) ∈ g

theorem dense_check {g : Edges} {cs : Layout} (fitting : FitsLayout g cs) : check g (dense cs) = true := by
  obtain ⟨names,places,plus,minus⟩ := fitting
  have good := dense_good names places
  apply Bool.and_eq_true_iff.mpr
  refine ⟨shape_exact.mpr good,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro e he
    obtain ⟨a,ha,b,hb,ea,eb,yes⟩ := plus e he
    have first := byLabel_of_mem good (List.mem_map_of_mem (f := denseCell cs) ha)
    have second := byLabel_of_mem good (List.mem_map_of_mem (f := denseCell cs) hb)
    change byLabel (dense cs) a.1 = some (denseCell cs a) at first
    change byLabel (dense cs) b.1 = some (denseCell cs b) at second
    rw [ea] at first
    rw [eb] at second
    simpa [permitted,first,second] using (dense_conflict ha hb).mpr yes
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    cases bit : conflict (denseCell cs a) (denseCell cs b) with
    | false => simp
    | true =>
      have result := minus a ha b hb ((dense_conflict ha hb).mp bit)
      simpa [bit,CliqueRungs.edgeIn,denseCell] using result

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout
