import ResidualSignedChoiceHallComponentQuotient
import ResidualSignedChoiceHallComponentScanNative

/-! Cache one weighted record per shared component and translate endpoints once. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows)

abbrev Labels := List (Nat × Nat)
abbrev Blocks := List (Nat × (Nat × Bool))
abbrev Memberships := List (Nat × List Nat)
abbrev Summary := Labels × Blocks × Bool

def readLabel (ls : Labels) (v : Nat) : Nat :=
  ((ls.find? (fun e => e.1 == v)).map Prod.snd).getD v

def membershipTable (g : RowGraph) (reachable : Rows) : Memberships :=
  (List.range g.1).map (fun v => (v,nodes g reachable v))

def labelEntry (p : Nat × List Nat) : Nat × Nat := (p.1,p.2.headD p.1)

def isRoot (p : Nat × List Nat) : Bool := p.2.headD p.1 == p.1

def blockEntry (edges : List (List Nat)) (p : Nat × List Nat) : Nat × (Nat × Bool) :=
  let internal := (edges.filter (contained p.2)).length
  (p.1,p.2.length - internal,internal == 0)

def summarize (g : RowGraph) : Summary :=
  let reachable := CyclicSupport.reachRows (graph g)
  let members := membershipTable g reachable
  (members.map labelEntry,(members.filter isRoot).map (blockEntry g.2),
    (List.range g.1).all (balanceCheck g reachable))

def labelsOn (ls : Labels) (extra : List (List Nat)) : List (List Nat) :=
  extra.map (fun row => (row.map (readLabel ls)).dedup)

theorem readLabel_canonical {g : RowGraph} (formed : Formed g) (v : Fin g.1) :
    (nodes g (CyclicSupport.reachRows (graph g)) v.val).headD v.val = (representative (options g) v).val := by
  let ns := nodes g (CyclicSupport.reachRows (graph g)) v.val
  have self : v.val ∈ ns := (reachable_rows formed v v).mpr (mem_component.mpr .refl)
  have order : ns.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  have valid (w : Nat) (used : w ∈ ns) : w < g.1 := List.mem_range.mp (List.mem_filter.mp used).1
  cases scan : ns with
  | nil => rw [scan] at self; simp at self
  | cons w tail =>
    have first : w ∈ ns := by simp [scan]
    let root : Fin g.1 := ⟨w,valid w first⟩
    have inClass : root ∈ component (options g) v := (reachable_rows formed v root).mp first
    have least : ∀ u ∈ component (options g) v, root ≤ u := by
      intro u used
      have listed := (reachable_rows formed v u).mpr used
      change u.val ∈ ns at listed
      rw [scan] at order listed
      rcases List.mem_cons.mp listed with h | h
      · exact Nat.le_of_eq h.symm
      · exact (List.pairwise_cons.mp order).1 _ h
    have exactRoot : root = representative (options g) v := by
      apply le_antisymm
      · exact least _ (Finset.min'_mem _ _)
      · exact Finset.min'_le _ _ inClass
    exact (show ns.headD v.val = w by rw [scan]; rfl).trans (congrArg Fin.val exactRoot)

private theorem read_from_names (names : List Nat) (f : Nat → Nat) {v : Nat} (live : v ∈ names) :
    readLabel (names.map (fun w => (w,f w))) v = f v := by
  induction names with
  | nil => simp at live
  | cons w tail ih =>
    by_cases same : w = v
    · subst w
      simp [readLabel]
    · have later : v ∈ tail := (List.mem_cons.mp live).resolve_left (Ne.symm same)
      simpa [readLabel,List.find?_cons,same] using ih later

theorem labels_exact {g : RowGraph} (formed : Formed g) (v : Fin g.1) :
    readLabel (summarize g).1 v.val = (representative (options g) v).val := by
  simp only [summarize,membershipTable,List.map_map,Function.comp_def,labelEntry]
  rw [read_from_names _ _ (List.mem_range.mpr v.isLt)]
  exact readLabel_canonical formed v

theorem prepare_valid {g : RowGraph} (formed : Formed g) : (summarize g).2.2 = true ↔
    ∀ k : Fin g.1, (inside (options g) (fibre (representative (options g)) k)).card ≤
      (fibre (representative (options g)) k).card := by
  have correct := representative_exact (options g)
  have nonempty (i : Fin g.2.length) : (options g i).Nonempty :=
    Finset.card_pos.mp (by rw [options_size formed i]; decide)
  have compBounds : (summarize g).2.2 = true ↔ ∀ v : Fin g.1,
      (inside (options g) (component (options g) v)).card ≤ (component (options g) v).card :=
    (checks_exact formed).trans (match_iff_components _ (fun i => (options_size formed i).le) nonempty)
  have fiberEq (v : Fin g.1) : fibre (representative (options g)) (representative (options g) v) = component (options g) v := by
    ext w
    exact mem_fibre.trans (Eq.comm.trans ((correct v w).trans mem_component.symm))
  rw [compBounds]
  constructor
  · intro ok k
    by_cases any : ∃ v,representative (options g) v = k
    · obtain ⟨v,rfl⟩ := any
      rw [fiberEq]
      exact ok v
    · have emp : fibre (representative (options g)) k = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun v h => any ⟨v,mem_fibre.mp h⟩)
      have edges : inside (options g) (fibre (representative (options g)) k) = ∅ := by
        rw [emp]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e offered
        obtain ⟨v,used⟩ := nonempty e
        exact Finset.notMem_empty _ ((mem_inside.mp offered) used)
      simp [edges]
  · intro all v
    simpa only [fiberEq v] using all (representative (options g) v)

theorem block_record_exact {g : RowGraph} (formed : Formed g) {k : Fin g.1}
    (chosenRoot : representative (options g) k = k) :
    (k.val,room (options g) (representative (options g)) k,
      decide (k ∈ (uncovered (options g)).image (representative (options g)))) ∈ (summarize g).2.1 := by
  let table := CyclicSupport.reachRows (graph g)
  let ns := nodes g table k.val
  let label := representative (options g)
  have root : isRoot (k.val,ns) = true := by
    have eq := readLabel_canonical formed k
    have key := congrArg Fin.val chosenRoot
    exact beq_iff_eq.mpr (eq.trans key)
  have inTable : (k.val,ns) ∈ membershipTable g table := List.mem_map_of_mem (List.mem_range.mpr k.isLt)
  have listed := List.mem_map_of_mem (f := blockEntry g.2) (List.mem_filter.mpr ⟨inTable,root⟩)
  have same : fibre label k = component (options g) k := by
    ext v
    rw [mem_fibre,mem_component]
    calc
      label v = k ↔ label k = label v := by change label v = k ↔ representative (options g) k = label v; rw [chosenRoot]; exact eq_comm
      _ ↔ _ := representative_exact _ k v
  obtain ⟨vertices,edges⟩ := component_counts formed k
  have slack : room (options g) label k = ns.length - (g.2.filter (contained ns)).length := by
    rw [room,same,vertices,edges]
  have marker : k ∈ (uncovered (options g)).image label ↔ (g.2.filter (contained ns)).length = 0 := by
    rw [← edges]
    constructor
    · intro present
      obtain ⟨v,absent,labels⟩ := Finset.mem_image.mp present
      have none := mem_uncovered.mp absent
      have singles : fibre label k = {v} := by
        ext w
        rw [mem_fibre,Finset.mem_singleton]
        exact ⟨fun eq => uncovered_class_singleton (representative_exact _) none (eq.trans labels.symm),
          fun eq => congrArg label eq |>.trans labels⟩
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨w,present⟩ := Finset.card_pos.mp (by rw [options_size formed i]; decide)
      have atV := (mem_inside.mp hi) present
      rw [← same,singles] at atV
      exact none ⟨i,(Finset.mem_singleton.mp atV) ▸ present⟩
    · intro empty
      have absent : ¬ ∃ i,k ∈ options g i := by
        rintro ⟨i,hit⟩
        have native := component_closed (options g) k i ⟨k,hit,mem_component.mpr .refl⟩
        have listed := mem_inside.mpr native
        rw [Finset.card_eq_zero.mp empty] at listed
        exact Finset.notMem_empty _ listed
      exact Finset.mem_image.mpr ⟨k,mem_uncovered.mpr absent,chosenRoot⟩
  have sameBit : ((g.2.filter (contained ns)).length == 0) =
      decide (k ∈ (uncovered (options g)).image label) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    exact marker.symm
  rw [slack,← sameBit]
  exact listed

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
