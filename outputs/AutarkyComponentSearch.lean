import AutarkyDependencies
import Mathlib.Data.Finset.Sort

/-! Restrict the worklist to independent existential searches inside support SCCs. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

def componentList (f : CNF Nat) (allowed : Finset Nat) : List (Finset Nat) :=
  (allowed.sort.map (liveComponent f allowed)).dedup

theorem mem_componentList {f : CNF Nat} {allowed c : Finset Nat} :
    c ∈ componentList f allowed ↔ c ∈ liveComponents f allowed := by
  simp [componentList, liveComponents]

theorem length_componentList (f : CNF Nat) (allowed : Finset Nat) :
    (componentList f allowed).length = (liveComponents f allowed).card := by
  have same : (componentList f allowed).toFinset = liveComponents f allowed := by
    ext c
    exact List.mem_toFinset.trans mem_componentList
  have unique : (componentList f allowed).Nodup := List.nodup_dedup _
  exact (List.toFinset_card_of_nodup unique).symm.trans (congrArg Finset.card same)

private theorem split_smaller {f : CNF Nat} {allowed c : Finset Nat}
    (split : 2 ≤ (liveComponents f allowed).card) (used : c ∈ liveComponents f allowed) :
    c.card < allowed.card := by
  have sub := liveComponents_subset used
  by_contra! backwards
  have same := Finset.eq_of_subset_of_card_le sub backwards
  obtain ⟨a, ha, b, hb, differ⟩ := Finset.one_lt_card.mp (by omega : 1 < (liveComponents f allowed).card)
  have only (d : Finset Nat) (hd : d ∈ liveComponents f allowed) : d = c := by
    by_contra different
    obtain ⟨p, hp⟩ := liveComponents_nonempty hd
    have overlaps : p ∈ c := same.symm ▸ liveComponents_subset hd hp
    exact Finset.disjoint_left.mp (liveComponents_disjoint hd used different) hp overlaps
  exact differ ((only a ha).trans (only b hb).symm)

/-- A split can discard all other components in a branch. A single live
    component uses the verified polarity-probe branch. -/
def componentStep (f : CNF Nat) (eligible : Finset Nat) : Action (Finset Nat) :=
  let parts := componentList f (prepare f eligible)
  if 2 ≤ parts.length then .branch parts else probeMemoStep f eligible

theorem componentChild_subset {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : componentStep f eligible = .branch children) {q : Finset Nat} (used : q ∈ children) :
    q ⊆ eligible := by
  by_cases split : 2 ≤ (liveComponents f (prepare f eligible)).card
  · have shape : componentList f (prepare f eligible) = children := by
      simpa [componentStep, length_componentList, split] using step
    rw [← shape] at used
    exact (liveComponents_subset (mem_componentList.mp used)).trans (prepare_subset f eligible)
  · exact probeChild_subset (by simpa [componentStep, length_componentList, split] using step) used

theorem componentStep_certificate (f : CNF Nat) :
    Certificate (componentStep f) (Feasible f) Finset.card := by
  constructor
  · intro eligible answer step
    by_cases split : 2 ≤ (liveComponents f (prepare f eligible)).card
    · simp [componentStep, length_componentList, split] at step
    · exact (probeMemoStep_certificate f).answer (by simpa [componentStep, length_componentList, split] using step)
  · intro eligible children q step used yes
    exact feasible_mono (componentChild_subset step used) yes
  · intro eligible children step yes
    by_cases split : 2 ≤ (liveComponents f (prepare f eligible)).card
    · have shape : componentList f (prepare f eligible) = children := by
        simpa [componentStep, length_componentList, split] using step
      obtain ⟨q, member, works⟩ := (feasible_liveComponents f (prepare f eligible)).mp
        ((prepare_sound f eligible).mpr yes)
      exact ⟨q, shape ▸ mem_componentList.mpr member, works,
        (split_smaller split member).trans_le (Finset.card_le_card (prepare_subset f eligible))⟩
    · have raw : probeMemoStep f eligible = .branch children := by
        simpa [componentStep, length_componentList, split] using step
      obtain ⟨q, member, works, fewer⟩ := (probeMemoStep_certificate f).witnessProgress raw yes
      refine ⟨q, member, works, ?_⟩
      by_contra! backwards
      have same := Finset.eq_of_subset_of_card_le (probeChild_subset raw member) backwards
      rw [same] at fewer
      exact (Nat.lt_irrefl _) fewer

private theorem componentPool_closed (f : CNF Nat) (initial : Finset Nat) :
    ∀ q ∈ initial.powerset.toList, ∀ children, componentStep f q = .branch children →
      children ⊆ initial.powerset.toList := by
  intro q member children step p hp
  exact Finset.mem_toList.mpr (Finset.mem_powerset.mpr
    ((componentChild_subset step hp).trans (Finset.mem_powerset.mp (Finset.mem_toList.mp member))))

theorem componentExplore_correct (f : CNF Nat) (eligible : Finset Nat) :
    ∃ answer, explore (componentStep f) (2 ^ eligible.card) [] [eligible] = some answer ∧
      (answer = true ↔ Feasible f eligible) := by
  have root : eligible ∈ eligible.powerset.toList := by simp
  have budget : eligible.powerset.toList.length ≤ 2 ^ eligible.card := by simp
  exact solveWithKeyBound (componentStep_certificate f) _ _ root (componentPool_closed f eligible) _ budget

theorem componentTrace_bound (f : CNF Nat) (eligible : Finset Nat) :
    (callTrace (componentStep f) (2 ^ eligible.card) [] [eligible]).length ≤ 2 ^ eligible.card := by
  have root : eligible ∈ eligible.powerset.toList := by simp
  have h := (traceHasNoRepeatedCalls eligible _ root (componentPool_closed f eligible) (2 ^ eligible.card)).2
  simpa using h

def componentAutarky (f : CNF Nat) : Bool :=
  let parts := componentList f (prepare f (allMarks f))
  parts.any fun c => (explore (componentStep f) (2 ^ c.card) [] [c]).getD false

theorem componentAutarky_correct (f : CNF Nat) : componentAutarky f = true ↔ NonemptyAutarky f := by
  have query (c : Finset Nat) : (explore (componentStep f) (2 ^ c.card) [] [c]).getD false = true ↔
      Feasible f c := by
    obtain ⟨b, ran, correct⟩ := componentExplore_correct f c
    simpa [ran] using correct
  unfold componentAutarky
  rw [List.any_eq_true, ← feasible_iff_autarky, ← prepare_sound f (allMarks f), feasible_liveComponents]
  simp only [mem_componentList, query]

/-- Expansions for all initial components, an upper accounting of a
    short-circuiting disjunction that stops after the first success. -/
def componentExpansions (f : CNF Nat) : Nat :=
  let parts := componentList f (prepare f (allMarks f))
  (parts.map fun c => (callTrace (componentStep f) (2 ^ c.card) [] [c]).length).sum

theorem componentExpansions_le (f : CNF Nat) :
    let parts := componentList f (prepare f (allMarks f))
    componentExpansions f ≤ (parts.map fun c => 2 ^ c.card).sum := by
  have bound (parts : List (Finset Nat)) :
      (parts.map fun c => (callTrace (componentStep f) (2 ^ c.card) [] [c]).length).sum ≤
        (parts.map fun c => 2 ^ c.card).sum := by
    induction parts with
    | nil => simp
    | cons c rest ih =>
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (componentTrace_bound f c) ih
  exact bound _

theorem componentExpansions_by_size (f : CNF Nat) (width : Nat)
    (bounded : ∀ c ∈ liveComponents f (prepare f (allMarks f)), c.card ≤ width) :
    componentExpansions f ≤ (allMarks f).card * 2 ^ width := by
  let allowed := prepare f (allMarks f)
  let parts := componentList f allowed
  have sumBound (items : List (Finset Nat)) (inside : ∀ c ∈ items, c.card ≤ width) :
      (items.map fun c => 2 ^ c.card).sum ≤ items.length * 2 ^ width := by
    induction items with
    | nil => simp
    | cons c rest ih =>
      have one := Nat.pow_le_pow_right (by decide : 0 < 2) (inside c (by simp))
      have others := ih (fun d hd => inside d (List.mem_cons_of_mem _ hd))
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (rest.length * 2 ^ width)]
      exact Nat.add_le_add one others
  have total := (componentExpansions_le f).trans
    (sumBound parts (fun c hc => bounded c (mem_componentList.mp hc)))
  have count : parts.length ≤ (allMarks f).card := by
    rw [length_componentList]
    exact (Finset.card_image_le (s := allowed)).trans (Finset.card_le_card (prepare_subset _ _))
  exact total.trans (Nat.mul_le_mul_right _ count)

def componentThreeSAT (f : CNF Nat) : Bool := componentAutarky (saturateThreeSAT f)

theorem componentThreeSAT_correct (f : CNF Nat) : componentThreeSAT f = true ↔ f ∈ ThreeSAT := by
  unfold componentThreeSAT
  rw [componentAutarky_correct, ← saturateThreeSAT_correct f]
  have width : ∀ c ∈ saturateThreeSAT f, c.length ≤ 3 :=
    saturate_width _ (fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1.le)
  exact (and_iff_right width).symm

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.componentStep_certificate
#print axioms AutarkyConflictSearch.componentExpansions_le
#print axioms AutarkyConflictSearch.componentExpansions_by_size
#print axioms AutarkyConflictSearch.componentThreeSAT_correct
