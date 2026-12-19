import ResidualProbeSharedSeedTable

/-! Bounds for clause visits, table-entry visits, and support pairs offered by the shared batch. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences

open Cslib.Logic.PL
open scoped BigOperators

private abbrev labels (cap : Nat) (vocab : Support) := (Finset.range (cap+1)).biUnion vocab.powersetCard

private theorem label_iff {cap : Nat} {vocab : Support} {s : Support} :
    s ∈ labels cap vocab ↔ s ⊆ vocab ∧ s.card ≤ cap := by
  constructor
  · intro h
    obtain ⟨k,hk,member⟩ := Finset.mem_biUnion.mp h
    obtain ⟨sub,rfl⟩ := Finset.mem_powersetCard.mp member
    exact ⟨sub,by have := Finset.mem_range.mp hk; omega⟩
  · rintro ⟨sub,small⟩
    exact Finset.mem_biUnion.mpr ⟨s.card,Finset.mem_range.mpr (by omega),Finset.mem_powersetCard.mpr ⟨sub,rfl⟩⟩

theorem bucket_bounded {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab) (l : Lit) :
    (bucket facts l).card ≤ capLabels cap vocab.card := by
  apply Nat.le_trans ?_ (label_capacity ..)
  apply Finset.card_le_card
  intro s hs
  exact label_iff.mpr (domain_iff.mp (inside (bucket_iff.mp hs))).2

private theorem combine_inside {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab)
    (bs : Clause Nat) : combine cap facts bs ⊆ labels cap vocab := by
  induction bs with
  | nil =>
    intro s hs
    change s ∈ ({∅} : Finset Support) at hs
    rw [Finset.mem_singleton.mp hs]
    exact label_iff.mpr ⟨Finset.empty_subset _,by simp⟩
  | cons l tail ih =>
    intro s hs
    obtain ⟨joined,small⟩ := Finset.mem_filter.mp hs
    obtain ⟨⟨a,b⟩,pair,rfl⟩ := Finset.mem_image.mp joined
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp pair
    have aSub := (domain_iff.mp (inside (bucket_iff.mp ha))).2.1
    have bSub := (label_iff.mp (ih hb)).1
    exact label_iff.mpr ⟨Finset.union_subset aSub bSub,small⟩

theorem combine_bounded {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab)
    (bs : Clause Nat) : (combine cap facts bs).card ≤ capLabels cap vocab.card :=
  (Finset.card_le_card (combine_inside inside bs)).trans (label_capacity ..)

theorem conflicts_bounded {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab) :
    (conflicts cap facts).card ≤ capLabels cap vocab.card := by
  apply Nat.le_trans ?_ (label_capacity ..)
  apply Finset.card_le_card
  intro s hs
  obtain ⟨size,l,a,b,one,two,rfl⟩ := conflicts_iff.mp hs
  exact label_iff.mpr ⟨Finset.union_subset (domain_iff.mp (inside one)).2.1 (domain_iff.mp (inside two)).2.1,size⟩

theorem compile_capacity (cap : Nat) (vocab : Support) (f : CNF Nat) :
    (compile cap vocab f).card ≤ capacity cap vocab.card :=
  (Finset.card_le_card (compile_inside ..)).trans (domain_capacity ..)

theorem rules_count (f : CNF Nat) : (rules f).card ≤ f.flatten.length := by
  unfold rules
  apply (List.toFinset_card_le _).trans_eq
  simp [List.length_flatMap,List.length_flatten]

theorem rule_body_length {f : CNF Nat} {rule : Rule} (hr : rule ∈ rules f) : rule.2.length ≤ f.flatten.length := by
  obtain ⟨l,bs⟩ := rule
  obtain ⟨r,used,_,rfl⟩ := rules_iff.mp hr
  exact (by simpa [body] using (List.length_filter_le (l := r) fun x => decide (x ≠ l)) : (body r l).length ≤ r.length).trans
    (List.sublist_flatten_of_mem used).length_le

/-- Charge one visit per fact while extracting a bucket and one per offered union pair. -/
def combineWork (cap : Nat) (facts : Table) : Clause Nat → Nat
  | [] => 1
  | l :: tail => combineWork cap facts tail + facts.card + (bucket facts l).card * (combine cap facts tail).card

theorem combine_work_le {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab)
    (bs : Clause Nat) : combineWork cap facts bs ≤ 1 + bs.length *
      (capacity cap vocab.card + capLabels cap vocab.card ^ 2) := by
  have size := (Finset.card_le_card inside).trans (domain_capacity ..)
  induction bs with
  | nil => simp [combineWork]
  | cons l rest ih =>
    have products := Nat.mul_le_mul (bucket_bounded inside l) (combine_bounded inside rest)
    rw [← pow_two] at products
    simp only [combineWork,List.length_cons,Nat.succ_mul]
    omega

/-- Charge collection of retained labels as well as scanning the old table. -/
def roundWork (cap : Nat) (f : CNF Nat) (facts : Table) : Nat :=
  facts.card + ∑ rule ∈ rules f, (combineWork cap facts rule.2 + (combine cap facts rule.2).card)

def roundLimit (cap n mass : Nat) : Nat := capacity cap n + mass *
  (1 + mass * (capacity cap n + capLabels cap n ^ 2) + capLabels cap n)

theorem round_work_le {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab)
    (f : CNF Nat) : roundWork cap f facts ≤ roundLimit cap vocab.card f.flatten.length := by
  unfold roundWork roundLimit
  apply Nat.add_le_add ((Finset.card_le_card inside).trans (domain_capacity ..))
  let perRule := 1 + f.flatten.length * (capacity cap vocab.card + capLabels cap vocab.card ^ 2) + capLabels cap vocab.card
  calc
    _ ≤ ∑ _rule ∈ rules f, perRule := by
      apply Finset.sum_le_sum
      intro rule hr
      have a := combine_work_le inside rule.2
      have b := Nat.mul_le_mul_right (capacity cap vocab.card + capLabels cap vocab.card ^ 2) (rule_body_length hr)
      have c := combine_bounded inside rule.2
      dsimp only [perRule]
      omega
    _ = (rules f).card * perRule := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right _ (rules_count f)

def sweepWork (cap : Nat) (vocab : Support) (f : CNF Nat) : Nat → Table → Nat
  | 0,_ => 0
  | k+1,facts =>
    let next := advance cap vocab (rules f) facts
    roundWork cap f facts + if next = facts then 0 else sweepWork cap vocab f k next

theorem sweep_work_le {cap : Nat} {vocab : Support} {f : CNF Nat} {facts : Table} (inside : facts ⊆ domain cap vocab)
    (fuel : Nat) : sweepWork cap vocab f fuel facts ≤ fuel * roundLimit cap vocab.card f.flatten.length := by
  induction fuel generalizing facts with
  | zero => simp [sweepWork]
  | succ k ih =>
    have now := round_work_le inside f
    have later := ih (advance_inside (pool := rules f) inside)
    by_cases done : advance cap vocab (rules f) facts = facts
    · simp only [sweepWork,done,ite_true,Nat.add_zero,Nat.succ_mul]
      omega
    · simp only [sweepWork,ite_eq_right done,Nat.succ_mul]
      omega

/-- Visit each input row and literal, including query literals, and each rule premise before the sweeps. -/
def preparationWork (f paths : CNF Nat) : Nat :=
  f.length + paths.length + f.flatten.length + paths.flatten.length + (f.map fun r => r.length ^ 2).sum

theorem preparation_work_le (f paths : CNF Nat) : preparationWork f paths ≤
    f.length + paths.length + f.flatten.length + paths.flatten.length + f.flatten.length ^ 2 := by
  have bound (rs : CNF Nat) : (rs.map fun r => r.length ^ 2).sum ≤ rs.flatten.length ^ 2 := by
    induction rs with
    | nil => simp
    | cons r tail ih =>
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
      rw [add_sq]
      omega
  exact Nat.add_le_add_left (bound f) _

def conflictWork (facts : Table) : Nat :=
  ∑ p ∈ facts, (facts.card + (bucket facts (opposite p.1)).card)

theorem conflict_work_le {cap : Nat} {vocab : Support} {facts : Table} (inside : facts ⊆ domain cap vocab) :
    conflictWork facts ≤ capacity cap vocab.card * (capacity cap vocab.card + capLabels cap vocab.card) := by
  have size := (Finset.card_le_card inside).trans (domain_capacity ..)
  unfold conflictWork
  calc
    _ ≤ ∑ _p ∈ facts, (capacity cap vocab.card + capLabels cap vocab.card) := by
      apply Finset.sum_le_sum
      exact fun p _ => Nat.add_le_add size (bucket_bounded inside (opposite p.1))
    _ = facts.card * (capacity cap vocab.card + capLabels cap vocab.card) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right _ size

def batchWork (cap : Nat) (f paths : CNF Nat) : Nat :=
  let vocab := vocabulary f paths
  let facts := compile cap vocab f
  preparationWork f paths + sweepWork cap vocab f (capacity cap vocab.card) (start cap vocab) + conflictWork facts +
    paths.length * (conflicts cap facts).card

theorem batch_work_le (cap : Nat) (f paths : CNF Nat) :
    let n := (vocabulary f paths).card
    let mass := f.flatten.length
    let count := paths.length
    batchWork cap f paths ≤ f.length + count + mass + paths.flatten.length + mass^2 +
      capacity cap n * roundLimit cap n mass + capacity cap n * (capacity cap n + capLabels cap n) +
      count * capLabels cap n := by
  dsimp only [batchWork]
  have bounded := compile_inside cap (vocabulary f paths) f
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (preparation_work_le f paths) (sweep_work_le (start_inside ..) _))
      (conflict_work_le bounded)) (Nat.mul_le_mul_left _ (conflicts_bounded bounded))

end CanonicalResidual.Probe.SharedSeedConsequences
