import ResidualSignedChoiceCoreReservationExample

/-! Collision-free mixing of two matchings on the same row set. -/
namespace CanonicalResidual.SignedChoice.Alternating

open Cslib.Logic.PL

variable {α ρ : Type*}

def chosenRow (row : α → ρ) (next : Equiv.Perm α) (orient : α → Bool) (v : α) : ρ :=
  if orient v then row (next v) else row v

def Consistent (next : Equiv.Perm α) (orient : α → Bool) : Prop :=
  ∀ v, orient (next v) = orient v

theorem injective_iff_consistent [Fintype α] {row : α → ρ} (distinct : Function.Injective row)
    (next : Equiv.Perm α) (orient : α → Bool) :
    Function.Injective (chosenRow row next orient) ↔ Consistent next orient := by
  classical
  constructor
  · intro injective
    let yes := (Finset.univ : Finset α).filter (fun v => orient v = true)
    have forward (v : α) (selected : orient v = true) : orient (next v) = true := by
      by_contra neg
      have rejected : orient (next v) = false := Bool.eq_false_iff.mpr neg
      have same : chosenRow row next orient v = chosenRow row next orient (next v) := by
        simp [chosenRow,selected,rejected]
      have self := injective same
      rw [← self,selected] at rejected
      contradiction
    have subset : yes.image next ⊆ yes := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward w (Finset.mem_filter.mp hw).2⟩
    have onto : yes.image next = yes :=
      Finset.eq_of_subset_of_card_le subset (Finset.card_image_of_injective _ next.injective).ge
    intro v
    apply Bool.eq_iff_iff.mpr
    refine ⟨?_,forward v⟩
    intro selected
    have inside : next v ∈ yes := Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected⟩
    rw [← onto] at inside
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp inside
    exact (next.injective eq) ▸ (Finset.mem_filter.mp hw).2
  · intro consistent v w same
    cases hv : orient v <;> cases hw : orient w
    · exact distinct (by simpa [chosenRow,hv,hw] using same)
    · have eq : v = next w := distinct (by simpa [chosenRow,hv,hw] using same)
      have contrary := consistent w
      simp [← eq,hv,hw] at contrary
    · have eq : next v = w := distinct (by simpa [chosenRow,hv,hw] using same)
      have contrary := consistent v
      simp [eq,hv,hw] at contrary
    · exact next.injective (distinct (by simpa [chosenRow,hv,hw] using same))

theorem range_eq [Fintype α] {row : α → ρ} (distinct : Function.Injective row)
    {next : Equiv.Perm α} {orient : α → Bool} (consistent : Consistent next orient) :
    Set.range (chosenRow row next orient) = Set.range row := by
  classical
  let all := (Finset.univ : Finset α)
  have subset : all.image (chosenRow row next orient) ⊆ all.image row := by
    intro r hr
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
    cases h : orient v
    · exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [chosenRow,h]⟩
    · exact Finset.mem_image.mpr ⟨next v,Finset.mem_univ _,by simp [chosenRow,h]⟩
  have injective := (injective_iff_consistent distinct next orient).mpr consistent
  have same : all.image (chosenRow row next orient) = all.image row :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [Finset.card_image_of_injective _ distinct,Finset.card_image_of_injective _ injective])
  ext r
  have equivalent (g : α → ρ) : r ∈ all.image g ↔ r ∈ Set.range g := by simp [all,Set.mem_range]
  rw [← equivalent,← equivalent,same]

theorem consistent_path {next : Equiv.Perm α} {orient : α → Bool} (consistent : Consistent next orient)
    {start finish : α} (path : Relation.ReflTransGen (fun v w => next v = w) start finish) :
    orient finish = orient start := by
  induction path with
  | refl => rfl
  | @tail middle finish _ edge ih =>
    exact (edge ▸ consistent middle).trans ih

theorem align_rows {first second : α → ρ} (left : Function.Injective first)
    (right : Function.Injective second) (range : Set.range first = Set.range second) :
    ∃ next : Equiv.Perm α, ∀ v, first (next v) = second v := by
  classical
  have matching (v : α) : ∃ w, first w = second v := by
    have inside : second v ∈ Set.range first := range ▸ (Set.mem_range_self v : second v ∈ Set.range second)
    exact inside
  choose step align using matching
  have injective : Function.Injective step := by
    intro u v same
    exact right ((align u).symm.trans ((congrArg first same).trans (align v)))
  have onto : Function.Surjective step := by
    intro w
    have inside : first w ∈ Set.range second := range ▸ (Set.mem_range_self w : first w ∈ Set.range first)
    obtain ⟨v,here⟩ := inside
    exact ⟨v,left ((align v).trans here)⟩
  exact ⟨Equiv.ofBijective step ⟨injective,onto⟩,align⟩

structure Orbits (next : Equiv.Perm α) where
  rep : α → α
  stable : ∀ v, rep (next v) = rep v
  reaches : ∀ v, Relation.ReflTransGen (fun u w => next u = w) v (rep v)

theorem orbit_factor {next : Equiv.Perm α} (orbits : Orbits next) (orient : α → Bool) :
    Consistent next orient ↔ ∃ assignment : α → Bool, ∀ v, assignment (orbits.rep v) = orient v := by
  constructor
  · intro consistent
    exact ⟨orient,fun v => consistent_path consistent (orbits.reaches v)⟩
  · rintro ⟨assignment,agrees⟩ v
    rw [← agrees (next v),← agrees v,orbits.stable]

def chosenValue (low high orient : α → Bool) (v : α) : Bool :=
  if orient v then high v else low v

def cycleClause {β : Type*} (rep : α → β) (low high : α → Bool) : Clause α → Option (Clause β)
  | [] => some []
  | (v,b) :: tail =>
    if low v = high v then
      if low v = b then none else cycleClause rep low high tail
    else
      (cycleClause rep low high tail).map (fun r => (rep v,high v == b) :: r)

def cycleFormula {β : Type*} (rep : α → β) (low high : α → Bool) (f : CNF α) : CNF β :=
  f.filterMap (cycleClause rep low high)

theorem cycleClause_eval {β : Type*} (rep : α → β) (low high : α → Bool)
    (assignment : β → Bool) (r : Clause α) :
    ((cycleClause rep low high r).map (fun q => Clause.eval assignment q)).getD true =
      Clause.eval (chosenValue low high (assignment ∘ rep)) r := by
  induction r with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨v,b⟩ := l
    cases hlo : low v <;> cases hhi : high v <;> cases hbit : assignment (rep v) <;> cases b <;>
      cases htail : cycleClause rep low high rest <;>
      simp_all [cycleClause,chosenValue,Clause.eval_cons,Literal.eval,Function.comp_def]

theorem cycleFormula_eval {β : Type*} (rep : α → β) (low high : α → Bool)
    (assignment : β → Bool) (f : CNF α) :
    (cycleFormula rep low high f).eval assignment = f.eval (chosenValue low high (assignment ∘ rep)) := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    have logic := cycleClause_eval rep low high assignment r
    cases h : cycleClause rep low high r <;>
      simp_all [cycleFormula,CNF.eval_cons]

theorem cycle_satisfiable_iff {next : Equiv.Perm α} (orbits : Orbits next)
    (low high : α → Bool) (rest : CNF α) :
    (cycleFormula orbits.rep low high rest).Satisfiable ↔
      ∃ orient : α → Bool, Consistent next orient ∧ rest.eval (chosenValue low high orient) = true := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a ∘ orbits.rep,(orbit_factor orbits _).mpr ⟨a,fun _ => rfl⟩,
      (cycleFormula_eval orbits.rep low high a rest).symm.trans ha⟩
  · rintro ⟨orient,consistent,solved⟩
    obtain ⟨a,agrees⟩ := (orbit_factor orbits orient).mp consistent
    have same : a ∘ orbits.rep = orient := funext agrees
    exact ⟨a,by rw [cycleFormula_eval,same,solved]⟩

theorem cycleClause_width {β : Type*} (rep : α → β) (low high : α → Bool)
    {r : Clause α} {q : Clause β} (compiled : cycleClause rep low high r = some q) :
    q.length ≤ r.length := by
  induction r generalizing q with
  | nil => simpa [cycleClause] using compiled.symm
  | cons l rest ih =>
    obtain ⟨v,b⟩ := l
    by_cases same : low v = high v
    · by_cases done : high v = b
      · simp [cycleClause,same,done] at compiled
      · have step := ih (by simpa [cycleClause,same,done] using compiled)
        simpa only [List.length_cons] using step.trans (Nat.le_succ _)
    · cases h : cycleClause rep low high rest with
      | none => simp [cycleClause,same,h] at compiled
      | some out =>
        have eq : (rep v,high v == b) :: out = q := by simpa [cycleClause,same,h] using compiled
        rw [← eq,List.length_cons,List.length_cons]
        exact Nat.succ_le_succ (ih h)

theorem mixed_matched_rows [Fintype α] {first : α → ρ} (distinct : Function.Injective first)
    {next : Equiv.Perm α} {orient : α → Bool} (consistent : Consistent next orient)
    {rows : ρ → Clause α} {low high : α → Bool}
    (lowOffered : ∀ v, (v,low v) ∈ rows (first v))
    (highOffered : ∀ v, (v,high v) ∈ rows (first (next v))) :
    ∀ r ∈ Set.range first, (rows r).eval (chosenValue low high orient) = true := by
  intro r used
  rw [← range_eq distinct consistent] at used
  obtain ⟨v,rfl⟩ := used
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨(v,chosenValue low high orient v),?_,by simp⟩
  cases h : orient v
  · simpa [chosenRow,chosenValue,h] using lowOffered v
  · simpa [chosenRow,chosenValue,h] using highOffered v

theorem matched_cycle_iff [Fintype α] {first : α → ρ} (distinct : Function.Injective first)
    {next : Equiv.Perm α} (orbits : Orbits next) (rows : ρ → Clause α) (indices : List ρ)
    (used : ρ → Bool) (used_exact : ∀ r, used r = true ↔ r ∈ Set.range first)
    (low high : α → Bool) (lowOffered : ∀ v, (v,low v) ∈ rows (first v))
    (highOffered : ∀ v, (v,high v) ∈ rows (first (next v))) :
    let rest := (indices.filter (fun r => !used r)).map rows
    (cycleFormula orbits.rep low high rest).Satisfiable ↔
      ∃ orient : α → Bool, Function.Injective (chosenRow first next orient) ∧
        CNF.eval (chosenValue low high orient) (indices.map rows) = true := by
  change (cycleFormula orbits.rep low high ((indices.filter fun r => !used r).map rows)).Satisfiable ↔ _
  rw [cycle_satisfiable_iff]
  constructor
  · rintro ⟨orient,consistent,resolved⟩
    refine ⟨orient,(injective_iff_consistent distinct next orient).mpr consistent,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q listed
    obtain ⟨r,belongs,rfl⟩ := List.mem_map.mp listed
    cases h : used r
    · have pending : rows r ∈ (indices.filter fun r => !used r).map rows :=
        List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨belongs,by simp [h]⟩,rfl⟩
      exact (CNF.eval_eq_true_iff ..).mp resolved _ pending
    · exact mixed_matched_rows distinct consistent lowOffered highOffered r ((used_exact r).mp h)
  · rintro ⟨orient,injective,resolved⟩
    refine ⟨orient,(injective_iff_consistent distinct next orient).mp injective,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q listed
    obtain ⟨r,belongs,rfl⟩ := List.mem_map.mp listed
    exact (CNF.eval_eq_true_iff ..).mp resolved _ (List.mem_map.mpr ⟨r,(List.mem_filter.mp belongs).1,rfl⟩)

end CanonicalResidual.SignedChoice.Alternating
