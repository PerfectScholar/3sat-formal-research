import ResidualSignedFolding

/-! Falsifying a positive pair forces every covered tail, with a separate
sign chosen by its own incident rows. Only uncovered names need enumeration. -/
namespace CanonicalResidual.TailCoverage

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Phase

def missing (f : Key) (p : Nat × Nat) : Finset Nat :=
  (vars f).filter fun v => v ≠ p.1 ∧ v ≠ p.2 ∧
    busRow p.1 p.2 v true ∉ f ∧ busRow p.1 p.2 v false ∉ f

def assignment (f : Key) (p : Nat × Nat) (selected : Finset Nat) (v : Nat) : Bool :=
  if v = p.1 ∨ v = p.2 then false
  else if v ∈ missing f p then decide (v ∈ selected)
  else decide (busRow p.1 p.2 v true ∈ f)

private theorem demanded {f : Key} {p : Nat × Nat} {a : Nat → Bool} {v : Nat} {s : Bool}
    (model : Holds a f) (avoid : ¬ SignedPlan.Hits a p) (seen : busRow p.1 p.2 v s ∈ f) : a v = s := by
  obtain ⟨l,hl,bit⟩ := model _ seen
  simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact (avoid (Or.inl bit)).elim
  · exact (avoid (Or.inr bit)).elim
  · exact bit

theorem exact_search (f : Key) (p : Nat × Nat) :
    (∃ a, Holds a f ∧ ¬ SignedPlan.Hits a p) ↔
      ∃ selected ∈ (missing f p).powerset, Holds (assignment f p selected) f := by
  constructor
  · rintro ⟨a,model,miss⟩
    let selected := (missing f p).filter fun v => a v = true
    have first : a p.1 = false := by
      cases h : a p.1
      · rfl
      · exact (miss (Or.inl h)).elim
    have second : a p.2 = false := by
      cases h : a p.2
      · rfl
      · exact (miss (Or.inr h)).elim
    have agrees (v : Nat) (active : v ∈ vars f) : assignment f p selected v = a v := by
      by_cases e : v = p.1 ∨ v = p.2
      · rcases e with rfl | rfl
        · simp [assignment,first]
        · simp [assignment,second]
      · by_cases openName : v ∈ missing f p
        · simp [assignment,e,openName,selected]
        · by_cases pos : busRow p.1 p.2 v true ∈ f
          · simp [assignment,e,openName,pos,demanded model miss pos]
          · have neg : busRow p.1 p.2 v false ∈ f := by
              by_contra absent
              exact openName (Finset.mem_filter.mpr
                ⟨active,fun h => e (Or.inl h),fun h => e (Or.inr h),pos,absent⟩)
            simp [assignment,e,openName,pos,demanded model miss neg]
    refine ⟨selected,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    intro row used
    obtain ⟨l,hl,satisfied⟩ := model row used
    exact ⟨l,hl,(agrees _ (mem_vars.mpr ⟨row,used,l.2,hl⟩)).trans satisfied⟩
  · rintro ⟨selected,_,model⟩
    exact ⟨assignment f p selected,model,by simp [SignedPlan.Hits,assignment]⟩

def query (cap : Nat) (f : Key) (p : Nat × Nat) : Option Bool :=
  if (missing f p).card ≤ cap then
    some (decide (∃ selected ∈ (missing f p).powerset, Holds (assignment f p selected) f))
  else
    none

theorem found_sound {cap : Nat} {f : Key} {p : Nat × Nat} (found : query cap f p = some true) :
    Sat f := by
  unfold query at found
  split at found
  · obtain ⟨a,model,_⟩ := (exact_search f p).mpr (of_decide_eq_true (Option.some.inj found))
    exact ⟨a,model⟩
  · contradiction

theorem rejected_entails {cap : Nat} {f : Key} {p : Nat × Nat} {a : Nat → Bool}
    (rejected : query cap f p = some false) (model : Holds a f) : SignedPlan.Hits a p := by
  unfold query at rejected
  split at rejected
  · by_contra miss
    exact (of_decide_eq_false (Option.some.inj rejected)) ((exact_search f p).mp ⟨a,model,miss⟩)
  · contradiction

def cap (f : Key) : Nat := Nat.log2 ((vars f).card + 1)

theorem pattern_budget {f : Key} {p : Nat × Nat} (small : (missing f p).card ≤ cap f) :
    (missing f p).powerset.card ≤ (vars f).card + 1 := by
  rw [Finset.card_powerset]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (Nat.log2_self_le (by omega))

def pairs (f : Key) : Finset (Nat × Nat) :=
  (vars f ×ˢ vars f).filter fun p => p.1 < p.2

theorem pairs_budget (f : Key) : (pairs f).card ≤ (vars f).card ^ 2 := by
  simpa only [pairs,Finset.card_product,pow_two] using
    Finset.card_filter_le (vars f ×ˢ vars f) (fun p : Nat × Nat => p.1 < p.2)

open scoped BigOperators in
theorem schedule_budget (f : Key) :
    (∑ p ∈ pairs f, if (missing f p).card ≤ cap f then (missing f p).powerset.card else 0) ≤
      (vars f).card ^ 2 * ((vars f).card + 1) := by
  calc
    _ ≤ ∑ _p ∈ pairs f, ((vars f).card + 1) := by
      apply Finset.sum_le_sum
      intro p _
      split
      · rename_i within
        exact pattern_budget within
      · omega
    _ = (pairs f).card * ((vars f).card + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (pairs_budget f)

abbrev Result := (Nat × Nat) × Option Bool

def scan (f : Key) : Finset Result :=
  (pairs f).image fun p => (p,query (cap f) f p)

def hasModel (results : Finset Result) : Bool :=
  decide (∃ r ∈ results, r.2 = some true)

def consequences (results : Finset Result) : Key :=
  (results.filter fun r => r.2 = some false).image fun r => SignedPlan.body r.1

theorem scan_model {f : Key} (found : hasModel (scan f) = true) : Sat f := by
  obtain ⟨r,checked,yes⟩ := of_decide_eq_true found
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp checked
  exact found_sound yes

theorem fold_holds (f : Key) (a : Nat → Bool) :
    Holds a (minimal (f ∪ consequences (scan f))) ↔ Holds a f := by
  rw [holds_minimal]
  constructor
  · exact fun model row used => model row (Finset.mem_union_left _ used)
  · intro model row used
    rcases Finset.mem_union.mp used with old | added
    · exact model row old
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp added
    obtain ⟨checked,rejected⟩ := Finset.mem_filter.mp hr
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp checked
    rcases rejected_entails rejected model with left | right
    · exact ⟨(p.1,true),by simp [SignedPlan.body],left⟩
    · exact ⟨(p.2,true),by simp [SignedPlan.body],right⟩

def prepareWith (cutCap : Nat) (f : Key) (results : Finset Result) : Key :=
  Twin.fold ((SignedPlan.offer cutCap f).getD (minimal (f ∪ consequences results)))

theorem prepare_sat (cutCap : Nat) (f : Key) : Sat (prepareWith cutCap f (scan f)) ↔ Sat f := by
  unfold prepareWith
  rw [Twin.fold_sat]
  cases checked : SignedPlan.offer cutCap f with
  | none => exact exists_congr (fold_holds f)
  | some out => exact (SignedPlan.offer_sound checked).1

def solveKey (cutCap : Nat) (f : Key) : Bool :=
  let results := scan f
  hasModel results ||
    let initial := prepareWith cutCap f results
    let rest := Phase.run cutCap (vars initial).card initial
    solveWithElimination (Separator.runCuts cutCap (vars rest).card rest)

theorem solveKey_correct (cutCap : Nat) (f : Key) :
    solveKey cutCap f = true ↔ Sat f := by
  simp only [solveKey,Bool.or_eq_true,solveWithElimination_correct,Separator.runCuts_sat,
    Phase.run_sat,prepare_sat]
  exact ⟨fun found => found.elim scan_model id,Or.inr⟩

def decideWithCoverage (cutCap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    solveKey cutCap (encode (Obligation.preprocess rows))

theorem decideWithCoverage_correct (cutCap : Nat) (rows : CNF Nat) :
    decideWithCoverage cutCap rows = true ↔ rows ∈ ThreeSAT := by
  change (rows.all (fun c => decide (c.length ≤ 3)) && _) = true ↔
    (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,solveKey_correct,
    sat_encode,Obligation.preprocess_sat]

private theorem missing_from_other_side (f : Key) (p : Nat × Nat) (left right : Finset Nat)
    (separate : Disjoint left right)
    (pieces : ∀ row ∈ f, Obligation.names row ⊆ left ∨ Obligation.names row ⊆ right)
    (within : p.1 ∈ left) :
    ((vars f ∩ right) \ {p.1,p.2}) ⊆ missing f p := by
  intro v used
  obtain ⟨belong,away⟩ := Finset.mem_sdiff.mp used
  obtain ⟨live,rightSide⟩ := Finset.mem_inter.mp belong
  have pa : v ≠ p.1 := fun h => away (Finset.mem_insert.mpr (Or.inl h))
  have pb : v ≠ p.2 := fun h => away (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have absent (s : Bool) : busRow p.1 p.2 v s ∉ f := by
    intro present
    have aSeen : p.1 ∈ Obligation.names (busRow p.1 p.2 v s) :=
      Obligation.mem_names.mpr ⟨true,by simp [busRow]⟩
    have tSeen : v ∈ Obligation.names (busRow p.1 p.2 v s) :=
      Obligation.mem_names.mpr ⟨s,by simp [busRow]⟩
    rcases pieces _ present with l | r
    · exact Finset.disjoint_left.mp separate (l tSeen) rightSide
    · exact Finset.disjoint_left.mp separate within (r aSeen)
  exact Finset.mem_filter.mpr ⟨live,pa,pb,absent true,absent false⟩

theorem separated_skip (f : Key) (p : Nat × Nat) (left right : Finset Nat)
    (separate : Disjoint left right)
    (pieces : ∀ row ∈ f, Obligation.names row ⊆ left ∨ Obligation.names row ⊆ right)
    (cover : vars f ⊆ left ∪ right) (used : p ∈ pairs f)
    (largeLeft : cap f + 2 < (vars f ∩ left).card)
    (largeRight : cap f + 2 < (vars f ∩ right).card) :
    query (cap f) f p = none := by
  have active := (Finset.mem_product.mp (Finset.mem_filter.mp used).1).1
  have bound (S : Finset Nat) (sub : S \ {p.1,p.2} ⊆ missing f p) :
      S.card ≤ (missing f p).card + 2 := by
    have covers : S ⊆ (S \ {p.1,p.2}) ∪ {p.1,p.2} := by
      intro v hv
      by_cases inPair : v ∈ ({p.1,p.2} : Finset Nat)
      · exact Finset.mem_union_right _ inPair
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,inPair⟩)
    have combined := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
    have atMost : ({p.1,p.2} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have inside := Finset.card_le_card sub
    omega
  have tooMany : ¬ (missing f p).card ≤ cap f := by
    rcases Finset.mem_union.mp (cover active) with a | b
    · have limit := bound _ (missing_from_other_side f p left right separate pieces a)
      omega
    · have limit := bound _ (missing_from_other_side f p right left separate.symm
        (fun row h => (pieces row h).symm) b)
      omega
  simp [query,tooMany]

end CanonicalResidual.TailCoverage

#print axioms CanonicalResidual.TailCoverage.exact_search
#print axioms CanonicalResidual.TailCoverage.pattern_budget
#print axioms CanonicalResidual.TailCoverage.schedule_budget
#print axioms CanonicalResidual.TailCoverage.decideWithCoverage_correct
#print axioms CanonicalResidual.TailCoverage.separated_skip
