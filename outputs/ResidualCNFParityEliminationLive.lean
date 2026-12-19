import ResidualCNFParityEliminationAcyclicNative

/-! Backward dependency closure identifies precisely which definitions to retain. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL

def markInputs (marked : List Nat) (d : Binding) : List Nat :=
  if marked.contains d.1 then d.2.1 :: d.2.2 :: marked else marked

theorem mem_markInputs (marked : List Nat) (d : Binding) (v : Nat) :
    v ∈ markInputs marked d ↔ v ∈ marked ∨ (d.1 ∈ marked ∧ (v = d.2.1 ∨ v = d.2.2)) := by
  by_cases hit : d.1 ∈ marked <;> simp [markInputs,hit,or_assoc,or_comm]

def ClosedUnderInputs (defs : List Binding) (marked : List Nat) : Prop :=
  ∀ d ∈ defs, d.1 ∈ marked → d.2.1 ∈ marked ∧ d.2.2 ∈ marked

def reverseOrder (defs : List Binding) : List Binding :=
  defs.insertionSort fun a b => b.1 ≤ a.1

def neededNames (defs : List Binding) (base : List Nat) : List Nat :=
  (reverseOrder defs).foldl markInputs base

theorem mem_reverseOrder (defs : List Binding) (d : Binding) :
    d ∈ reverseOrder defs ↔ d ∈ defs :=
  (List.perm_insertionSort (fun a b : Binding => b.1 ≤ a.1) defs).mem_iff

private theorem fold_extends (defs : List Binding) (base : List Nat) :
    base ⊆ defs.foldl markInputs base := by
  induction defs generalizing base with
  | nil => exact fun _ h => h
  | cons d rest ih =>
    intro v seen
    exact ih _ ((mem_markInputs base d v).mpr (.inl seen))

private theorem fold_freezes_high (defs : List Binding) (base : List Nat) (v : Nat)
    (earlier : PortsEarlier defs) (high : ∀ d ∈ defs, d.1 ≤ v) :
    v ∈ defs.foldl markInputs base ↔ v ∈ base := by
  induction defs generalizing base with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun e he => earlier e (List.mem_cons_of_mem _ he))
      (fun e he => high e (List.mem_cons_of_mem _ he)),mem_markInputs]
    have ports := earlier d List.mem_cons_self
    have top := high d List.mem_cons_self
    constructor
    · rintro (h | ⟨_,h | h⟩)
      · exact h
      · omega
      · omega
    · exact Or.inl

private theorem fold_closes (defs : List Binding) (base : List Nat)
    (earlier : PortsEarlier defs) (ordered : defs.Pairwise fun a b => b.1 ≤ a.1) :
    ClosedUnderInputs defs (defs.foldl markInputs base) := by
  induction defs generalizing base with
  | nil => intro _ h; simp at h
  | cons d rest ih =>
    let next := markInputs base d
    have later : PortsEarlier rest := fun e he => earlier e (List.mem_cons_of_mem _ he)
    have order := List.pairwise_cons.mp ordered
    intro key used observed
    rcases List.mem_cons.mp used with same | pass
    · subst key
      change d.1 ∈ rest.foldl markInputs next at observed
      have before := (fold_freezes_high rest next d.1 later order.1).mp observed
      have read : d.1 ∈ base := by
        rcases (mem_markInputs base d d.1).mp before with yes | ⟨yes,_⟩ <;> exact yes
      exact ⟨fold_extends rest next ((mem_markInputs base d _).mpr (.inr ⟨read,.inl rfl⟩)),
        fold_extends rest next ((mem_markInputs base d _).mpr (.inr ⟨read,.inr rfl⟩))⟩
    · exact ih next later order.2 key pass observed

private theorem fold_minimal (defs : List Binding) (base target : List Nat)
    (starts : base ⊆ target) (closed : ClosedUnderInputs defs target) :
    defs.foldl markInputs base ⊆ target := by
  induction defs generalizing base with
  | nil => exact starts
  | cons d rest ih =>
    have next : markInputs base d ⊆ target := by
      intro v used
      rcases (mem_markInputs base d v).mp used with old | ⟨portLive,port⟩
      · exact starts old
      · obtain ⟨left,right⟩ := closed d List.mem_cons_self (starts portLive)
        rcases port with rfl | rfl
        · exact left
        · exact right
    exact ih _ next (fun key used => closed key (List.mem_cons_of_mem _ used))

theorem neededNames_least (defs : List Binding) (base : List Nat) (earlier : PortsEarlier defs) :
    base ⊆ neededNames defs base ∧ ClosedUnderInputs defs (neededNames defs base) ∧
      ∀ target, base ⊆ target → ClosedUnderInputs defs target → neededNames defs base ⊆ target := by
  refine ⟨fold_extends ..,?_,?_⟩
  · have sorted := List.pairwise_insertionSort (r := fun a b : Binding => b.1 ≤ a.1) defs
    have valid := fold_closes (reverseOrder defs) base
      (fun d found => earlier d ((mem_reverseOrder defs d).mp found)) sorted
    exact fun d found => valid d ((mem_reverseOrder defs d).mpr found)
  · intro target includes closed
    exact fold_minimal _ _ _ includes (fun d used => closed d ((mem_reverseOrder defs d).mp used))

def hiddenDefinitions (defs : List Binding) (f : CNF Nat) : List Binding :=
  let live := neededNames defs (strip defs f).vars
  defs.filter fun d => !live.contains d.1

private theorem rowName_from_binding (d : Binding) (r : Clause Nat) (l : Literal Nat)
    (rowIn : r ∈ PolarityProjection.xorRows d.2.1 d.2.2 d.1) (litIn : l ∈ r) :
    l.1 = d.2.1 ∨ l.1 = d.2.2 ∨ l.1 = d.1 := by
  simp only [PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at rowIn
  rcases rowIn with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at litIn <;>
    rcases litIn with rfl | rfl | rfl <;> simp

theorem hidden_unobserved {defs : List Binding} (earlier : PortsEarlier defs) (f : CNF Nat) :
    Unobserved (hiddenDefinitions defs f) f := by
  let marked := neededNames defs (strip defs f).vars
  let dead := hiddenDefinitions defs f
  have marked_ok := neededNames_least defs (strip defs f).vars earlier
  have marked_free {v : Nat} (needed : v ∈ marked) : lookup dead v = none := by
    apply List.find?_eq_none.mpr
    intro d used
    have unmarked := (List.mem_filter.mp used).2
    change (!marked.contains d.1) = true at unmarked
    intro same
    have key : d.1 = v := beq_iff_eq.mp same
    have read := List.contains_iff_mem.mpr (show d.1 ∈ marked from key.symm ▸ needed)
    simp only [read,Bool.not_true,Bool.false_eq_true] at unmarked
  intro v used
  apply marked_free
  obtain ⟨r,kept,b,lit⟩ := CNF.mem_vars.mp used
  have fromInput := (List.mem_filter.mp kept).1
  by_cases defined : r ∈ header defs
  · obtain ⟨d,listed,inRows⟩ := List.mem_flatMap.mp defined
    have needed : d.1 ∈ marked := by
      by_contra missing
      have dDead : d ∈ dead := by
        apply List.mem_filter.mpr
        refine ⟨listed,?_⟩
        change (!marked.contains d.1) = true
        simp [missing]
      have removed := List.contains_iff_mem.mpr (show r ∈ header dead from
        List.mem_flatMap.mpr ⟨d,dDead,inRows⟩)
      have cannot := (List.mem_filter.mp kept).2
      change (!(header dead).contains r) = true at cannot
      simp only [removed,Bool.not_true,Bool.false_eq_true] at cannot
    have ports := marked_ok.2.1 d listed needed
    have one := rowName_from_binding d r (v,b) inRows lit
    change v = d.2.1 ∨ v = d.2.2 ∨ v = d.1 at one
    rcases one with rfl | rfl | rfl
    · exact ports.1
    · exact ports.2
    · exact needed
  · apply marked_ok.1
    exact CNF.mem_vars.mpr ⟨r,List.mem_filter.mpr ⟨fromInput,by simp [defined]⟩,b,lit⟩

theorem unique_of_subset {defs rest : List Binding} (unique : UniqueOutputs defs)
    (sub : rest ⊆ defs) : UniqueOutputs rest := by
  intro d used
  cases found : lookup rest d.1 with
  | none => have absurd := List.find?_eq_none.mp found d used; simp at absurd
  | some e =>
    have reads := List.find?_some (p := fun a : Binding => a.1 == d.1) found
    have key : e.1 = d.1 := beq_iff_eq.mp reads
    have old := unique e (sub (List.mem_of_find?_eq_some found))
    rw [key,unique d (sub used)] at old
    rw [Option.some.inj old]

theorem drop_hidden_eq_strip {defs : List Binding} (earlier : PortsEarlier defs)
    (single : UniqueOutputs defs) (f : CNF Nat) :
    dropAcyclic (hiddenDefinitions defs f) f = strip (hiddenDefinitions defs f) f := by
  have sub : hiddenDefinitions defs f ⊆ defs := fun _ used => (List.mem_filter.mp used).1
  exact dropAcyclic_eq_strip (fun _ h => earlier _ (sub h)) (unique_of_subset single sub)
    (hidden_unobserved earlier f)

def dropUnused (f : CNF Nat) : CNF Nat :=
  dropAcyclic (hiddenDefinitions (discover f) f) f

theorem dropUnused_sat (f : CNF Nat) : (dropUnused f).Satisfiable ↔ f.Satisfiable :=
  dropAcyclic_sat _ _

theorem dropUnused_sublist (f : CNF Nat) : (dropUnused f).Sublist f := dropAcyclic_sublist _ _

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.neededNames_least
#print axioms CanonicalResidual.ParityElimination.drop_hidden_eq_strip
