import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairVolumeProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1700000

abbrev CutChoice := Nat × (Nat × Nat)
abbrev CostTable := List (Option Nat)

def Choices : List CutChoice → Nat → Nat → Prop
  | [], d, c => d = 0 ∧ c = 0
  | p::ps, d, c =>
      (∃ b, Choices ps d b ∧ c = p.2.1+b) ∨
      (∃ e b, Choices ps e b ∧ d = p.1+e ∧ c = p.2.2+b)

def demandLimit (ps : List CutChoice) : Nat := (ps.map Prod.fst).sum

def costLimit (ps : List CutChoice) : Nat := (ps.map fun p => max p.2.1 p.2.2).sum

theorem choices_bounds {ps : List CutChoice} {d c : Nat} (h : Choices ps d c) :
    d ≤ demandLimit ps ∧ c ≤ costLimit ps := by
  induction ps generalizing d c with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons p ps ih =>
    rcases h with ⟨b,used,rfl⟩ | ⟨e,b,used,rfl,rfl⟩
    · have ⟨one,two⟩ := ih used
      have bound := le_max_left p.2.1 p.2.2
      simp only [demandLimit,costLimit,List.map_cons,List.sum_cons] at one two ⊢
      omega
    · have ⟨one,two⟩ := ih used
      have bound := le_max_right p.2.1 p.2.2
      simp only [demandLimit,costLimit,List.map_cons,List.sum_cons] at one two ⊢
      omega

def minimumCost (a b : Option Nat) : Option Nat :=
  match a,b with
  | none,t => t
  | t,none => t
  | some x,some y => some (min x y)

theorem minimum_cost_sound {a b : Option Nat} {c : Nat} (hit : minimumCost a b = some c) :
    a = some c ∨ b = some c := by
  cases a with
  | none => exact .inr hit
  | some x =>
    cases b with
    | none => exact .inl hit
    | some y =>
      have same : min x y = c := Option.some.inj hit
      rcases min_choice x y with first | second
      · exact .inl (congrArg some (first.symm.trans same))
      · exact .inr (congrArg some (second.symm.trans same))

theorem minimum_cost_left (a : Nat) (b : Option Nat) :
    ∃ c, minimumCost (some a) b = some c ∧ c ≤ a := by
  cases b with
  | none => exact ⟨a,rfl,le_rfl⟩
  | some b => exact ⟨min a b,rfl,min_le_left _ _⟩

theorem minimum_cost_right (a : Option Nat) (b : Nat) :
    ∃ c, minimumCost a (some b) = some c ∧ c ≤ b := by
  cases a with
  | none => exact ⟨b,rfl,le_rfl⟩
  | some a => exact ⟨min a b,rfl,min_le_right _ _⟩

def tableRead (table : CostTable) (d : Nat) : Option Nat := table.getD d none

def addCost (shift : Nat) (entry : Option Nat) : Option Nat := entry.map (shift + ·)

def selectedCost (table : CostTable) (p : CutChoice) (d : Nat) : Option Nat :=
  if p.1 ≤ d then addCost p.2.2 (tableRead table (d-p.1)) else none

def updateCost (table : CostTable) (p : CutChoice) (d : Nat) : Option Nat :=
  minimumCost (addCost p.2.1 (tableRead table d)) (selectedCost table p d)

def initialCosts (bound : Nat) : CostTable := some 0 :: List.replicate bound none

def advanceCosts (bound : Nat) (table : CostTable) (p : CutChoice) : CostTable :=
  (List.range (bound+1)).map (updateCost table p)

def buildCosts (bound : Nat) (ps : List CutChoice) : CostTable :=
  ps.reverse.foldl (advanceCosts bound) (initialCosts bound)

structure ExactCosts (bound : Nat) (ps : List CutChoice) (table : CostTable) : Prop where
  length_eq : table.length = bound+1
  sound : ∀ d c, tableRead table d = some c → Choices ps d c
  complete : ∀ d c, d ≤ bound → Choices ps d c → ∃ z, tableRead table d = some z ∧ z ≤ c

theorem initial_costs_exact (bound : Nat) : ExactCosts bound [] (initialCosts bound) := by
  refine ⟨by simp [initialCosts],?_,?_⟩
  · intro d c hit
    cases d with
    | zero =>
      exact ⟨rfl,(Option.some.inj hit).symm⟩
    | succ d =>
      have no : tableRead (initialCosts bound) (d+1) = none := by
        simp [tableRead,List.getD_eq_getElem?_getD,initialCosts,List.getElem?_replicate]
        split <;> rfl
      rw [no] at hit
      cases hit
  · rintro d c _ ⟨rfl,rfl⟩
    exact ⟨0,rfl,le_rfl⟩

private theorem advance_read {bound : Nat} {table : CostTable} {p : CutChoice} {d : Nat}
    (room : d ≤ bound) : tableRead (advanceCosts bound table p) d = updateCost table p d := by
  have fits : d < (advanceCosts bound table p).length := by
    simp only [advanceCosts,List.length_map,List.length_range]
    omega
  rw [tableRead,List.getD_eq_getElem _ _ fits]
  simp [advanceCosts]

theorem exact_costs_advance {bound : Nat} {ps : List CutChoice} {table : CostTable}
    (state : ExactCosts bound ps table) (p : CutChoice) :
    ExactCosts bound (p::ps) (advanceCosts bound table p) := by
  refine ⟨by simp [advanceCosts],?_,?_⟩
  · intro d c hit
    have room : d ≤ bound := by
      by_contra outside
      have no : tableRead (advanceCosts bound table p) d = none := by
        apply List.getD_eq_default
        simp only [advanceCosts,List.length_map,List.length_range]
        omega
      rw [no] at hit
      cases hit
    rw [advance_read room] at hit
    rcases minimum_cost_sound hit with without | selected
    · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp without
      exact .inl ⟨v,state.sound _ _ hv,rfl⟩
    · have enough : p.1 ≤ d := by
        by_contra off
        simp [selectedCost,off] at selected
      rw [selectedCost,ite_eq_left enough] at selected
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp selected
      exact .inr ⟨d-p.1,v,state.sound _ _ hv,by omega,rfl⟩
  · intro d c room possible
    rw [advance_read room]
    rcases possible with ⟨cost,att,rfl⟩ | ⟨e,cost,att,rfl,rfl⟩
    · obtain ⟨z,hz,le⟩ := state.complete d cost room att
      have left : addCost p.2.1 (tableRead table d) = some (p.2.1+z) := by rw [hz]; rfl
      unfold updateCost
      rw [left]
      obtain ⟨k,h,cheap⟩ := minimum_cost_left _ (selectedCost table p d)
      exact ⟨k,h,by omega⟩
    · obtain ⟨z,hz,le⟩ := state.complete e cost (by omega) att
      have right : selectedCost table p (p.1+e) = some (p.2.2+z) := by
        rw [selectedCost,ite_eq_left (by omega),show p.1+e-p.1 = e by omega,hz]
        rfl
      unfold updateCost
      rw [right]
      obtain ⟨k,h,cheap⟩ := minimum_cost_right (addCost p.2.1 (tableRead table (p.1+e))) _
      exact ⟨k,h,by omega⟩

theorem build_costs_exact (bound : Nat) (ps : List CutChoice) : ExactCosts bound ps (buildCosts bound ps) := by
  induction ps with
  | nil => exact initial_costs_exact _
  | cons p ps ih =>
    simp only [buildCosts,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    exact exact_costs_advance ih p

theorem cost_table_prefix_bound (bound : Nat) (ps : List CutChoice) (i : Nat) :
    ExactCosts bound (ps.take i).reverse ((ps.take i).foldl (advanceCosts bound) (initialCosts bound)) := by
  simpa only [buildCosts,List.reverse_reverse] using build_costs_exact bound (ps.take i).reverse

def hasCheapSplit (total offset baseline : Nat) (table : CostTable) : Bool :=
  table.zipIdx.any fun row =>
    match row.1 with
    | none => false
    | some c => decide (baseline+c < min (offset+row.2) (total-(offset+row.2)))

theorem has_cheap_split_exact {bound : Nat} {ps : List CutChoice} {table : CostTable}
    (state : ExactCosts bound ps table) (room : demandLimit ps ≤ bound) (total offset baseline : Nat) :
    hasCheapSplit total offset baseline table = true ↔
      ∃ d c, Choices ps d c ∧ baseline+c < min (offset+d) (total-(offset+d)) := by
  unfold hasCheapSplit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨row,d⟩,seen,yes⟩
    cases row with
    | none => contradiction
    | some c =>
      have cell : tableRead table d = some c := by
        rw [tableRead,List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp seen]
        rfl
      exact ⟨d,c,state.sound d c cell,of_decide_eq_true yes⟩
  · rintro ⟨d,c,possible,small⟩
    have goalD := (choices_bounds possible).1.trans room
    obtain ⟨z,read,le⟩ := state.complete d c goalD possible
    have valid : d < table.length := by rw [state.length_eq]; omega
    have cell : table[d]? = some (some z) := by
      rw [List.getElem?_eq_getElem valid,← List.getD_eq_getElem _ _ valid]
      exact congrArg some read
    exact ⟨(some z,d),List.mk_mem_zipIdx_iff_getElem?.mpr cell,
      decide_eq_true (lt_of_le_of_lt (Nat.add_le_add_left le _) small)⟩

#print axioms choices_bounds
#print axioms build_costs_exact
#print axioms has_cheap_split_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
