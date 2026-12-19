import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTableHubsNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 2100000

def demandGcd (ps : List CutChoice) : Nat := (ps.map Prod.fst).foldr Nat.gcd 0

def demandScale (ps : List CutChoice) : Nat := max 1 (demandGcd ps)

def divideDemand (g : Nat) (p : CutChoice) : CutChoice := (p.1/g,p.2)

private theorem demand_gcd_dvd {ps : List CutChoice} {p : CutChoice} (hit : p ∈ ps) :
    demandGcd ps ∣ p.1 := by
  induction ps with
  | nil => simp at hit
  | cons a ps ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih rest)

theorem demand_scale_dvd {ps : List CutChoice} {p : CutChoice} (hit : p ∈ ps) :
    demandScale ps ∣ p.1 := by
  by_cases empty : demandGcd ps = 0
  · simp [demandScale,empty]
  · rw [demandScale,max_eq_right (Nat.one_le_iff_ne_zero.mpr empty)]
    exact demand_gcd_dvd hit

theorem choices_scale_exact {g : Nat} {ps : List CutChoice} (factor : ∀ p ∈ ps, g ∣ p.1) {d c : Nat} :
    Choices ps d c ↔ ∃ k, Choices (ps.map (divideDemand g)) k c ∧ k*g = d := by
  induction ps generalizing d c with
  | nil =>
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨0,⟨rfl,rfl⟩,Nat.zero_mul _⟩
    · rintro ⟨_,⟨rfl,rfl⟩,hd⟩
      exact ⟨by simpa only [Nat.zero_mul] using hd.symm,rfl⟩
  | cons p ps ih =>
    have head : p.1/g*g = p.1 := Nat.div_mul_cancel (factor _ (List.mem_cons_self))
    have tail : ∀ x ∈ ps, g ∣ x.1 := fun x hx => factor x (List.mem_cons_of_mem _ hx)
    constructor
    · rintro (⟨z,choose,rfl⟩ | ⟨e,z,choose,rfl,rfl⟩)
      · obtain ⟨k,hit,hd⟩ := (ih tail).mp choose
        exact ⟨k,.inl ⟨z,hit,rfl⟩,hd⟩
      · obtain ⟨k,hit,hd⟩ := (ih tail).mp choose
        exact ⟨p.1/g+k,.inr ⟨k,z,hit,rfl,rfl⟩,by rw [Nat.add_mul,head,hd]⟩
    · rintro ⟨k,hit,hd⟩
      rcases hit with ⟨z,choose,rfl⟩ | ⟨e,z,choose,rfl,rfl⟩
      · exact .inl ⟨z,(ih tail).mpr ⟨k,choose,hd⟩,rfl⟩
      · refine .inr ⟨e*g,z,(ih tail).mpr ⟨e,choose,rfl⟩,?_,rfl⟩
        change (p.1/g+e)*g = d at hd
        rw [Nat.add_mul,head] at hd
        exact hd.symm

def hasScaledSplit (total offset g : Nat) (table : CostTable) : Bool :=
  table.zipIdx.any fun row =>
    row.1.elim false (fun c => decide (c < min (offset+row.2*g) (total-(offset+row.2*g))))

theorem scaled_split_exact {bound : Nat} {ps : List CutChoice} {table : CostTable}
    (state : ExactCosts bound ps table) (room : demandLimit ps ≤ bound) (total offset g : Nat) :
    hasScaledSplit total offset g table = true ↔
      ∃ k c, Choices ps k c ∧ c < min (offset+k*g) (total-(offset+k*g)) := by
  unfold hasScaledSplit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨entry,k⟩,seen,yes⟩
    cases entry with
    | none => contradiction
    | some c =>
      have cell : tableRead table k = some c := by
        rw [tableRead,List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp seen]
        rfl
      exact ⟨k,c,state.sound k c cell,of_decide_eq_true yes⟩
  · rintro ⟨k,c,possible,small⟩
    have enough := (choices_bounds possible).1.trans room
    obtain ⟨z,read,le⟩ := state.complete k c enough possible
    have valid : k < table.length := by rw [state.length_eq]; omega
    have cell : table[k]? = some (some z) := by
      rw [List.getElem?_eq_getElem valid,← List.getD_eq_getElem _ _ valid]
      exact congrArg some read
    exact ⟨(some z,k),List.mk_mem_zipIdx_iff_getElem?.mpr cell,decide_eq_true (lt_of_le_of_lt le small)⟩

def scaledHubDemand (q : HubInput) : Nat :=
  demandLimit (q.2.map (divideDemand (demandScale q.2)))

theorem scaled_hub_choice_limit (right : Bool) (q : HubInput) :
    demandLimit ((q.2.map (hubChoice right)).map (divideDemand (demandScale q.2))) = scaledHubDemand q := by
  simp only [scaledHubDemand,demandLimit,List.map_map,Function.comp_def,divideDemand,hubChoice]

def scaledHubPhase (right : Bool) (budget : Nat) (q : HubInput) : Bool :=
  let g := demandScale q.2
  let ps := (q.2.map (hubChoice right)).map (divideDemand g)
  hasScaledSplit (hubTotal q) (hubOffset right q) g (buildCosts (min (scaledHubDemand q) budget) ps)

theorem scaled_hub_phase_exact {budget : Nat} {q : HubInput} (room : scaledHubDemand q ≤ budget) (right : Bool) :
    scaledHubPhase right budget q = testHubPhase right q := by
  let g := demandScale q.2
  let raw := q.2.map (hubChoice right)
  let ps := raw.map (divideDemand g)
  have small : demandLimit ps ≤ min (scaledHubDemand q) budget := by
    rw [Nat.min_eq_left room]
    exact le_of_eq (scaled_hub_choice_limit right q)
  have factor : ∀ p ∈ raw, g ∣ p.1 := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    change demandScale q.2 ∣ a.1
    exact demand_scale_dvd ha
  have a := scaled_split_exact (build_costs_exact _ ps) small (hubTotal q) (hubOffset right q) g
  have b := has_cheap_split_exact (build_costs_exact (demandLimit raw) raw) le_rfl (hubTotal q) (hubOffset right q) 0
  apply Bool.eq_iff_iff.mpr
  change hasScaledSplit _ _ g (buildCosts _ ps) = true ↔ hasCheapSplit _ _ 0 (buildCosts (demandLimit raw) raw) = true
  rw [a,b]
  simp only [zero_add]
  constructor
  · rintro ⟨k,c,att,small⟩
    exact ⟨k*g,c,(choices_scale_exact factor).mpr ⟨k,att,rfl⟩,small⟩
  · rintro ⟨d,c,att,small⟩
    obtain ⟨k,found,rfl⟩ := (choices_scale_exact factor).mp att
    exact ⟨k,c,found,small⟩

def tryScaledHub (budget : Nat) (q : HubInput) : Option Bool :=
  if scaledHubDemand q ≤ budget then some (scaledHubPhase false budget q || scaledHubPhase true budget q)
  else none

theorem try_scaled_hub_exact (budget : Nat) (q : HubInput) :
    tryScaledHub budget q = some true ↔
      scaledHubDemand q ≤ budget ∧ ∃ s : Nat → Bool, violates (weightedHub q) s := by
  by_cases room : scaledHubDemand q ≤ budget
  · rw [tryScaledHub,ite_eq_left room,scaled_hub_phase_exact room,scaled_hub_phase_exact room,Option.some.injEq,
      ← weightedHubViolation,weighted_hub_violation_exact,and_iff_right room]
  · simp [tryScaledHub,room]

theorem try_scaled_hub_none (budget : Nat) (q : HubInput) :
    tryScaledHub budget q = none ↔ budget < scaledHubDemand q := by
  by_cases room : scaledHubDemand q ≤ budget
  · simp [tryScaledHub,room,Nat.not_lt.mpr room]
  · simp [tryScaledHub,room,Nat.lt_of_not_ge room]

def tryLinearScaledHub (perLeaf : Nat) (q : HubInput) : Option Bool :=
  tryScaledHub (q.2.length*perLeaf) q

private theorem demand_gcd_uniform (ps : List CutChoice) (w : Nat) (equal : ∀ p ∈ ps, p.1 = w) :
    demandGcd ps = if ps.isEmpty then 0 else w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := equal p List.mem_cons_self
    have tail := ih (fun x hx => equal x (List.mem_cons_of_mem _ hx))
    change Nat.gcd p.1 (demandGcd ps) = w
    rw [head,tail]
    cases ps <;> simp

theorem scaled_hub_uniform_demand (q : HubInput) (w : Nat) (positive : 0 < w)
    (equal : ∀ p ∈ q.2, p.1 = w) : scaledHubDemand q = q.2.length := by
  cases rows : q.2 with
  | nil => simp [scaledHubDemand,rows,demandLimit]
  | cons p ps =>
    have scale : demandScale q.2 = w := by
      have value : demandGcd q.2 = w := by
        simpa only [rows,List.isEmpty_cons,Bool.false_eq_true,ite_false] using demand_gcd_uniform q.2 w equal
      rw [demandScale,value,max_eq_right (Nat.one_le_of_lt positive)]
    unfold scaledHubDemand demandLimit
    simp only [List.map_map,Function.comp_def,divideDemand,scale]
    have same : (q.2.map fun a => a.1/w) = q.2.map (fun _ => 1) := by
      apply List.map_congr_left
      intro a ha
      rw [equal a ha,Nat.div_self positive]
    rw [same,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_one,rows]

theorem scaled_hub_controls :
    tryLinearHubViolation 1 ((2^100,2^100),[(2^100,(1,1)),(2^100,(1,1))]) = none ∧
    tryLinearScaledHub 1 ((2^100,2^100),[(2^100,(1,1)),(2^100,(1,1))]) = some true ∧
    tryLinearScaledHub 1 ((4,4),[(2,(2,2)),(4,(4,4))]) = none := by decide

#print axioms demand_scale_dvd
#print axioms choices_scale_exact
#print axioms try_scaled_hub_exact
#print axioms try_scaled_hub_none
#print axioms scaled_hub_uniform_demand
#print axioms scaled_hub_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
