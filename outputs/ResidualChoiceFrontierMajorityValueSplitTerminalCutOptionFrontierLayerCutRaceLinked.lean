import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceFactoring

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (Form Triple Source rowHolds)
open Dominance.Checkpoint (front back)

set_option maxHeartbeats 1650000

def connector (n i : Nat) : Triple := (blockName i 0,firstExtra n,secondExtra n)

def tethers (n : Nat) : Form := (List.range n).map (connector n)

def linked (n : Nat) : Query := ((combined n).1 ++ tethers n,0,1)

theorem linked_row_count (n : Nat) : (linked n).1.length = 4*n+2 := by
  simp [linked,tethers,combined_row_count]
  omega

theorem tether_row {n i : Nat} (hi : i < n) : connector n i ∈ (linked n).1 :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem twin_rows (n : Nat) :
    (0,firstExtra n,secondExtra n) ∈ (combined n).1 ∧
      (1,firstExtra n,secondExtra n) ∈ (combined n).1 :=
  ⟨List.mem_append_right _ (by simp [extras]),List.mem_append_right _ (by simp [extras])⟩

theorem twin_rows_linked (n : Nat) :
    (0,firstExtra n,secondExtra n) ∈ (linked n).1 ∧
      (1,firstExtra n,secondExtra n) ∈ (linked n).1 :=
  ⟨List.mem_append_left _ (twin_rows n).1,List.mem_append_left _ (twin_rows n).2⟩

theorem opposite_of_twin_rows {f : Form} {x y : Nat} {a : Nat → Bool}
    (high : (0,x,y) ∈ f) (low : (1,x,y) ∈ f) (model : Source f a)
    (hi : a 0 = true) (lo : a 1 = false) : a x ≠ a y := by
  intro same
  have yes := model _ high
  have no := model _ low
  change a 0 = a x ∨ a 0 = a y at yes
  change a 1 = a x ∨ a 1 = a y at no
  rw [← same,or_self,hi] at yes
  rw [← same,or_self,lo] at no
  exact Bool.noConfusion (yes.trans no.symm)

theorem row_true_of_opposite {a : Nat → Bool} {x y z : Nat} (apart : a y ≠ a z) : rowHolds (x,y,z) a := by
  change a x = a y ∨ a x = a z
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> simp_all

theorem linked_models (n : Nat) {a : Nat → Bool} (hi : a 0 = true) (lo : a 1 = false) :
    Source (linked n).1 a ↔ Source (combined n).1 a := by
  constructor
  · exact fun h r hr => h r (List.mem_append_left _ hr)
  · intro base r used
    rcases List.mem_append.mp used with earlier | extra
    · exact base r earlier
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp extra
      exact row_true_of_opposite (opposite_of_twin_rows (twin_rows n).1 (twin_rows n).2 base hi lo)

theorem linked_pinned (n : Nat) : Pinned (linked n) := by
  obtain ⟨a,base,hi,lo⟩ := combined_pinned n
  exact ⟨a,(linked_models n hi lo).mpr base,hi,lo⟩

private theorem tether_no_mandatory (n : Nat) : (prepare (tethers n,(0,1))).1 = [] := by
  change mandatory (obligations (tethers n,(0,1))) = []
  have empty : (obligations (tethers n,(0,1))).filter (fun c => c.1 == c.2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c used repeated
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
    have mi := List.mem_range.mp hi
    have left : blockName i 0 < firstExtra n := by dsimp [blockName,firstExtra]; omega
    have mid : firstExtra n < secondExtra n := by simp [secondExtra]
    have right := left.trans mid
    have large : blockName i 0 ≠ 0 := by dsimp [blockName]; omega
    have concrete : options (0,1) (connector n i) =
        ((blockName i 0,firstExtra n),(blockName i 0,secondExtra n)) := by
      simp [connector,options,edge,min_eq_left left.le,min_eq_left right.le,
        max_eq_right left.le,max_eq_right right.le,large]
    change ((options (0,1) (connector n i)).1 == (options (0,1) (connector n i)).2) = true at repeated
    rw [concrete,beq_iff_eq] at repeated
    exact mid.ne (congrArg Prod.snd repeated)
  simp [mandatory,empty]

theorem linked_snapshot (n : Nat) :
    snapshot (linked n) =
      ((0,1),[],front n ++ (back n ++ (prepare (extras n)).2 ++ (prepare (tethers n,(0,1))).2)) := by
  have prior := congrArg Prod.snd (combined_snapshot n)
  change prepare (combined n) = ([],front n ++ (back n ++ (prepare (extras n)).2)) at prior
  have joined := prepared_append (combined n).1 (tethers n) (0,1)
    (congrArg Prod.fst prior) (tether_no_mandatory n)
  unfold snapshot
  change ((0,1),prepare ((combined n).1 ++ tethers n,0,1)) = _
  rw [joined]
  change ((0,1),[],(prepare (combined n)).2 ++ (prepare (tethers n,(0,1))).2) = _
  simp only [prior,List.append_assoc]

theorem linked_dominance_declines {cap n : Nat} (short : cap < 2^n) :
    Dominance.solve cap (linked n) = none := by
  apply Dominance.Checkpoint.solver_declines_with_larger_suffix (linked_snapshot n) _ short
  intro v hv
  simp only [names,List.flatMap_append]
  exact List.mem_append_left _ (List.mem_append_left _ hv)

theorem linked_profile (n : Nat) : SameProfile (linked n) (firstExtra n) (secondExtra n) := by
  have step (p : Nat) (pin : p = 0 ∨ p = 1)
      (used : (p,firstExtra n,secondExtra n) ∈ (linked n).1) (i : Nat) :
      firstExtra n ∈ wave (linked n) p i ↔ secondExtra n ∈ wave (linked n) p i := by
    have a : p ≠ firstExtra n := by rcases pin with rfl | rfl <;> (dsimp [firstExtra]; omega)
    have b : p ≠ secondExtra n := by rcases pin with rfl | rfl <;> (dsimp [firstExtra,secondExtra]; omega)
    cases i with
    | zero => change firstExtra n ∈ [p] ↔ secondExtra n ∈ [p]; simp [a.symm,b.symm]
    | succ i =>
      have named : p ∈ (frame (linked n)).2.1 := by
        rcases pin with rfl | rfl <;> simp [frame,Ports.Closure.keys,linked]
      obtain ⟨left,right⟩ := after_one used a b
      have move := wave_nested named (Nat.succ_le_succ (Nat.zero_le i))
      exact ⟨fun _ => move right,fun _ => move left⟩
  intro i
  exact ⟨step 0 (.inl rfl) (twin_rows_linked n).1 i,step 1 (.inr rfl) (twin_rows_linked n).2 i⟩

private theorem linked_twins_reject {n : Nat} {seen : List Nat}
    (same : firstExtra n ∈ seen ↔ secondExtra n ∈ seen) : passes (linked n) seen ≠ true := by
  intro ok
  rw [passes,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨hi,lo,rows⟩ := ok
  have note : seen.contains 1 = false := by
    change (!seen.contains 1) = true at lo
    cases eq : seen.contains 1 <;> simp_all
  have model : Source (linked n).1 seen.contains := fun t ht =>
    (rowCheck_exact ..).mp (List.all_eq_true.mp rows t ht)
  have forced := opposite_of_twin_rows (twin_rows_linked n).1 (twin_rows_linked n).2 model hi note
  exact forced (Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same))

theorem linked_geometric_declines (n : Nat) : LayerCut.finds (linked n) = false ∧ finds (linked n) = false := by
  constructor <;> apply Bool.eq_false_iff.mpr
  · intro yes
    obtain ⟨i,_,found⟩ := (LayerCut.finds_exact _).mp yes
    exact linked_twins_reject (linked_profile n i).1 found
  · intro yes
    exact linked_twins_reject (same_profile_wins (linked_profile n) _) yes

theorem linked_race_declines {n cap : Nat} (short : cap < 2^n) : solve cap (linked n) = none := by
  obtain ⟨old,two⟩ := linked_geometric_declines n
  simp [solve,LayerCut.solve,two,old,linked_dominance_declines short]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
