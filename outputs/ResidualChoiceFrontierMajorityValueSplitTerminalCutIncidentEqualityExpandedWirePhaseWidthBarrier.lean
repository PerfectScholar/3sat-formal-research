import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedPhaseNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWiredHardness
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularPivotBoundary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source)
open scoped BigOperators

private def rowPairs (r : Triple) : Finset (Finset Nat) := (Names r).toFinset.powersetCard 2

theorem linear_rows_pair_bound {f : Form} (linear : Linear f) (alphabet : Finset Nat)
    (within : ∀ r ∈ f, ∀ x ∈ Names r, x ∈ alphabet) :
    3 * f.toFinset.card ≤ Nat.choose alphabet.card 2 := by
  classical
  have disjoint : (f.toFinset : Set Triple).PairwiseDisjoint rowPairs := by
    intro r hr s hs different
    apply Finset.disjoint_left.mpr
    intro pair rPair sPair
    obtain ⟨rNames,size⟩ := Finset.mem_powersetCard.mp rPair
    have sNames := (Finset.mem_powersetCard.mp sPair).1
    obtain ⟨x,y,sep,rfl⟩ := Finset.card_eq_two.mp size
    have hx : x ∈ ({x,y} : Finset Nat) := by simp
    have hy : y ∈ ({x,y} : Finset Nat) := by simp
    exact different (linear.2 r (List.mem_toFinset.mp hr) s (List.mem_toFinset.mp hs)
      x (List.mem_toFinset.mp (rNames hx)) y (List.mem_toFinset.mp (rNames hy)) sep
      (List.mem_toFinset.mp (sNames hx)) (List.mem_toFinset.mp (sNames hy)))
  have covered : f.toFinset.biUnion rowPairs ⊆ alphabet.powersetCard 2 := by
    intro pair present
    obtain ⟨r,hr,inRow⟩ := Finset.mem_biUnion.mp present
    obtain ⟨sub,n⟩ := Finset.mem_powersetCard.mp inRow
    exact Finset.mem_powersetCard.mpr
      ⟨fun _ h => within r (List.mem_toFinset.mp hr) _ (List.mem_toFinset.mp (sub h)),n⟩
  have count : ∀ r ∈ f.toFinset, (rowPairs r).card = 3 := by
    intro r hr
    have width : (Names r).toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup (linear.1 r (List.mem_toFinset.mp hr))]
      rfl
    rw [rowPairs,Finset.card_powersetCard,width]
    rfl
  have n : (f.toFinset.biUnion rowPairs).card = 3 * f.toFinset.card := by
    rw [Finset.card_biUnion disjoint]
    calc
      _ = ∑ _r ∈ f.toFinset, (3 : Nat) := Finset.sum_congr rfl count
      _ = _ := by simp [Nat.mul_comm]
  rw [← n,← Finset.card_powersetCard]
  exact Finset.card_le_card covered

private theorem linear_subset {f g : Form} (small : f ⊆ g) (linear : Linear g) : Linear f :=
  ⟨fun r hr => linear.1 r (small hr),fun r hr s hs => linear.2 r (small hr) s (small hs)⟩

theorem local_pin_freedom_relabel {depth : Nat} {f : Form} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (freedom : LocalPinFreedom depth f) : LocalPinFreedom depth (f.map (Pivot.rename ρ)) := by
  classical
  intro r sub small x y apart lo hi
  let inverse := Function.invFun ρ
  have inverseLeft := Function.leftInverse_invFun inj
  have roundTrip (row : Triple) : Pivot.rename inverse (Pivot.rename ρ row) = row := by
    rcases row with ⟨a,b,c⟩
    exact Prod.ext (inverseLeft a) (Prod.ext (inverseLeft b) (inverseLeft c))
  let old := r.map (Pivot.rename inverse)
  have included : old ⊆ f := by
    intro row hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (sub ht)
    rw [roundTrip]
    exact hu
  have size : old.length ≤ depth := by simpa [old] using small
  let value (a : Nat → Bool) (v : Nat) : Bool :=
    if v ∈ Set.range ρ then a (inverse v) else if v = x then lo else hi
  have fromImage (a : Nat → Bool) {v : Nat} (known : v ∈ Set.range ρ) : value a v = a (inverse v) := by
    simp only [value,ite_eq_left known]
  have exposed (a : Nat → Bool) (v : Nat) : value a (ρ v) = a v := by
    have origin : ρ v ∈ Set.range ρ := ⟨v,rfl⟩
    exact (fromImage a origin).trans (congrArg a (inverseLeft v))
  have lift (a : Nat → Bool) (works : Source old a) : Source r (value a) := by
    intro row hr
    obtain ⟨before,_live,rfl⟩ := List.mem_map.mp (sub hr)
    have present : before ∈ old := List.mem_map.mpr ⟨_,hr,roundTrip before⟩
    simpa only [Pivot.rename,SignedSharing.rowHolds,Prod.fst,Prod.snd,exposed] using works before present
  have firstOff (a : Nat → Bool) (miss : x ∉ Set.range ρ) : value a x = lo := by
    simp only [value,ite_eq_right miss,eq_self,ite_true]
  have secondOff (a : Nat → Bool) (miss : y ∉ Set.range ρ) : value a y = hi := by
    simp only [value,ite_eq_right miss,ite_eq_right (Ne.symm apart)]
  have constant (b : Bool) : Source old (fun _ => b) := fun _ _ => .inl rfl
  by_cases first : x ∈ Set.range ρ <;> by_cases second : y ∈ Set.range ρ
  · have distinct : inverse x ≠ inverse y := by
      intro eq
      exact apart ((Function.invFun_eq first).symm.trans ((congrArg ρ eq).trans (Function.invFun_eq second)))
    obtain ⟨a,works,l,r⟩ := freedom old included size (inverse x) (inverse y) distinct lo hi
    exact ⟨value a,lift a works,(fromImage a first).trans l,(fromImage a second).trans r⟩
  · exact ⟨value (fun _ => lo),lift (fun _ => lo) (constant lo),
      fromImage (fun _ => lo) first,secondOff (fun _ => lo) second⟩
  · exact ⟨value (fun _ => hi),lift (fun _ => hi) (constant hi),
      firstOff (fun _ => hi) first,fromImage (fun _ => hi) second⟩
  · exact ⟨value (fun _ => false),lift (fun _ => false) (constant false),
      firstOff (fun _ => false) first,secondOff (fun _ => false) second⟩

theorem negative_phase_needs_pairs {limit depth : Nat} {q : Query} {p : Ports.Ends} {c : List Nat}
    (linear : Linear q.1) (localFreedom : LocalPinFreedom depth q.1)
    (scope : c ∈ Ports.Bundle.withinPins q p) (failure : Ports.BoundedPhase.inspect limit q p c = some false) :
    3 * (depth+1) ≤ Nat.choose (limit+2) 2 := by
  let f := (Ports.body q.1 c).dedup
  let alphabet := (p.1 :: p.2 :: c.dedup).toFinset
  have inside : f ⊆ q.1 := fun _ used => (List.mem_filter.mp (List.mem_dedup.mp used)).1
  have closed := Ports.parts_closed (Ports.Bundle.withinPins_exact.mp scope).1
  have alphabetCovers (r : Triple) (hr : r ∈ f) (x : Nat) (hx : x ∈ Names r) : x ∈ alphabet := by
    apply List.mem_toFinset.mpr
    rcases closed r (List.mem_dedup.mp hr) x hx with internal | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_dedup.mpr internal))
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have multiple := linear_rows_pair_bound (linear_subset inside linear) alphabet alphabetCovers
  have tooMany : depth < f.length := by
    by_contra! less
    obtain ⟨apart,miss⟩ := Ports.BoundedPhase.inspect_negative scope failure
    obtain ⟨a,holds,lo,hi⟩ := localFreedom f inside less p.1 p.2 apart true false
    exact miss ⟨a,fun r hr => holds r (List.mem_dedup.mpr hr),lo,hi⟩
  have actualLimit := (Ports.BoundedPhase.inspect_facts failure).2.1
  have alphabetSize : alphabet.card ≤ limit+2 := by
    have hc : alphabet.card ≤ (p.1 :: p.2 :: c.dedup).length := List.toFinset_card_le _
    simp only [List.length_cons] at hc
    omega
  have sizef : f.toFinset.card = f.length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [sizef] at multiple
  exact (by omega : 3*(depth+1) ≤ 3*f.length).trans
    (multiple.trans (Nat.choose_le_choose 2 alphabetSize))

theorem small_phase_step_only_deletes {limit depth : Nat} {q : Query}
    (short : Nat.choose (limit+2) 2 < 3*(depth+1)) (linear : Linear q.1)
    (localFreedom : LocalPinFreedom depth q.1) :
    (Ports.BoundedPhase.step limit q).1.Sublist q.1 ∧ (Ports.BoundedPhase.step limit q).2 = q.2 := by
  cases found : Ports.BoundedPhase.select limit q with
  | none => simp [Ports.BoundedPhase.step,found]
  | some out =>
    obtain ⟨p,_,hit⟩ := Ports.BoundedPhase.select_case found
    obtain ⟨c,allowed,b,trial,rfl⟩ := Ports.BoundedPhase.pair_cases hit
    cases b
    · have lower := negative_phase_needs_pairs linear localFreedom allowed trial
      omega
    · simp only [Ports.BoundedPhase.step,found,Option.getD_some,Ports.Bundle.selectedInside,ite_true]
      exact ⟨Ports.Closure.exterior_sublist _ _,rfl⟩

theorem small_phase_core_only_deletes {limit depth : Nat} {q : Query}
    (short : Nat.choose (limit+2) 2 < 3*(depth+1)) (linear : Linear q.1)
    (localFreedom : LocalPinFreedom depth q.1) :
    (Ports.BoundedPhase.core limit q).1.Sublist q.1 ∧ (Ports.BoundedPhase.core limit q).2 = q.2 := by
  have run (n : Nat) :
      (((Ports.BoundedPhase.step limit)^[n] q).1).Sublist q.1 ∧
        ((Ports.BoundedPhase.step limit)^[n] q).2 = q.2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have localNow : LocalPinFreedom depth ((Ports.BoundedPhase.step limit)^[n] q).1 :=
        fun r sub => localFreedom r (fun _ hr => ih.1.subset (sub hr))
      have next := small_phase_step_only_deletes short (linear_subset ih.1.subset linear) localNow
      exact ⟨next.1.trans ih.1,next.2.trans ih.2⟩
  exact run _

theorem wired_small_phase_core_only_deletes {cap limit : Nat} (g : OrientedWire (cap+2)) (q : Query)
    (short : Nat.choose (limit+2) 2 < 3*(cap+3)) :
    (Ports.BoundedPhase.core limit (wireTransform g q)).1.Sublist (wireTransform g q).1 ∧
      (Ports.BoundedPhase.core limit (wireTransform g q)).2 = (wireTransform g q).2 :=
  small_phase_core_only_deletes (by simpa only [Nat.add_assoc] using short)
    (wiredForm_linear g q.1) (wired_local_pin_freedom g q.1)

theorem relabelled_wired_small_phase_core_only_deletes {cap limit : Nat} (g : OrientedWire (cap+2)) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) (short : Nat.choose (limit+2) 2 < 3*(cap+3)) :
    let image := relabelQuery ρ (wireTransform g q)
    (Ports.BoundedPhase.core limit image).1.Sublist image.1 ∧ (Ports.BoundedPhase.core limit image).2 = image.2 :=
  small_phase_core_only_deletes (by simpa only [Nat.add_assoc] using short)
    (RegularScope.linear_rename inj (wiredForm_linear g q.1))
    (local_pin_freedom_relabel inj (wired_local_pin_freedom g q.1))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
