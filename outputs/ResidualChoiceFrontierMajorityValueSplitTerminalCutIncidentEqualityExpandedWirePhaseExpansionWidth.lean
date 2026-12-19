import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseWidthBarrier

namespace CanonicalResidual.NAE

open scoped BigOperators

theorem next_union_bound {edges s : Hypergraph} {depth : Nat}
    (uniform : ThreeUniform edges) (expands : LargeUnions edges depth) (two : 2 ≤ depth)
    (inside : s ⊆ edges) (count : s.card = depth+1) :
    2*depth+2 ≤ (s.biUnion id).card := by
  let names := s.biUnion id
  have deletedLarge (e : Finset Nat) (he : e ∈ s) : 2*depth+1 ≤ ((s.erase e).biUnion id).card := by
    have erased : (s.erase e).card = depth := by rw [Finset.card_erase_of_mem he,count]; omega
    rw [← erased]
    exact expands _ ((Finset.erase_subset ..).trans inside) (Finset.card_pos.mp (by omega)) erased.le
  have sLive : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e,he⟩ := sLive
  have lower := (deletedLarge e he).trans
    (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.erase_subset e s)))
  by_contra! short
  change names.card < 2*depth+2 at short
  have covers (r : Finset Nat) (hr : r ∈ s) : (s.erase r).biUnion id = names := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.erase_subset r s))
    change names.card ≤ ((s.erase r).biUnion id).card
    have h := deletedLarge r hr
    omega
  have twice (x : Nat) (hx : x ∈ names) : 2 ≤ degree s x := by
    obtain ⟨r,hr,xr⟩ := Finset.mem_biUnion.mp hx
    rw [← covers r hr] at hx
    obtain ⟨t,ht,xt⟩ := Finset.mem_biUnion.mp hx
    have marked : ({r,t} : Hypergraph) ⊆ s.filter (fun u => x ∈ u) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · subst u
        exact Finset.mem_filter.mpr ⟨hr,xr⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ht).2,xt⟩
    have apart := (Finset.mem_erase.mp ht).1
    calc
      2 = ({r,t} : Hypergraph).card := by simp [Ne.symm apart]
      _ ≤ degree s x := Finset.card_le_card marked
  have total : 2*names.card ≤ 3*s.card := calc
    _ = ∑ _ ∈ names, (2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ names, degree s x := Finset.sum_le_sum twice
    _ = _ := degree_total s (fun r hr => uniform r (inside hr))
  change 2*depth+1 ≤ names.card at lower
  omega

end CanonicalResidual.NAE

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple)

def formSupports (f : Form) : NAE.Hypergraph := NAE.edgesOf (f.map Names)

theorem mem_formSupports {f : Form} {e : Finset Nat} :
    e ∈ formSupports f ↔ ∃ r ∈ f, (Names r).toFinset = e := by
  simp [formSupports,NAE.mem_edgesOf]

theorem formSupports_mono {f g : Form} (sub : f ⊆ g) : formSupports f ⊆ formSupports g := by
  intro e he
  obtain ⟨r,hr,eq⟩ := mem_formSupports.mp he
  exact mem_formSupports.mpr ⟨r,sub hr,eq⟩

theorem formSupports_card {f : Form} (linear : Linear f) : (formSupports f).card = f.toFinset.card := by
  have asImage : formSupports f = f.toFinset.image (fun r => (Names r).toFinset) := by
    ext e
    simp [mem_formSupports]
  rw [asImage]
  apply Finset.card_image_of_injOn
  intro r hr s hs eq
  have hx : r.1 ∈ Names r := by simp [Names,Pivot.rowNames]
  have hy : r.2.1 ∈ Names r := by simp [Names,Pivot.rowNames]
  have apart : r.1 ≠ r.2.1 := by
    rcases r with ⟨x,y,z⟩
    exact (row_distinct linear (List.mem_toFinset.mp hr)).1
  change (Names r).toFinset = (Names s).toFinset at eq
  have other (v : Nat) (live : v ∈ Names r) : v ∈ Names s :=
    List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr live)
  exact linear.2 _ (List.mem_toFinset.mp hr) _ (List.mem_toFinset.mp hs) _ hx _ hy apart (other _ hx) (other _ hy)

theorem formSupports_uniform {f : Form} (linear : Linear f) : NAE.ThreeUniform (formSupports f) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := mem_formSupports.mp he
  rw [List.toFinset_card_of_nodup (linear.1 r hr)]
  rfl

theorem formSupports_relabel (f : Form) (ρ : Nat → Nat) :
    formSupports (f.map (Pivot.rename ρ)) = NAE.renameEdges (formSupports f) ρ := by
  have rows : (f.map (Pivot.rename ρ)).map Names = (f.map Names).map (List.map ρ) := by
    simp only [List.map_map]
    rfl
  unfold formSupports
  rw [rows,NAE.edgesOf_rename]

theorem wired_form_expansion {depth : Nat} (g : OrientedWire depth) (f : Form) :
    NAE.LargeUnions (formSupports (wiredForm g f)) depth := by
  let rows := NAE.wiredRows g.gadget (labels f)
  have restored : (wiredForm g f).map Names = rows := by
    calc
      _ = rows.map (Names ∘ rowOfNames) := List.map_map
      _ = rows.map id := List.map_congr_left fun _ hr => names_rowOfNames (NAE.wiredRows_shape _ _ hr).1
      _ = _ := List.map_id rows
  unfold formSupports
  rw [restored]
  exact NAE.wired_expands g.gadget (labels f)

theorem negative_phase_needs_expansion_width {limit depth : Nat} {q : Query} {p : Ports.Ends} {c : List Nat}
    (two : 2 ≤ depth) (linear : Linear q.1) (localFreedom : LocalPinFreedom depth q.1)
    (expands : NAE.LargeUnions (formSupports q.1) depth)
    (scope : c ∈ Ports.Bundle.withinPins q p) (failure : Ports.BoundedPhase.inspect limit q p c = some false) :
    2*depth ≤ limit := by
  let rows := (Ports.body q.1 c).dedup
  let alphabet := (p.1 :: p.2 :: c.dedup).toFinset
  have sub : rows ⊆ q.1 := fun _ hr => (List.mem_filter.mp (List.mem_dedup.mp hr)).1
  have shape : Linear rows :=
    ⟨fun r hr => linear.1 r (sub hr),fun r hr s hs => linear.2 r (sub hr) s (sub hs)⟩
  have count : depth+1 ≤ (formSupports rows).card := by
    rw [formSupports_card shape,List.toFinset_card_of_nodup (List.nodup_dedup _)]
    change depth+1 ≤ rows.length
    by_contra! tooFew
    obtain ⟨apart,noModel⟩ := Ports.BoundedPhase.inspect_negative scope failure
    obtain ⟨a,works,l,r⟩ := localFreedom rows sub (by omega) p.1 p.2 apart true false
    exact noModel ⟨a,fun r hr => works r (List.mem_dedup.mpr hr),l,r⟩
  obtain ⟨t,subt,size⟩ := Finset.exists_subset_card_eq count
  have lower := NAE.next_union_bound (formSupports_uniform linear) expands two
    (subt.trans (formSupports_mono sub)) size
  have closed := Ports.parts_closed (Ports.Bundle.withinPins_exact.mp scope).1
  have space : t.biUnion id ⊆ alphabet := by
    intro x hx
    obtain ⟨e,he,inEdge⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_formSupports.mp (subt he)
    apply List.mem_toFinset.mpr
    rcases closed r (List.mem_dedup.mp hr) x (List.mem_toFinset.mp inEdge) with own | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_dedup.mpr own))
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have upper : alphabet.card ≤ limit+2 := by
    have a : alphabet.card ≤ (p.1 :: p.2 :: c.dedup).length := List.toFinset_card_le _
    have b := (Ports.BoundedPhase.inspect_facts failure).2.1
    simp only [List.length_cons] at a
    omega
  have covered := Finset.card_le_card space
  omega

theorem expanded_negative_word_table {limit depth : Nat} {q : Query} {p : Ports.Ends} {c : List Nat}
    (two : 2 ≤ depth) (linear : Linear q.1) (localFreedom : LocalPinFreedom depth q.1)
    (expands : NAE.LargeUnions (formSupports q.1) depth)
    (scope : c ∈ Ports.Bundle.withinPins q p) (failure : Ports.BoundedPhase.inspect limit q p c = some false) :
    2^(2*depth+1) ≤ (ConsequenceClosure.shortWords [false,true] limit).length+1 := by
  rw [Ports.BoundedFree.trial_count]
  have width := negative_phase_needs_expansion_width two linear localFreedom expands scope failure
  exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

private theorem phase_iterate_sublist {limit : Nat} (q : Query)
    (excludes : ∀ (r : Query), r.1 ⊆ q.1 → ∀ (p : Ports.Ends) (c : List Nat),
      c ∈ Ports.Bundle.withinPins r p → Ports.BoundedPhase.inspect limit r p c ≠ some false)
    (n : Nat) :
    (((Ports.BoundedPhase.step limit)^[n] q).1).Sublist q.1 ∧
      ((Ports.BoundedPhase.step limit)^[n] q).2 = q.2 := by
  have one (r : Query) (sub : r.1 ⊆ q.1) :
      (Ports.BoundedPhase.step limit r).1.Sublist r.1 ∧ (Ports.BoundedPhase.step limit r).2 = r.2 := by
    cases h : Ports.BoundedPhase.select limit r with
    | none => simp [Ports.BoundedPhase.step,h]
    | some out =>
      obtain ⟨p,_,picked⟩ := Ports.BoundedPhase.select_case h
      obtain ⟨c,listed,b,tests,rfl⟩ := Ports.BoundedPhase.pair_cases picked
      cases b
      · exact (excludes r sub p c listed tests).elim
      · simp only [Ports.BoundedPhase.step,h,Option.getD_some,Ports.Bundle.selectedInside,ite_true]
        exact ⟨Ports.Closure.exterior_sublist _ _,rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have result := one _ ih.1.subset
    exact ⟨result.1.trans ih.1,result.2.trans ih.2⟩

theorem expanded_phase_core_only_deletes {limit depth : Nat} {q : Query}
    (two : 2 ≤ depth) (small : limit < 2*depth) (linear : Linear q.1)
    (localFreedom : LocalPinFreedom depth q.1) (expands : NAE.LargeUnions (formSupports q.1) depth) :
    (Ports.BoundedPhase.core limit q).1.Sublist q.1 ∧ (Ports.BoundedPhase.core limit q).2 = q.2 := by
  apply phase_iterate_sublist
  intro r sub p c scope evidence
  have stillLinear : Linear r.1 :=
    ⟨fun r hr => linear.1 r (sub hr),fun r hr s hs => linear.2 r (sub hr) s (sub hs)⟩
  have stillFree : LocalPinFreedom depth r.1 := fun s h => localFreedom s (fun _ v => sub (h v))
  have stillExpands : NAE.LargeUnions (formSupports r.1) depth :=
    fun es h => expands es (h.trans (formSupports_mono sub))
  have need := negative_phase_needs_expansion_width two stillLinear stillFree stillExpands scope evidence
  omega

theorem relabelled_expanded_phase_core_only_deletes {cap limit : Nat} (g : OrientedWire (cap+2)) (q : Query)
    {ρ : Nat → Nat} (inj : Function.Injective ρ) (small : limit < 2*cap+4) :
    let image := relabelQuery ρ (wireTransform g q)
    (Ports.BoundedPhase.core limit image).1.Sublist image.1 ∧ (Ports.BoundedPhase.core limit image).2 = image.2 := by
  refine expanded_phase_core_only_deletes (depth := cap+2) (by omega) (by omega)
    (RegularScope.linear_rename inj (wiredForm_linear g q.1))
    (local_pin_freedom_relabel inj (wired_local_pin_freedom g q.1)) ?_
  change NAE.LargeUnions (formSupports ((wiredForm g q.1).map (Pivot.rename ρ))) (cap+2)
  rw [formSupports_relabel]
  exact NAE.rename_expands (wired_form_expansion g q.1) inj

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
