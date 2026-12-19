import ResidualBinaryBankDemandRadius

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.Barrier

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth

set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

private def vertices : List Nat := [0,3,6]
private def colours : List Nat := [0,1,2]
private def equation (start : Nat) : AffineEquation Nat := ⟨colours.map (start + ·),true⟩
private def rowsOf (u v : Nat) (shift : Bool) : CNF Nat :=
  colours.flatMap fun x => (colours.filter fun y => y != (if shift then (x+1)%3 else x)).map
    fun y => [(u+x,false),(v+y,false)]
private def withinRow (start : Nat) : CNF Nat := excludePair (colours.map (start + ·))
private def job : Job :=
  (vertices.map equation,((vertices.flatMap withinRow ++ rowsOf 0 3 false) ++ rowsOf 3 6 false) ++ rowsOf 0 6 true)

private theorem triangle_unsat : ¬ ∃ a,job.1.Holds a ∧ job.2.eval a = true := by
  rintro ⟨a,affine,binary⟩
  have demand (v : Nat) (hv : v ∈ vertices) : ∃ c ∈ colours,a (v+c) = true := by
    have formula := AffineHallDemands.demand_sound job.1 affine
    have row : AffineHallDemands.positiveDemand (equation v) ∈ AffineHallDemands.demands job.1 :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem hv,rfl⟩)
    have satisfied := (CNF.eval_eq_true_iff ..).mp formula _ row
    obtain ⟨l,listed,yes⟩ := (Clause.eval_eq_true_iff ..).mp satisfied
    simp only [AffineHallDemands.positiveDemand,equation,List.map_map,Function.comp_def] at listed
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp listed
    exact ⟨c,hc,yes⟩
  obtain ⟨x,hx,l⟩ := demand 0 (by simp [vertices])
  obtain ⟨y,hy,m⟩ := demand 3 (by simp [vertices])
  obtain ⟨z,hz,r⟩ := demand 6 (by simp [vertices])
  have compatible (u v : Nat) (shift : Bool) (inc : rowsOf u v shift ⊆ job.2)
      (i j : Nat) (hi : i ∈ colours) (hj : j ∈ colours) (a_i : a (u+i) = true) (a_j : a (v+j) = true) :
      j = (if shift then (i+1)%3 else i) := by
    by_contra h
    have edge : [(u+i,false),(v+j,false)] ∈ rowsOf u v shift :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,bne_iff_ne.mpr h⟩)⟩
    have yes := (CNF.eval_eq_true_iff ..).mp binary _ (inc edge)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,a_i,a_j] at yes
  have xy : y = x := compatible 0 3 false (fun _ h => List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))) x y hx hy l m
  have yz : z = y := compatible 3 6 false (fun _ h => List.mem_append_left _
    (List.mem_append_right _ h)) y z hy hz m r
  have xz : z = (x+1)%3 := compatible 0 6 true (fun _ h => List.mem_append_right _ h) x z hx hz l r
  rw [yz,xy] at xz
  simp [colours] at hx
  omega

private def menuRows : CNF Nat := AffineHallDemands.demands job.1

private def witnessAB (v : Nat) := v == 0 || v == 3
private def witnessBC (v : Nat) := v == 3 || v == 6
private def witnessAC (v : Nat) := v == 0 || v == 7

private theorem witness_table : menuRows.all (fun r => menuRows.all (fun s =>
    [witnessAB,witnessBC,witnessAC].any fun a => job.2.eval a && r.eval a && s.eval a)) = true := by
  decide +kernel

private theorem menu_scope : ChoiceLeaf.Scoped (names job) menuRows := by
  intro r hr l hl
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  exact ConsequenceClosure.signedNames_mem.mpr (List.mem_dedup.mpr
    (List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,(List.mem_filter.mp he).1,hv⟩)))

theorem triangle_pair_test_incomplete :
    (¬ ∃ a,job.1.Holds a ∧ job.2.eval a = true) ∧
    pairStops (BinaryAffine.summary job.2 (names job)) menuRows = false := by
  refine ⟨triangle_unsat,?_⟩
  have shape : job.2.all (fun r => decide (r.length ≤ 2)) = true := by decide +kernel
  have thin : ∀ r ∈ job.2,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp shape r hr)
  apply Bool.eq_false_iff.mpr
  intro stopped
  obtain ⟨r,hr,found⟩ := List.any_eq_true.mp stopped
  obtain ⟨s,hs,bad⟩ := List.any_eq_true.mp found
  have certificate := List.all_eq_true.mp (List.all_eq_true.mp witness_table r hr) s hs
  obtain ⟨a,_,both⟩ := List.any_eq_true.mp certificate
  obtain ⟨joined,still⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨base,first⟩ := Bool.and_eq_true_iff.mp joined
  exact (noPair_exact thin (menu_scope r hr) (menu_scope s hs)).mp bad ⟨a,base,first,still⟩

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.Barrier

