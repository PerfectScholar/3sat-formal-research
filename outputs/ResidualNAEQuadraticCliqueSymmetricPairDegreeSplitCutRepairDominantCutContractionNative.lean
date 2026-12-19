import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairDominantCutContraction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.DominantCut

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ZeroDemand

set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private theorem move_mem {q : Network} {center anchor v : Nat} (ha : anchor ∈ names q) (hv : v ∈ names q) :
    moveName center anchor v ∈ names q := by
  by_cases h : v = center <;> simp [moveName,h,ha,hv]

private theorem move_away {center anchor v : Nat} (distinct : center ≠ anchor) :
    moveName center anchor v ≠ center := by
  by_cases h : v = center <;> simp [moveName,h,distinct.symm]

private theorem contract_names {q : Network} {center anchor : Nat} (ha : anchor ∈ names q)
    (distinct : center ≠ anchor) :
    names (contractNetwork center anchor q) ⊆ names q ∧ center ∉ names (contractNetwork center anchor q) := by
  have named (v : Nat) (hv : v ∈ names (contractNetwork center anchor q)) :
      ∃ u ∈ names q, v = moveName center anchor u := by
    rcases List.mem_append.mp hv with load | wire
    · obtain ⟨d,hd,eq⟩ := List.mem_map.mp load
      obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hd
      exact ⟨old.1,List.mem_append_left _ (List.mem_map_of_mem ho),eq.symm⟩
    · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp wire
      obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hw)
      rcases List.mem_cons.mp used with h | h
      · exact ⟨old.1.1,List.mem_append_right _ (List.mem_flatMap.mpr ⟨old,ho,by simp⟩),h⟩
      · exact ⟨old.1.2,List.mem_append_right _ (List.mem_flatMap.mpr ⟨old,ho,by simp⟩),List.mem_singleton.mp h⟩
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := named v hv
    exact move_mem ha hu
  · intro hit
    obtain ⟨u,_,eq⟩ := named center hit
    exact move_away distinct eq.symm

theorem attempt_success {q out : Network} {center anchor : Nat} (hit : attempt q center anchor = some out) :
    Dominates q center anchor ∧ out = contractNetwork center anchor q := by
  have can : gate q center anchor = true := by
    cases h : gate q center anchor
    · simp [attempt,h] at hit
    · rfl
  exact ⟨(gate_exact q center anchor).mp can,by simpa [attempt,can] using hit.symm⟩

theorem attempt_names {q out : Network} {center anchor : Nat} (hit : attempt q center anchor = some out) :
    names out ⊆ names q ∧ center ∉ names out := by
  obtain ⟨safe,rfl⟩ := attempt_success hit
  exact contract_names safe.2.1 safe.2.2.1

theorem attempt_rank {q out : Network} {center anchor : Nat} (hit : attempt q center anchor = some out) :
    (names out).toFinset.card < (names q).toFinset.card := by
  obtain ⟨subset,away⟩ := attempt_names hit
  have seen := (attempt_success hit).1.1
  apply Finset.card_lt_card
  have inside : (names out).toFinset ⊆ (names q).toFinset := fun x hx =>
    List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hx))
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inside,?_⟩
  intro same
  exact away (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr seen))

theorem attempt_size {q out : Network} {center anchor : Nat} (hit : attempt q center anchor = some out) :
    out.1.length = q.1.length ∧ out.2.length ≤ q.2.length := by
  obtain ⟨_,rfl⟩ := attempt_success hit
  refine ⟨by simp [contractNetwork],?_⟩
  exact (List.length_filter_le ..).trans_eq (List.length_map ..)

theorem attempt_weight {q out : Network} {center anchor limit : Nat} (hit : attempt q center anchor = some out)
    (fit : BoundedWeights q limit) : BoundedWeights out limit := by
  obtain ⟨_,rfl⟩ := attempt_success hit
  constructor
  · intro d seen
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp seen
    exact fit.1 old ho
  · intro w seen
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter seen)
    exact fit.2 old ho

private abbrev N := encNat
private abbrev G := encNetwork
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev K := encKey
private abbrev W := encWire
private abbrev Ws := encWires
abbrev encRequest := encPair G K
private abbrev Q := encRequest

private theorem contact_poly :
    ComputableInPolyTime (fun p : (Network × (Nat × Nat)) × (Key × Nat) =>
      contact p.1.2.1 p.1.2.2 p.2) (encPair Q W) encBool := by
  let route := (fst Q W).snd'
  let row := (snd Q W).fst'
  exact bool_or' (bool_and' (beq row.fst' route.fst') (beq row.snd' route.snd'))
    (bool_and' (beq row.snd' route.fst') (beq row.fst' route.snd'))

private theorem other_poly :
    ComputableInPolyTime (fun p : (Network × (Nat × Nat)) × (Key × Nat) =>
      other p.1.2.1 p.1.2.2 p.2) (encPair Q W) encBool := by
  let c := (fst Q W).snd'.fst'
  let row := (snd Q W).fst'
  let touch := bool_or' (beq row.fst' c) (beq row.snd' c)
  exact bool_and' (bool_and' touch (bool_not.comp contact_poly)) (bne row.fst' row.snd')

private theorem load_poly : ComputableInPolyTime (fun p : Network × (Nat × Nat) => loadAt p.2.1 p.1.1) Q N := by
  let c := (fst Q D).snd'.fst'
  let row := snd Q D
  let list := (fst G K).fst'
  exact binary_sum.comp (mapWithInput (f := fun (p : Network × (Nat × Nat)) d => if d.1 == p.2.1 then d.2 else 0)
    list ((beq row.fst' c).ite row.snd' (const 0)))

private theorem bond_poly : ComputableInPolyTime (fun p : Network × (Nat × Nat) => bond p.2.1 p.2.2 p.1.2) Q N :=
  binary_sum.comp (mapWithInput (f := fun (p : Network × (Nat × Nat)) w => if contact p.2.1 p.2.2 w then w.2 else 0)
    (fst G K).snd' (contact_poly.ite (snd Q W).snd' (const 0)))

private theorem expense_poly : ComputableInPolyTime (fun p : Network × (Nat × Nat) => expense p.2.1 p.2.2 p.1.2) Q N :=
  binary_sum.comp (mapWithInput (f := fun (p : Network × (Nat × Nat)) w => if other p.2.1 p.2.2 w then w.2 else 0)
    (fst G K).snd' (other_poly.ite (snd Q W).snd' (const 0)))

theorem gate_poly : ComputableInPolyTime (fun p : Network × (Nat × Nat) => gate p.1 p.2.1 p.2.2) Q encBool := by
  let ns := network_names_poly.comp (fst G K)
  let route := snd G K
  let c := route.fst'
  let a := route.snd'
  let enough := binary_le' (binary_add' load_poly expense_poly) bond_poly
  exact bool_and' (bool_and' (bool_and' (contains ns c) (contains ns a)) (bne c a)) enough

private theorem move_poly {α : Type} {enc : α ↪ List Bool} {c a v : α → Nat}
    (hc : ComputableInPolyTime c enc N) (ha : ComputableInPolyTime a enc N) (hv : ComputableInPolyTime v enc N) :
    ComputableInPolyTime (fun x => moveName (c x) (a x) (v x)) enc N :=
  ((beq hv hc).ite ha hv).of_enc_eq (fun p => by simp [moveName])

theorem contract_poly :
    ComputableInPolyTime (fun p : Network × (Nat × Nat) => contractNetwork p.2.1 p.2.2 p.1) Q G := by
  let routeD := (fst Q D).snd'
  let d := snd Q D
  let ds := mapWithInput (f := fun (p : Network × (Nat × Nat)) d => (moveName p.2.1 p.2.2 d.1,d.2))
    (fst G K).fst' ((move_poly routeD.fst' routeD.snd' d.fst').prod d.snd')
  let routeW := (fst Q W).snd'
  let row := snd Q W
  let a := move_poly routeW.fst' routeW.snd' row.fst'.fst'
  let b := move_poly routeW.fst' routeW.snd' row.fst'.snd'
  let mapped := mapWithInput (f := fun (p : Network × (Nat × Nat)) w => wireMove p.2.1 p.2.2 w)
    (fst G K).snd' ((a.prod b).prod row.snd')
  let keep := bool_and' (bne (fst K N).fst' (fst K N).snd') (bne (snd K N) (const 0))
  exact ds.prod ((filter keep).comp mapped)

theorem attempt_poly : ComputableInPolyTime (fun p : Network × (Nat × Nat) => attempt p.1 p.2.1 p.2.2)
    Q (encOption G) :=
  gate_poly.ite ((optionSome G).comp contract_poly) (const none)

theorem dominant_controls :
    (attempt ([(0,1),(2,1)], [((0,1),2),((1,0),2),((0,2),1),((0,3),1),((0,4),1)]) 0 1).isSome = true ∧
    attempt ([], [((0,1),1),((0,2),1),((0,3),1),((0,4),1)]) 0 1 = none ∧
    (attempt ([], [((0,1),3),((0,2),1),((0,3),1),((0,4),1)]) 0 1).isSome = true := by decide

#print axioms attempt_rank
#print axioms attempt_size
#print axioms attempt_weight
#print axioms attempt_poly
#print axioms dominant_controls

end DominantCut
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
