import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairHub

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2000000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

abbrev encDemand := encPair encNat encNat
abbrev encDemands := encList encDemand
abbrev encWire := encPair encKey encNat
abbrev encWires := encList encWire
abbrev encNetwork := encPair encDemands encWires

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev W := encWire
private abbrev Ws := encWires
private abbrev G := encNetwork

private theorem hub_demand_poly : ComputableInPolyTime hubDemand Ns Ds := by
  let idx := zipIdx N
  let slot := unary_to_binary.comp (snd N U)
  let leaf := (binary_add' slot (const 2)).prod (binary_mul' (const 2) (fst N U))
  let anchor := binary_add' binary_sum (const 1)
  exact cons' ((const 0).prod anchor) (cons' ((const 1).prod anchor) ((map leaf).comp idx))

private theorem hub_wires_poly : ComputableInPolyTime (fun xs => xs.zipIdx.flatMap itemWires) Ns Ws := by
  let row := snd Ns (encPair N U)
  let slot := binary_add' (unary_to_binary.comp row.snd') (const 2)
  let weight := binary_mul' (const 2) row.fst'
  let first := ((const (encOut := N) 0).prod slot).prod weight
  let second := ((const (encOut := N) 1).prod slot).prod weight
  exact flatMapWithInput (f := fun (_ : List Nat) p => itemWires p) (zipIdx N)
    (cons' first (cons' second (const [])))

theorem hub_network_poly : ComputableInPolyTime hubNetwork Ns G := hub_demand_poly.prod hub_wires_poly

def ViolatingCut : Set Network := {q | ¬ CutPays q.1 q.2}
def UniformRepairSafe : Set Network := {q | CutPays q.1 q.2}

theorem violating_cut_hard : NPHard G ViolatingCut :=
  Partition_npHard.trans ⟨hubNetwork,hub_network_poly,partition_iff_hub_cut_failure⟩

theorem uniform_repair_safe_hard : coNPHard G UniformRepairSafe := by
  have same : UniformRepairSafe = ViolatingCutᶜ := by
    ext q
    simp [UniformRepairSafe,ViolatingCut]
  rw [same]
  exact violating_cut_hard.compl

def names (q : Network) : List Nat := q.1.map Prod.fst ++ q.2.flatMap (fun w => [w.1.1,w.1.2])

private theorem names_poly : ComputableInPolyTime names G Ns := by
  let units := (map (fst N N)).comp (fst Ds Ws)
  let w := (snd G W).fst'
  let wire := cons' w.fst' (cons' w.snd' (const []))
  exact listAppend' units (flatMapWithInput (f := fun (_ : Network) r => [r.1.1,r.1.2]) (snd Ds Ws) wire)

theorem network_names_poly : ComputableInPolyTime names G Ns := names_poly

abbrev violates (q : Network) (side : Nat → Bool) : Prop :=
  capacity q.2 side < min (mass q.1 side) (mass q.1 (fun v => !side v))

def checkCut (p : Network × List Nat) : Bool :=
  decide (violates p.1 (fun v => p.2.contains v))

private theorem mass_poly (outside : Bool) :
    ComputableInPolyTime (fun p : Network × List Nat =>
      mass p.1.1 (fun v => if outside then !p.2.contains v else p.2.contains v))
      (encPair G Ns) N := by
  let J := encPair G Ns
  let namesSelected := (fst J D).snd'
  let row := snd J D
  let on := contains namesSelected row.fst'
  have flag : ComputableInPolyTime (fun p : (Network × List Nat) × (Nat × Nat) =>
      if outside then !p.1.2.contains p.2.1 else p.1.2.contains p.2.1) (encPair J D) encBool := by
    cases outside
    · exact on
    · exact bool_not.comp on
  exact binary_sum.comp (mapWithInput (f := fun (p : Network × List Nat) d =>
    if (if outside then !p.2.contains d.1 else p.2.contains d.1) then d.2 else 0)
    (fst G Ns).fst' (flag.ite row.snd' (const 0)))

private theorem capacity_poly :
    ComputableInPolyTime (fun p : Network × List Nat => capacity p.1.2 (fun v => p.2.contains v))
      (encPair G Ns) N := by
  let J := encPair G Ns
  let namesSelected := (fst J W).snd'
  let row := snd J W
  let left := contains namesSelected row.fst'.fst'
  let right := contains namesSelected row.fst'.snd'
  let cross := bool_not.comp (beq left right)
  have term : ComputableInPolyTime (fun (p : (Network × List Nat) × (Key × Nat)) =>
      if p.1.2.contains p.2.1.1 != p.1.2.contains p.2.1.2 then p.2.2 else 0) (encPair J W) N :=
    (cross.ite row.snd' (const 0)).of_enc_eq (fun _ => rfl)
  exact binary_sum.comp (mapWithInput (f := fun (p : Network × List Nat) (w : Key × Nat) =>
    if p.2.contains w.1.1 != p.2.contains w.1.2 then w.2 else 0) (fst G Ns).snd' term)

theorem check_cut_poly : ComputableInPolyTime checkCut (encPair G Ns) encBool := by
  let smaller := binary_min' (mass_poly false) (mass_poly true)
  exact binary_lt' capacity_poly smaller

private theorem restrict_side {q : Network} {a b : Nat → Bool} (agree : ∀ v ∈ names q, a v = b v) :
    violates q a ↔ violates q b := by
  have charge (d : Nat × Nat) (used : d ∈ q.1) : a d.1 = b d.1 :=
    agree _ (List.mem_append_left _ (List.mem_map_of_mem used))
  have wire (w : Key × Nat) (used : w ∈ q.2) : a w.1.1 = b w.1.1 ∧ a w.1.2 = b w.1.2 := by
    refine ⟨agree _ ?_,agree _ ?_⟩ <;> apply List.mem_append_right _ <;>
      exact List.mem_flatMap.mpr ⟨w,used,by simp⟩
  have left : mass q.1 a = mass q.1 b := by
    unfold mass
    rw [List.map_congr_left (fun d hd => by rw [charge d hd])]
  have right : mass q.1 (fun v => !a v) = mass q.1 (fun v => !b v) := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    exact congrArg (fun bit : Bool => if !bit then d.2 else 0) (charge d hd)
  have cut : capacity q.2 a = capacity q.2 b := by
    unfold capacity
    rw [List.map_congr_left (fun w hw => by rw [(wire w hw).1,(wire w hw).2])]
  simp only [violates,left,right,cut]

theorem violates_congr_names {q : Network} {a b : Nat → Bool} (agree : ∀ v ∈ names q, a v = b v) :
    violates q a ↔ violates q b :=
  restrict_side agree

private def witnessedViolation (q : Network) (vs : Multiset Nat) : Prop :=
  violates q (fun v => decide (v ∈ vs))

private theorem cut_witness_equiv :
    ({q | ∃ vs ≤ (names q : Multiset Nat), witnessedViolation q vs} : Set Network) = ViolatingCut := by
  apply Set.ext
  intro q
  change (∃ vs ≤ (names q : Multiset Nat), witnessedViolation q vs) ↔ ¬ CutPays q.1 q.2
  rw [cut_counterexample_iff]
  constructor
  · rintro ⟨vs,_,h⟩
    exact ⟨fun v => decide (v ∈ vs),lt_min_iff.mp h⟩
  · rintro ⟨side,lo,hi⟩
    let selected := (names q).filter side
    refine ⟨selected,(Multiset.coe_le.mpr (List.filter_sublist (l := names q)).subperm),?_⟩
    have agrees : ∀ v ∈ names q, side v = decide (v ∈ (selected : Multiset Nat)) := by
      intro v hv
      apply Bool.eq_iff_iff.mpr
      simp [selected,hv]
    exact (restrict_side agrees).mp (lt_min lo hi)

theorem violating_cut_mem_NP : ViolatingCut ∈ NP G := by
  rw [← cut_witness_equiv]
  apply mem_NP_of_subMultisetWitness names_poly check_cut_poly
  intro q selected _
  have same (v : Nat) : selected.contains v = decide (v ∈ (selected : Multiset Nat)) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [checkCut,decide_eq_true_eq,witnessedViolation,same]

theorem violating_cut_npComplete : NPComplete G ViolatingCut :=
  ⟨violating_cut_mem_NP,violating_cut_hard⟩

theorem uniform_repair_safe_coNPComplete : coNPComplete G UniformRepairSafe := by
  have same : UniformRepairSafe = ViolatingCutᶜ := by
    ext q
    simp [UniformRepairSafe,ViolatingCut]
  rw [same]
  exact violating_cut_npComplete.compl

theorem P_eq_NP_of_uniform_repair_tester (test : Network → Bool)
    (cost : ComputableInPolyTime test G encBool)
    (exactly : ∀ q, test q = true ↔ CutPays q.1 q.2)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Partition_npComplete.P_eq_NP_of_mem_P _ enc
  refine ⟨fun xs => !test (hubNetwork xs),bool_not.comp (cost.comp hub_network_poly),?_⟩
  intro xs
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  rw [neg,exactly,← partition_iff_hub_cut_failure]

theorem equal_size_hub_controls :
    hubNetwork [1,1] ∈ ViolatingCut ∧ hubNetwork [1,2] ∈ UniformRepairSafe := by
  constructor
  · apply (partition_iff_hub_cut_failure [1,1]).mp
    exact mem_Partition_iff_sublist.mpr ⟨[1],(List.Sublist.refl [1]).cons 1,by decide⟩
  · by_contra fails
    have partition := (partition_iff_hub_cut_failure [1,2]).mpr fails
    obtain ⟨ys,_,h⟩ := mem_Partition_iff_sublist.mp partition
    norm_num at h
    omega

#print axioms hub_network_poly
#print axioms check_cut_poly
#print axioms violating_cut_npComplete
#print axioms uniform_repair_safe_coNPComplete
#print axioms P_eq_NP_of_uniform_repair_tester
#print axioms equal_size_hub_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
