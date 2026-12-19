import ResidualInterfaceMask

/-! Native hardness of the combined fixed points after adding redundant crossings. -/
namespace CanonicalResidual.InterfaceSplit

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM CoverageJoin
open ComputableInPolyTime

private theorem relabel_clean (e : Nat ↪ Nat) {r : Clause Nat} (clean : ¬ Tautological r.toFinset) :
    ¬ Tautological (r.relabel e).toFinset := by
  have same : (r.relabel e).toFinset = r.toFinset.map (litMap e) := by
    ext l
    simp only [Clause.relabel,List.mem_toFinset,List.mem_map,Finset.mem_map]
    rfl
  rw [same,tautological_map]
  exact clean

private theorem triple_clean (f : CNF Nat) : ∀ c ∈ nativeTriple f, ¬ Tautological c.toFinset := by
  intro c known
  rcases List.mem_append.mp known with doubleRow | third
  · rcases List.mem_append.mp doubleRow with joinedRow | second
    · change c ∈ (SplitSigns.query f).relabel even ++ ((SplitSigns.query f).relabel odd ++ [[(0,true),(1,true),(3,true)]]) at joinedRow
      rcases List.mem_append.mp joinedRow with left | tail
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp left
        exact relabel_clean even (SplitSigns.query_clean f r hr)
      · rcases List.mem_append.mp tail with right | marker
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp right
          exact relabel_clean odd (SplitSigns.query_clean f r hr)
        · obtain rfl := List.mem_singleton.mp marker
          decide
    · obtain rfl := List.mem_singleton.mp second
      decide
  · obtain rfl := List.mem_singleton.mp third
    decide

private def negativeClause (v : Nat) : Clause Nat := [(2,false),(4,false),(v,false)]

def nativeMask (f : CNF Nat) : CNF Nat :=
  let rows := nativeTriple f
  rows ++ rows.distinctVars.map negativeClause

theorem nativeMask_poly : ComputableInPolyTime nativeMask encCNF encCNF := by
  have one : ComputableInPolyTime negativeClause encNat (encList (encPair encNat encBool)) :=
    consMap (const (2,false)) (consMap (const (4,false)) (consMap (id'.prod (const false)) (const ([] : Clause Nat))))
  exact listAppend' nativeTriple_poly ((ComputableInPolyTime.map one).comp
    ((CNF.computableInPolyTime_distinctVars encNat).comp nativeTriple_poly))

theorem nativeMask_encode (f : CNF Nat) :
    encode (nativeMask f) = mask (triple (SplitSigns.split (encode (SupportBlindReduction.reduceThreeSAT f)))) 2 4 := by
  unfold nativeMask
  rw [encode_append,Obligation.map_encode,CNF.distinctVars_toFinset,← vars_encode_no_taut _ (triple_clean f)]
  have same : (fun v => (negativeClause v).toFinset) = negativeRow 2 4 := by
    funext v
    simp [negativeClause,negativeRow]
  rw [same,Finset.filter_true_of_mem]
  · rw [nativeTriple_encode]
    rfl
  · intro r hr
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
    rintro ⟨⟨w,b⟩,yes,no⟩
    cases b
    · simp [negativeRow] at no
    · simp [negativeRow] at yes

theorem nativeMask_sat (f : CNF Nat) : (nativeMask f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,nativeMask_encode,triple_mask_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

theorem nativeMask_preprocess (f : CNF Nat) : encode (Obligation.preprocess (nativeMask f)) = encode (nativeMask f) := by
  let clean := Obligation.cleanRows (nativeMask f)
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  let full := triple (SplitSigns.split seed)
  have bundle : Obligation.keyOf clean = mask full 2 4 :=
    (Obligation.key_cleanRows _).trans (nativeMask_encode f)
  have h2 : 2 ∈ vars full := anchor_live seed (n := 1) (by decide)
  have h4 : 4 ∈ vars full := anchor_live seed (n := 2) (by decide)
  have names := ((congrArg vars bundle).trans (mask_vars full h2 h4)).trans ((vars_triple seed).trans (vars_double seed))
  have included : joined (SplitSigns.split seed) ⊆ Obligation.keyOf clean := by
    rw [bundle]
    exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have enough := (normalized_seven f).trans (Obligation.sourceRoots_count seed)
  have inert := joined_log_fixed_of_subset seed clean included names enough
  unfold Obligation.preprocess
  change encode (Obligation.reduce (Obligation.logCap clean) (vars (Obligation.keyOf clean)).card clean) = _
  cases size : (vars (Obligation.keyOf clean)).card <;>
    simpa only [Obligation.reduce,inert] using SplitSigns.encode_clean (nativeMask f)

private theorem connected_extend {f g : Key} (included : f ⊆ g) (same : vars f = vars g)
    (blocks : Components.blocks f = {vars f}) : Components.blocks g = {vars g} := by
  have whole (v : Nat) (live : v ∈ vars f) : Separator.component g ∅ v = vars g := by
    have used : Separator.component f ∅ v ∈ Components.blocks f := Finset.mem_image.mpr ⟨v,live,rfl⟩
    have cc := Finset.mem_singleton.mp (blocks ▸ used)
    refine Finset.Subset.antisymm (Components.component_within (same ▸ live)) ?_
    rw [← same,← cc]
    exact BatchSeparators.component_mono included live
  ext S
  constructor
  · intro seen
    obtain ⟨v,live,rfl⟩ := Finset.mem_image.mp seen
    exact Finset.mem_singleton.mpr (whole v (same.symm ▸ live))
  · intro eq
    obtain rfl := Finset.mem_singleton.mp eq
    obtain ⟨v,live,_⟩ := Finset.mem_image.mp (show vars f ∈ Components.blocks f from blocks.symm ▸ Finset.mem_singleton_self _)
    exact Finset.mem_image.mpr ⟨v,same ▸ live,whole v live⟩

private theorem augmented_residual (f : Key) (D bits : Finset Nat) (small : D.card ≤ 2) :
    let base := triple (SplitSigns.split f)
    let full := mask base 2 4
    let child := BatchSeparators.residual full D bits
    vars child = vars full \ D ∧ Components.blocks child = {vars child} := by
  let base := triple (SplitSigns.split f)
  let full := mask base 2 4
  let old := BatchSeparators.residual base D bits
  let child := BatchSeparators.residual full D bits
  have sub : old ⊆ child := BatchSeparators.residual_mono Finset.subset_union_left D bits
  have names : vars full = vars base := mask_vars base (anchor_live f (n := 1) (by decide))
    (anchor_live f (n := 2) (by decide))
  obtain ⟨before,connected⟩ := triple_residual f D bits small
  change vars old = vars base \ D at before
  have after : vars child = vars full \ D := by
    refine Finset.Subset.antisymm (BatchSeparators.vars_residual _ _ _) ?_
    rw [names,← before]
    exact BatchSeparators.active_mono sub
  exact ⟨after,connected_extend sub (before.trans ((congrArg (· \ D) names).symm.trans after.symm)) connected⟩

set_option maxHeartbeats 800000 in
private theorem augmented_structure (f : Key) :
    let full := mask (triple (SplitSigns.split f)) 2 4
    Components.blocks full = {vars full} ∧ BalancedComponents.choose full = none ∧ BatchSeparators.choose full 2 = none := by
  let base := triple (SplitSigns.split f)
  let full := mask base 2 4
  change Components.blocks full = {vars full} ∧ BalancedComponents.choose full = none ∧
    BatchSeparators.choose full 2 = none
  have names : vars full = vars base := mask_vars base (anchor_live f (n := 1) (by decide))
    (anchor_live f (n := 2) (by decide))
  have large : 18 ≤ (vars full).card := by
    have q : (vars (rename even (SplitSigns.split f))).card ≤ (vars full).card := by
      rw [names,vars_triple_sides]
      exact Finset.card_le_card Finset.subset_union_left
    rw [vars_rename,Finset.card_map] at q
    exact (SplitSigns.large f).trans q
  have remaining (D : Finset Nat) (small : D.card ≤ 2) :
      (vars full).card < 2*(vars full \ D).card := by
    have budget : (vars full).card ≤ (vars full \ D).card + D.card := by
      rw [Finset.card_sdiff_add_card]
      exact Finset.card_le_card Finset.subset_union_left
    omega
  refine ⟨connected_extend Finset.subset_union_left names.symm (triple_component f),?_,?_⟩
  · apply List.find?_eq_none.mpr
    intro v _ checked
    have valid : BalancedComponents.Balanced full v := of_decide_eq_true checked
    have small : ({v} : Finset Nat).card ≤ 2 := by simp
    obtain ⟨size,connected⟩ := augmented_residual f {v} ∅ small
    change vars (BatchSeparators.residual full {v} ∅) = vars full \ {v} at size
    change Components.blocks (BatchSeparators.residual full {v} ∅) = _ at connected
    have phase : BatchSeparators.residual full {v} ∅ = restrict full v false :=
      BatchSeparators.residual_single full v false
    rw [phase] at size connected
    have tooSmall := valid false _ (connected.symm ▸ Finset.mem_singleton_self (vars (restrict full v false)))
    rw [size] at tooSmall
    exact (Nat.not_le_of_gt (remaining {v} small)) tooSmall
  · apply List.find?_eq_none.mpr
    intro D listed checked
    have valid : BatchSeparators.Balanced full D := of_decide_eq_true checked
    have small := (BatchSeparators.candidate_spec.mp listed).2.2
    obtain ⟨size,connected⟩ := augmented_residual f D ∅ small
    have tooSmall := BatchSeparators.child_half valid (bits := ∅) (connected.symm ▸ Finset.mem_singleton_self _)
    rw [size] at tooSmall
    exact (Nat.not_le_of_gt (remaining D small)) tooSmall

def InterfaceFixed (f : CNF Nat) : Prop := BatchFixed f ∧ ∀ cap, choose cap (encode f) = none

theorem nativeMask_fixed (f : CNF Nat) : InterfaceFixed (nativeMask f) := by
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  let base := triple (SplitSigns.split seed)
  have p : 2 ∈ vars base := anchor_live seed (n := 1) (by decide)
  have q : 4 ∈ vars base := anchor_live seed (n := 2) (by decide)
  obtain ⟨connected,single,batch⟩ := augmented_structure seed
  obtain ⟨tail,signed⟩ := mask_coverage base p q (triple_masks seed)
  have width : ∀ c ∈ nativeMask f, c.length ≤ 3 := by
    intro c used
    rcases List.mem_append.mp used with original | added
    · exact (triple_fixed f).1.1.1.1 c original
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp added
      exact le_rfl
  refine ⟨⟨⟨⟨⟨width,?_,?_,?_⟩,nativeMask_preprocess f⟩,?_⟩,?_⟩,?_⟩
  · rw [nativeMask_encode]; exact connected
  · rw [nativeMask_encode]; exact tail
  · rw [nativeMask_encode]; exact signed
  · rw [nativeMask_encode]; exact single
  · rw [nativeMask_encode]; exact batch
  · intro cap
    rw [nativeMask_encode]
    exact mask_no_choice cap base p q

theorem interfaceFixed_npHard : NPHard encCNF {f | InterfaceFixed f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨nativeMask,nativeMask_poly,fun f =>
    ⟨fun yes => ⟨nativeMask_fixed f,(nativeMask_sat f).mpr yes⟩,fun m => (nativeMask_sat f).mp m.2⟩⟩

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.interfaceFixed_npHard
