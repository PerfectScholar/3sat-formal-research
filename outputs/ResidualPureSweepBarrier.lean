import ResidualPureSweepPadding
import ResidualPureSweepNative
import ResidualComponents
import GridEliminationNative

/-! Connected, polarity-balanced inputs still obstruct exact binary phase recognition. -/
namespace CanonicalResidual.PureSweep

open Cslib.Logic.PL Cslib.Complexity DistinctSupports
open Turing.MultiTapeTM ComputableInPolyTime

def connectedImage (f : CNF Nat) : CNF Nat := ScopePadding.logAutarkyPad (BinaryLookahead.reduce f)

private def parameter (f : CNF Nat) : Nat := (BinaryLookahead.reduce f).length + 32

theorem connectedImage_poly : ComputableInPolyTime connectedImage encCNF encCNF :=
  ScopePadding.logAutarkyPad_poly.comp BinaryLookahead.reduce_poly

theorem connectedImage_sat (f : CNF Nat) : (connectedImage f).Satisfiable ↔ f ∈ ThreeSAT :=
  (ScopePadding.autarkyPad_sat (parameter f) _).trans (BinaryLookahead.reduce_sat f)

theorem connectedImage_shape (f : CNF Nat) : DistinctThree (connectedImage f) :=
  ScopePadding.autarkyPad_shape (parameter f) _ (BinaryLookahead.reduceShape f)

theorem connectedImage_both (f : CNF Nat) : BothSigns (connectedImage f) :=
  fun _ live b => ScopePadding.autarkyPad_both_signs (parameter f) (by unfold parameter; omega) _ live b

theorem connectedImage_prepared (f : CNF Nat) : prepare (connectedImage f) = connectedImage f :=
  prepare_of_both (connectedImage_both f)

theorem hub_occurs (f : CNF Nat) : 0 ∈ (connectedImage f).vars := by
  let src := BinaryLookahead.reduce f
  exact ((ScopePadding.autarkyPad_retains (parameter f) src).names_eq 0).mpr
    (ScopePadding.aux_used (ScopePadding.autarkyCap (parameter f)) src
      (by simp [ScopePadding.fenceSize]))

theorem connectedImage_no_small_autarky (f : CNF Nat) :
    AutarkyWidth.NoSmallAutarky (connectedImage f) (connectedImage f).length.log2 := by
  intro assigned value available nonempty safe
  have enough : (connectedImage f).length.log2 ≤ parameter f :=
    ScopePadding.autarky_output_cap (BinaryLookahead.reduce f) (BinaryLookahead.reduceShape f)
  exact enough.trans_lt (ScopePadding.autarkyPad_no_small (parameter f) _
    assigned value available nonempty safe)

theorem components_of_hub (g : CNF Nat) (shape : DistinctThree g) (hub : 0 ∈ g.vars)
    (edges : ∀ v ∈ g.vars, ∃ r ∈ g, v ∈ support r ∧ 0 ∈ support r) :
    Components.blocks (encode g) = {vars (encode g)} := by
  let key := encode g
  have clean (r : Clause Nat) (hr : r ∈ g) : ¬Tautological r.toFinset :=
    (GridBarrier.source_row (shape.1 r hr).1 (shape.1 r hr).2).2
  have allVars : vars key = g.vars.toFinset := GridBarrier.vars_encode_no_taut g clean
  have hubLive : 0 ∈ vars key := by rw [allVars]; exact List.mem_toFinset.mpr hub
  have every (v : Nat) (live : v ∈ vars key) : v ∈ Separator.component key ∅ 0 := by
    rw [allVars] at live
    obtain ⟨r,hr,hv,h0⟩ := edges v (List.mem_toFinset.mp live)
    obtain ⟨p,hp,hp0⟩ := support_mem.mp h0
    obtain ⟨q,hq,hqv⟩ := support_mem.mp hv
    have row : r.toFinset ∈ key := GridBarrier.mem_encode.mpr ⟨⟨r,hr,rfl⟩,clean r hr⟩
    have root := Separator.component_seed key ∅ 0
    have inside : q.1 ∈ Separator.component key ∅ 0 :=
      Separator.extend_inside (Components.closed_at hubLive) row
        (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq) (hp0.symm ▸ root) (by simp)
    exact hqv ▸ inside
  have full : Separator.component key ∅ 0 = vars key :=
    Finset.Subset.antisymm (Components.component_within hubLive) every
  change Components.blocks key = {vars key}
  ext s
  constructor
  · intro hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    rw [Components.component_eq hv hubLive (Separator.component_seed key ∅ v) (every v hv), full]
    exact Finset.mem_singleton_self _
  · intro hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact Finset.mem_image.mpr ⟨0,hubLive,full⟩

theorem connectedImage_one_component (f : CNF Nat) :
    Components.blocks (encode (connectedImage f)) = {vars (encode (connectedImage f))} :=
  components_of_hub _ (connectedImage_shape f) (hub_occurs f)
    (fun _ used => ScopePadding.autarkyPad_hub (parameter f) (BinaryLookahead.reduce f) used)

theorem no_shared_pivot (f : CNF Nat) :
    CommonPivot.tryCommon (connectedImage f) = none := by
  let src := BinaryLookahead.reduce f
  let g := connectedImage f
  let cap := ScopePadding.autarkyCap (parameter f)
  let left : Clause Nat := [(0,true),(1,true),(2,true)]
  let right : Clause Nat := [(3,true),(4,true),(5,true)]
  have leftIn : left ∈ src := List.mem_cons_self
  have rightIn : right ∈ src := List.mem_cons_of_mem _ List.mem_cons_self
  have covered (r : Clause Nat) (hr : r ∈ src) :
      ∃ p ∈ g, support p = support (r.relabel (ScopePadding.renamed cap)) :=
    (ScopePadding.autarkyPad_retains (parameter f) src).support_covered _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
  obtain ⟨p,hp,eqp⟩ := covered left leftIn
  obtain ⟨q,hq,eqq⟩ := covered right rightIn
  have apart : Disjoint (support p) (support q) := by
    rw [eqp,eqq]
    apply Finset.disjoint_left.mpr
    intro v hp hq
    simp [left,right,Clause.relabel,support_triple] at hp hq
    unfold ScopePadding.renamed at hp hq
    omega
  have no : CommonPivot.find g = none := by
    cases h : CommonPivot.find g with
    | none => rfl
    | some l =>
      have all := (CommonPivot.common_iff ..).mp (CommonPivot.find_sound h)
      exact (Finset.disjoint_left.mp apart (support_mem.mpr (all p hp))
        (support_mem.mpr (all q hq))).elim
  unfold CommonPivot.tryCommon CommonPivot.tryPivot
  change (if BatchBinary.shape (LocalBinary.start g) then _ else none) = none
  rw [BinaryPairScan.start_ternary g (fun r hr => ((connectedImage_shape f).1 r hr).1)]
  simp [no]

theorem connectedImage_large (f : CNF Nat) : 3 ≤ (connectedImage f).length := by
  have h : 0 < (SupportBlindReduction.reduceThreeSAT f).length := by
    unfold SupportBlindReduction.reduceThreeSAT SupportBlindReduction.native
    split <;> simp [CNF.relabel,DistinctSupportPins.pins_length]
  have length : 3 ≤ (BinaryLookahead.reduce f).length := by
    simp only [BinaryLookahead.reduce,BinaryLookahead.protect,List.length_cons,CNF.relabel,List.length_map]
    omega
  change 3 ≤ (((ScopePadding.pad (ScopePadding.autarkyCap (parameter f)) (BinaryLookahead.reduce f)).map _) ++ _).length
  simp only [ScopePadding.pad,CNF.relabel,List.length_append,List.length_map]
  omega

private theorem bad_phase (f : CNF Nat) (v : Nat) (b : Bool)
    (sat : (BinaryLookahead.pin (connectedImage f) v b).Satisfiable) :
    ¬BoundaryStates.MajorityClosed (fun x => (BinaryLookahead.pin (connectedImage f) v b).eval x = true) :=
  padded_phase_nonclosed (parameter f) sat

def ConnectedRemainingSAT : Set (CNF Nat) := {f |
  Components.blocks (encode f) = {vars (encode f)} ∧ BothSigns f ∧
    AutarkyWidth.NoSmallAutarky f f.length.log2 ∧
    CommonPivot.tryCommon f = none ∧ BinaryLookahead.tryLook f = none ∧ BinaryPairScan.tryGroups f = none ∧
    f ∈ ThreeSAT}

theorem connected_remaining_npHard : NPHard encCNF ConnectedRemainingSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨connectedImage,connectedImage_poly,fun f => ?_⟩
  let g := connectedImage f
  have shape := connectedImage_shape f
  have width : ∀ r ∈ g, r.length ≤ 3 := fun r hr => (shape.1 r hr).1.le
  have test : BinaryLookahead.widthTest g = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  change f ∈ ThreeSAT ↔ Components.blocks (encode g) = {vars (encode g)} ∧ BothSigns g ∧
    AutarkyWidth.NoSmallAutarky g g.length.log2 ∧
    CommonPivot.tryCommon g = none ∧ BinaryLookahead.tryLook g = none ∧
    BinaryPairScan.tryGroups g = none ∧ g ∈ ThreeSAT
  constructor
  · intro yes
    have model := (connectedImage_sat f).mpr yes
    have skip : BinaryLookahead.scan g = none :=
      BinaryLookahead.scan_of_nonclosed_phases model (bad_phase f)
    exact ⟨connectedImage_one_component f,connectedImage_both f,connectedImage_no_small_autarky f,no_shared_pivot f,
      by simp [BinaryLookahead.tryLook,test,skip],
      BinaryPairScan.distinct_falls_through g shape (connectedImage_large f),width,model⟩
  · rintro ⟨_,_,_,_,_,_,_,model⟩
    exact (connectedImage_sat f).mp model

theorem connected_semantic_split_iff (f : CNF Nat) :
    BinaryLookahead.SemanticallySplits (connectedImage f) ↔ f ∉ ThreeSAT := by
  constructor
  · rintro ⟨v,_,closed⟩ yes
    obtain ⟨a,model⟩ := (connectedImage_sat f).mpr yes
    have sat : (BinaryLookahead.pin (connectedImage f) v (a v)).Satisfiable :=
      ⟨a,(BinaryLookahead.pin_eval ..).mpr ⟨rfl,model⟩⟩
    exact bad_phase f v (a v) sat (closed _)
  · intro no
    refine ⟨0,hub_occurs f,fun b a _ _ ha _ _ => ?_⟩
    exact (no ((connectedImage_sat f).mp ⟨a,((BinaryLookahead.pin_eval ..).mp ha).2⟩)).elim

theorem connected_semantic_split_coNPHard :
    coNPHard encCNF {f | Components.blocks (encode f) = {vars (encode f)} ∧
      BothSigns f ∧ AutarkyWidth.NoSmallAutarky f f.length.log2 ∧ BinaryLookahead.SemanticallySplits f} := by
  apply ThreeSAT_npHard.compl.trans
  refine ⟨connectedImage,connectedImage_poly,fun f => ?_⟩
  exact ⟨fun no => ⟨connectedImage_one_component f,connectedImage_both f,connectedImage_no_small_autarky f,
      (connected_semantic_split_iff f).mpr no⟩,
    fun result => (connected_semantic_split_iff f).mp result.2.2.2⟩

end CanonicalResidual.PureSweep

#print axioms CanonicalResidual.PureSweep.connectedImage_one_component
#print axioms CanonicalResidual.PureSweep.connectedImage_no_small_autarky
#print axioms CanonicalResidual.PureSweep.connected_remaining_npHard
#print axioms CanonicalResidual.PureSweep.connected_semantic_split_coNPHard
