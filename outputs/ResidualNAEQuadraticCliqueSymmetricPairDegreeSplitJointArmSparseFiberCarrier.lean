import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamples

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

-- Only states on a reachable path to the queried field need to be retained.
def RelevantCountKeys (keys : List Int) : Charges → Int → Prop
  | [],q => q=0 → q∈keys
  | d::bs,q => q∈fieldValues ((d::bs).map Prod.snd) →
      q∈keys ∧ RelevantCountKeys keys bs q ∧ RelevantCountKeys keys bs (q-d.2) ∧
        RelevantCountKeys keys bs (q+d.2)

theorem fiber_count_unreachable (keys : List Int) (cs : SpinConditions) (bs : Charges)
    (q : Int) (away : q∉fieldValues (bs.map Prod.snd)) :
    fiberCountLookup (fiberCountRun keys cs bs) q=0 := by
  induction bs generalizing q with
  | nil =>
    have ne : q≠0 := by simpa [fieldValues] using away
    rw [fiberCountRun,fiberCountStart,fiber_count_lookup_table]
    simp [ne]
  | cons d bs ih =>
    have no (z : Int) (eq : q=z ∨ q=z+d.2 ∨ q=z-d.2) : z∉fieldValues (bs.map Prod.snd) := by
      intro h
      exact away ((extend_values_mem d.2 _ q).mpr ⟨z,h,eq⟩)
    rw [fiberCountRun,fiberCountUpdate,fiber_count_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem,ih q (no q (Or.inl rfl)),
        ih (q-d.2) (no _ (Or.inr (Or.inl (by omega)))),
        ih (q+d.2) (no _ (Or.inr (Or.inr (by omega))))]
      simp only [countBranch]
      split <;> split <;> split <;> omega
    · simp [mem]

theorem fiber_count_relevant_exact (keys : List Int) (cs : SpinConditions) (bs : Charges)
    (unique : (bs.map Prod.fst).Nodup) (q : Int) (cover : RelevantCountKeys keys bs q) :
    fiberCountLookup (fiberCountRun keys cs bs) q=exactFiberCount bs cs q := by
  by_cases reach : q∈fieldValues (bs.map Prod.snd)
  · induction bs generalizing q with
    | nil =>
      have eq : q=0 := by simpa [fieldValues] using reach
      subst q
      have h := cover rfl
      simp [fiberCountRun,fiberCountStart,fiber_count_lookup_table,h,exactFiberCount,selectedFiberSpins,
        labeledSpins,localSpinConditions,fieldRows]
    | cons d bs ih =>
      have nd := List.nodup_cons.mp unique
      obtain ⟨mem,c0,c1,c2⟩ := cover reach
      have eq (z : Int) (c : RelevantCountKeys keys bs z) :
          fiberCountLookup (fiberCountRun keys cs bs) z=exactFiberCount bs cs z := by
        by_cases r : z∈fieldValues (bs.map Prod.snd)
        · exact ih nd.2 z c r
        · rw [fiber_count_unreachable keys cs bs z r,exact_fiber_count_empty r]
      rw [fiberCountRun,fiberCountUpdate,fiber_count_lookup_table,ite_eq_left mem,
        eq _ c0,eq _ c1,eq _ c2,exact_fiber_count_cons d bs cs q nd.1]
  · rw [fiber_count_unreachable keys cs bs q reach,exact_fiber_count_empty reach]

-- Packed scalar keys are shared by each sparse cell across all suffixes.
def sparsePack (radix : Int) (p : JointPoint) : Int := radix*p.1+p.2

def sparsePackedRows (radix : Int) (rows : GridRows) : Charges :=
  rows.map fun d => (d.1,sparsePack radix d.2)

def sparseCellKeys (radix : Int) (row : Int×FiberSamples) : List Int :=
  (row.2.getD []).map fun z=>sparsePack radix (row.1,z)

def sparseLayerKeys (cap : Nat) (keys : List Int) (radix : Int) (vs : List JointPoint) : List Int :=
  (fiberSampleRun cap keys vs).flatMap (sparseCellKeys radix)

def sparseCarrierKeys (cap : Nat) (keys : List Int) (radix : Int) : List JointPoint → List Int
  | [] => sparseLayerKeys cap keys radix []
  | v::vs => sparseLayerKeys cap keys radix (v::vs)++sparseCarrierKeys cap keys radix vs

theorem sparse_carrier_tail {cap : Nat} {keys : List Int} {radix : Int} {v : JointPoint}
    {vs : List JointPoint} :
    ∀ p∈sparseCarrierKeys cap keys radix vs,p∈sparseCarrierKeys cap keys radix (v::vs) := by
  intro p h
  exact List.mem_append.mpr (Or.inr h)

theorem sparse_layer_mem {cap : Nat} {keys : List Int} {radix : Int} {vs : List JointPoint}
    {q z : Int} {xs : List Int} (mem : q∈keys)
    (hit : fiberSampleLookup (fiberSampleRun cap keys vs) q=some xs) (zm : z∈xs) :
    sparsePack radix (q,z)∈sparseLayerKeys cap keys radix vs := by
  have table : ∃ f, fiberSampleRun cap keys vs=fiberSampleTable keys f := by
    cases vs <;> exact ⟨_,rfl⟩
  obtain ⟨f,eq⟩ := table
  rw [eq,fiber_sample_lookup_table,ite_eq_left mem] at hit
  unfold sparseLayerKeys
  rw [eq]
  apply List.mem_flatMap.mpr
  refine ⟨(q,f q),List.mem_map_of_mem mem,?_⟩
  exact List.mem_map.mpr ⟨z,by simp [hit,zm],rfl⟩

theorem sparse_carrier_mem {cap : Nat} {keys : List Int} {radix : Int} {vs : List JointPoint}
    {q z : Int} {xs : List Int} (mem : q∈keys)
    (hit : fiberSampleLookup (fiberSampleRun cap keys vs) q=some xs) (zm : z∈xs) :
    sparsePack radix (q,z)∈sparseCarrierKeys cap keys radix vs := by
  have h := sparse_layer_mem (radix:=radix) mem hit zm
  cases vs with
  | nil => exact h
  | cons v vs => exact List.mem_append.mpr (Or.inl h)

theorem sparse_predecessors {cap : Nat} {keys : List Int} {v : JointPoint} {vs : List JointPoint}
    {q : Int} {xs : List Int} (within : q∈keys)
    (hit : fiberSampleLookup (fiberSampleRun cap keys (v::vs)) q=some xs) :
    (∃ a,fiberSampleLookup (fiberSampleRun cap keys vs) q=some a) ∧
    (∃ b,fiberSampleLookup (fiberSampleRun cap keys vs) (q-v.1)=some b) ∧
    (∃ c,fiberSampleLookup (fiberSampleRun cap keys vs) (q+v.1)=some c) := by
  rw [fiberSampleRun,fiberSampleUpdate,fiber_sample_lookup_table,ite_eq_left within] at hit
  cases ha : fiberSampleLookup (fiberSampleRun cap keys vs) q with
  | none => simp [mergeFiberSamples,ha] at hit
  | some a =>
    cases hb : fiberSampleLookup (fiberSampleRun cap keys vs) (q-v.1) with
    | none => simp [mergeFiberSamples,shiftFiberSamples,ha,hb] at hit
    | some b =>
      cases hc : fiberSampleLookup (fiberSampleRun cap keys vs) (q+v.1) with
      | none => simp [mergeFiberSamples,shiftFiberSamples,ha,hb,hc] at hit
      | some c => exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩

theorem sparse_packed_field (radix : Int) (rows : GridRows) (s : Nat→Int) :
    fieldRows (sparsePackedRows radix rows) s=
      sparsePack radix (fieldRows (gridCoarse rows) s,fieldRows (gridFine rows) s) := by
  induction rows with
  | nil => simp [sparsePackedRows,sparsePack,gridCoarse,gridFine,fieldRows]
  | cons d rows ih =>
    change sparsePack radix d.2*s d.1+fieldRows (sparsePackedRows radix rows) s=
      sparsePack radix (d.2.1*s d.1+fieldRows (gridCoarse rows) s,
        d.2.2*s d.1+fieldRows (gridFine rows) s)
    rw [ih]
    unfold sparsePack
    ring

theorem sparse_packed_labels (radix : Int) (rows : GridRows) :
    (sparsePackedRows radix rows).map Prod.fst=(gridCoarse rows).map Prod.fst := by
  simp [sparsePackedRows,gridCoarse,List.map_map,Function.comp_def]

theorem sparse_pack_injective {radix q z q' z' : Int}
    (width : (z-z').natAbs < radix.natAbs)
    (eq : sparsePack radix (q,z)=sparsePack radix (q',z')) : q=q' ∧ z=z' := by
  have h : radix*(q-q')=z'-z := by unfold sparsePack at eq; linarith
  have a := congrArg Int.natAbs h
  rw [Int.natAbs_mul,show (z'-z).natAbs=(z-z').natAbs by rw [← Int.natAbs_neg]; congr 1; ring] at a
  have qr : q=q' := by
    by_contra ne
    have nz : 1≤(q-q').natAbs := by omega
    have ge := Nat.mul_le_mul_left radix.natAbs nz
    omega
  exact ⟨qr,by subst q'; simp [sparsePack] at eq; exact eq⟩

theorem sparse_packed_values (radix : Int) (vs : List JointPoint) (a : Int) :
    a∈fieldValues (vs.map (sparsePack radix))↔
      ∃ q z,pointScore vs q z ∧ a=sparsePack radix (q,z) := by
  induction vs generalizing a with
  | nil =>
    simp [fieldValues,pointScore,jointPoints,sparsePack]
  | cons v vs ih =>
    constructor
    · intro h
      obtain ⟨b,bm,eq⟩ := (extend_values_mem (sparsePack radix v) _ _).mp h
      obtain ⟨q,z,reach,read⟩ := (ih b).mp bm
      rcases eq with eq | eq | eq
      · exact ⟨q,z,(point_score_cons v vs q z).mpr (Or.inl reach),eq.trans read⟩
      · refine ⟨q+v.1,z+v.2,(point_score_cons v vs _ _).mpr (Or.inr (Or.inl ?_)),?_⟩
        · simpa using reach
        · rw [eq,read]; unfold sparsePack; ring
      · refine ⟨q-v.1,z-v.2,(point_score_cons v vs _ _).mpr (Or.inr (Or.inr ?_)),?_⟩
        · simpa using reach
        · rw [eq,read]; unfold sparsePack; ring
    · rintro ⟨q,z,h,rfl⟩
      rcases (point_score_cons v vs q z).mp h with a | a | a
      · exact (extend_values_mem _ _ _).mpr ⟨_,(ih _).mpr ⟨q,z,a,rfl⟩,Or.inl rfl⟩
      · refine (extend_values_mem _ _ _).mpr ⟨_,(ih _).mpr ⟨q-v.1,z-v.2,a,rfl⟩,Or.inr (Or.inl ?_)⟩
        unfold sparsePack
        ring
      · refine (extend_values_mem _ _ _).mpr ⟨_,(ih _).mpr ⟨q+v.1,z+v.2,a,rfl⟩,Or.inr (Or.inr ?_)⟩
        unfold sparsePack
        ring

def sparseRadix (r : Nat) : Int := (2*r+1:Nat)

theorem sparse_packed_reachable {r : Nat} {vs : List JointPoint} {q z : Int}
    (limit : z.natAbs+jointRadius vs≤2*r)
    (reach : sparsePack (sparseRadix r) (q,z)∈fieldValues (vs.map (sparsePack (sparseRadix r)))) :
    pointScore vs q z := by
  obtain ⟨q',z',h,eq⟩ := (sparse_packed_values _ _ _).mp reach
  have rz := (joint_point_radius vs h).2
  have dist := Int.natAbs_add_le z (-z')
  rw [Int.natAbs_neg,← sub_eq_add_neg] at dist
  have width : (z-z').natAbs < (sparseRadix r).natAbs := by
    simp [sparseRadix]
    omega
  obtain ⟨rfl,rfl⟩ := sparse_pack_injective width eq
  exact h

theorem sparse_packed_rows_values (a : Int) (rows : GridRows) :
    (sparsePackedRows a rows).map Prod.snd=(gridFiberVectors rows).map (sparsePack a) := by
  simp [sparsePackedRows,gridFiberVectors,List.map_map,Function.comp_def]

theorem sparse_count_cover {cap r : Nat} {keys carrier : List Int} {rows : GridRows}
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (includes : ∀ a∈sparseCarrierKeys cap keys (sparseRadix r) (gridFiberVectors rows),a∈carrier)
    (q z : Int) (xs : List Int)
    (hit : fiberSampleLookup (fiberSampleRun cap keys (gridFiberVectors rows)) q=some xs)
    (limit : z.natAbs+jointRadius (gridFiberVectors rows)≤2*r) :
    RelevantCountKeys carrier (sparsePackedRows (sparseRadix r) rows) (sparsePack (sparseRadix r) (q,z)) := by
  induction rows generalizing q z xs with
  | nil =>
    intro eq
    have reach : sparsePack (sparseRadix r) (q,z)∈fieldValues ((gridFiberVectors ([]:GridRows)).map (sparsePack (sparseRadix r))) := by
      simpa [gridFiberVectors,fieldValues] using eq
    have joint := sparse_packed_reachable limit reach
    have mem := cover q (point_score_key _ joint)
    have sm := fiber_sample_run_exact cap keys (gridFiberVectors ([]:GridRows)) cover q
    rw [hit] at sm
    exact includes _ (sparse_carrier_mem mem hit ((sm.2.2 z).mpr joint))
  | cons d rows ih =>
    let a := sparseRadix r
    intro reach
    change sparsePack a (q,z)∈fieldValues ((sparsePackedRows a (d::rows)).map Prod.snd) at reach
    rw [sparse_packed_rows_values] at reach
    have joint := sparse_packed_reachable limit reach
    have mem := cover q (point_score_key _ joint)
    have sm := fiber_sample_run_exact cap keys (gridFiberVectors (d::rows)) cover q
    rw [hit] at sm
    have present := includes _ (sparse_carrier_mem mem hit ((sm.2.2 z).mpr joint))
    have sub : ∀ t∈fieldValues ((gridFiberVectors rows).map Prod.fst),t∈keys := by
      intro t h
      exact cover t ((extend_values_mem d.2.1 _ t).mpr ⟨t,h,Or.inl rfl⟩)
    have incl : ∀ p∈sparseCarrierKeys cap keys a (gridFiberVectors rows),p∈carrier := by
      intro p hp
      exact includes p (sparse_carrier_tail p hp)
    obtain ⟨⟨a0,h0⟩,⟨a1,h1⟩,⟨a2,h2⟩⟩ := sparse_predecessors mem hit
    have rad : jointRadius (gridFiberVectors (d::rows))=
        max d.2.1.natAbs d.2.2.natAbs+jointRadius (gridFiberVectors rows) := rfl
    have small := Int.natAbs_add_le z (-d.2.2)
    rw [Int.natAbs_neg,← sub_eq_add_neg] at small
    have large := Int.natAbs_add_le z d.2.2
    have l0 := ih sub incl q z a0 h0 (by omega)
    have l1 := ih sub incl (q-d.2.1) (z-d.2.2) a1 h1 (by omega)
    have l2 := ih sub incl (q+d.2.1) (z+d.2.2) a2 h2 (by omega)
    have minus : sparsePack a (q,z)-sparsePack a d.2=sparsePack a (q-d.2.1,z-d.2.2) := by
      unfold sparsePack; ring
    have plus : sparsePack a (q,z)+sparsePack a d.2=sparsePack a (q+d.2.1,z+d.2.2) := by
      unfold sparsePack; ring
    exact ⟨present,l0,minus.symm ▸ l1,plus.symm ▸ l2⟩

#print axioms fiber_count_relevant_exact
#print axioms sparse_predecessors
#print axioms sparse_pack_injective
#print axioms sparse_count_cover

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

