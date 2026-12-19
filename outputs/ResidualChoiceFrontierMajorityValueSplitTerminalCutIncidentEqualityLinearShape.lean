import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearExpansion

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple)

private theorem gadget_bounds : ∀ r ∈ gadgetRows, ∀ k ∈ Names r, k ≤ 6 := by
  decide +kernel

private theorem renamed_names (g : Nat → Nat) (r : Triple) :
    Names (Pivot.rename g r) = (Names r).map g := rfl

private theorem copy_preimage {r a : Triple} {j p : Nat} (aIn : a ∈ gadgetRows)
    (pIn : p ∈ Names (Pivot.rename (wireName r j) a)) :
    ∃ k ∈ Names a, k ≤ 6 ∧ wireName r j k = p := by
  obtain ⟨k,used,eq⟩ := List.mem_map.mp (renamed_names _ _ ▸ pIn)
  exact ⟨k,used,gadget_bounds a aIn k used,eq⟩

private theorem lift_preimage {r : Triple} {p : Nat} (pIn : p ∈ Names (lifted r)) :
    ∃ j < 3, wireName r j 1 = p := by
  simp only [lifted,Names,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at pIn
  rcases pIn with e | e | e
  · exact ⟨0,by decide,e.symm⟩
  · exact ⟨1,by decide,e.symm⟩
  · exact ⟨2,by decide,e.symm⟩

private theorem lift_distinct (r : Triple) : (Names (lifted r)).Nodup := by
  have apart (j h : Nat) (different : j ≠ h) : wireName r j 1 ≠ wireName r h 1 :=
    fun same => different (private_same (by decide) (by decide) (by decide) same).2.2.1
  simp [lifted,Names,Pivot.rowNames,List.nodup_cons,apart 0 1 (by decide),
    apart 0 2 (by decide),apart 1 2 (by decide)]

private theorem copy_distinct (r : Triple) (j : Nat) {a : Triple} (used : a ∈ gadgetRows) :
    (Names (Pivot.rename (wireName r j) a)).Nodup := by
  rw [renamed_names]
  apply (List.nodup_map_iff_inj_on (gadget_linear.1 a used)).mpr
  intro k hk l hl same
  exact name_inj_on r j (gadget_bounds a used k hk) (gadget_bounds a used l hl) same

private theorem lift_lift {r s : Triple} {p : Nat}
    (left : p ∈ Names (lifted r)) (right : p ∈ Names (lifted s)) : lifted r = lifted s := by
  obtain ⟨j,_,same⟩ := lift_preimage left
  obtain ⟨h,_,same'⟩ := lift_preimage right
  exact congrArg lifted (private_same (by decide) (by decide) (by decide) (same.trans same'.symm)).2.1

private theorem lift_copy {r s a : Triple} {j p t : Nat} (aIn : a ∈ gadgetRows) (apart : p ≠ t)
    (pLift : p ∈ Names (lifted r)) (tLift : t ∈ Names (lifted r))
    (pCopy : p ∈ Names (Pivot.rename (wireName s j) a))
    (tCopy : t ∈ Names (Pivot.rename (wireName s j) a)) : False := by
  obtain ⟨i,_,pAt⟩ := lift_preimage pLift
  obtain ⟨h,_,tAt⟩ := lift_preimage tLift
  obtain ⟨k,_,kb,pFrom⟩ := copy_preimage aIn pCopy
  obtain ⟨l,_,lb,tFrom⟩ := copy_preimage aIn tCopy
  have iIs : i = j := (private_same (by decide) (by decide) kb (pAt.trans pFrom.symm)).2.2.1
  have hIs : h = j := (private_same (by decide) (by decide) lb (tAt.trans tFrom.symm)).2.2.1
  subst i
  subst h
  exact apart (pAt.symm.trans tAt)

private theorem copy_copy {r s a b : Triple} {j h p t : Nat}
    (aIn : a ∈ gadgetRows) (bIn : b ∈ gadgetRows) (apart : p ≠ t)
    (pA : p ∈ Names (Pivot.rename (wireName r j) a))
    (tA : t ∈ Names (Pivot.rename (wireName r j) a))
    (pB : p ∈ Names (Pivot.rename (wireName s h) b))
    (tB : t ∈ Names (Pivot.rename (wireName s h) b)) :
    Pivot.rename (wireName r j) a = Pivot.rename (wireName s h) b := by
  obtain ⟨k,kIn,kb,kEq⟩ := copy_preimage aIn pA
  obtain ⟨l,lIn,lb,lEq⟩ := copy_preimage aIn tA
  obtain ⟨u,uIn,ub,uEq⟩ := copy_preimage bIn pB
  obtain ⟨v,vIn,vb,vEq⟩ := copy_preimage bIn tB
  have different : k ≠ l := fun same =>
    apart (kEq.symm.trans ((congrArg (wireName r j) same).trans lEq))
  have blocks : r = s ∧ j = h := by
    by_cases kActive : k = 0
    · have lActive : l ≠ 0 := fun zero => different (kActive.trans zero.symm)
      have same := private_same lActive lb vb (lEq.trans vEq.symm)
      exact ⟨same.2.1,same.2.2.1⟩
    · have same := private_same kActive kb ub (kEq.trans uEq.symm)
      exact ⟨same.2.1,same.2.2.1⟩
  rcases blocks with ⟨rfl,rfl⟩
  have kIs := name_inj_on _ _ kb ub (kEq.trans uEq.symm)
  have lIs := name_inj_on _ _ lb vb (lEq.trans vEq.symm)
  have ku : k ∈ Names b := kIs.symm ▸ uIn
  have lv : l ∈ Names b := lIs.symm ▸ vIn
  have same := gadget_linear.2 a aIn b bIn k kIn l lIn different ku lv
  exact congrArg (Pivot.rename (wireName r j)) same

theorem expanded_linear (f : Form) : Linear (expanded f) := by
  constructor
  · intro r used
    obtain ⟨s,_,hit⟩ := List.mem_flatMap.mp used
    rcases mem_block.mp hit with rfl | ⟨j,_,a,aIn,rfl⟩
    · exact lift_distinct _
    · exact copy_distinct _ _ aIn
  · intro r used s also p pR t tR apart pS tS
    obtain ⟨origR,_,hitR⟩ := List.mem_flatMap.mp used
    obtain ⟨origS,_,hitS⟩ := List.mem_flatMap.mp also
    rcases mem_block.mp hitR with rfl | ⟨j,_,a,aIn,rfl⟩ <;>
      rcases mem_block.mp hitS with rfl | ⟨h,_,b,bIn,rfl⟩
    · exact lift_lift pR pS
    · exact (lift_copy bIn apart pR tR pS tS).elim
    · exact (lift_copy aIn apart pS tS pR tR).elim
    · exact copy_copy aIn bIn apart pR tR pS tS

theorem lift_excludes_master {r : Triple} {x : Nat} : master x ∉ Names (lifted r) := by
  intro used
  obtain ⟨j,_,same⟩ := lift_preimage used
  exact private_ne_master _ _ (by decide) _ same

theorem expanded_at_most_one_master {f : Form} {r : Triple} (used : r ∈ expanded f)
    {x y : Nat} (xIn : master x ∈ Names r) (yIn : master y ∈ Names r) : x = y := by
  obtain ⟨s,_,hit⟩ := List.mem_flatMap.mp used
  rcases mem_block.mp hit with rfl | ⟨j,_,a,aIn,rfl⟩
  · exact (lift_excludes_master xIn).elim
  · obtain ⟨k,_,_,kEq⟩ := copy_preimage aIn xIn
    obtain ⟨l,_,_,lEq⟩ := copy_preimage aIn yIn
    have kZero : k = 0 := by_contra fun p => private_ne_master s j p x kEq
    have lZero : l = 0 := by_contra fun p => private_ne_master s j p y lEq
    rw [kZero] at kEq
    rw [lZero] at lEq
    exact master_injective (kEq.symm.trans lEq)

theorem transform_is_fixed (q : Query) : Static.Ground.run (transform q) = transform q :=
  static_eq_of_linear (expanded_linear q.1)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
