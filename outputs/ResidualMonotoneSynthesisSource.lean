import ResidualMonotoneSynthesisRefuting
import ResidualMonotoneSynthesisNumbering

/-! Every exact exterior-positive source encoding induces a model of the
numbered formula supplied to the LRAT checker. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

open Cslib.Logic.PL

variable {aux : Finset Nat} {blocks : Bool → Finset Nat} {k : Nat}

def offer (C : Chart aux blocks k) (f : CNF Nat) (i q : Nat) : Bool :=
  decide (C.name i ∈ sideChoices f aux (blocks (sideOf i)) (C.phase q))

theorem offer_iff {C : Chart aux blocks k} {f : CNF Nat} {i q : Nat} {side : Bool}
    (inSide : i ∈ positions side) : offer C f i q = true ↔
      C.name i ∈ sideChoices f aux (blocks side) (C.phase q) := by
  simp [offer,sideOf_mem inSide]

noncomputable def takeRow (C : Chart aux blocks k) (f : CNF Nat) (r : Row) : Bool :=
  open Classical in
  decide (∃ raw ∈ f, raw ⊆ C.decode r)

theorem takeRow_iff {C : Chart aux blocks k} {f : CNF Nat} {r : Row} :
    takeRow C f r = true ↔ ∃ raw ∈ f, raw ⊆ C.decode r := by
  simp [takeRow]

private theorem candidate_gate {C : Chart aux blocks k} {f : CNF Nat} {side : Bool} {r : Row} {i q : Nat}
    (split : Disjoint (blocks side) aux) (inRows : r ∈ rows k side) (active : r.activeAt q = true)
    (inSide : i ∈ positions side) (excluded : i ∉ r.exterior) (taken : takeRow C f r = true) :
    offer C f i q = false := by
  apply Bool.eq_false_iff.mpr
  intro offered
  obtain ⟨raw,inF,contained⟩ := takeRow_iff.mp taken
  obtain ⟨pub,auxNames,_,_⟩ := rows_iff.mp inRows
  have index (j : Nat × Bool) (used : j ∈ r.interior) : j.1 < k :=
    List.mem_range.mp (auxNames.subset (List.mem_map_of_mem used))
  have rawLocal : isLocalRow aux (blocks side) raw = true := by
    apply isLocalRow_iff.mpr
    intro l used
    rcases List.mem_append.mp (contained used) with exterior | interior
    · obtain ⟨n,found,rfl⟩ := List.mem_map.mp exterior
      exact Or.inr (C.name_mem (pub.subset found))
    · obtain ⟨j,seen,rfl⟩ := List.mem_map.mp interior
      let col : Fin k := ⟨j.1,index j seen⟩
      change (C.decodeInner (col.val,j.2)).1 ∈ aux ∨ _
      rw [C.inner_decode]
      exact Or.inl (C.columns col).property
  have model := (Finset.mem_filter.mp ((offer_iff inSide).mp offered)).2
  obtain ⟨l,seen,on⟩ := (Clause.eval_eq_true_iff ..).mp
    ((CNF.eval_eq_true_iff ..).mp model raw (List.mem_filter.mpr ⟨inF,rawLocal⟩))
  rcases List.mem_append.mp (contained seen) with exterior | interior
  · obtain ⟨j,listed,rfl⟩ := List.mem_map.mp exterior
    have localJ := pub.subset listed
    have outside : C.name j ∉ aux := fun h => Finset.disjoint_left.mp split (C.name_mem localJ) h
    have equal : C.name j = C.name i := by simpa [withPhase,outside] using on
    exact excluded ((C.name_inj localJ inSide equal) ▸ listed)
  · obtain ⟨j,listed,rfl⟩ := List.mem_map.mp interior
    let col : Fin k := ⟨j.1,index j listed⟩
    have off : q.testBit col.val ≠ j.2 :=
      bne_iff_ne.mp (List.all_eq_true.mp active j listed)
    have bad := (C.inner_off q col j.2).mpr off
    rw [C.inner_decode] at bad
    change withPhase aux (C.phase q) _ (C.decodeInner (col.val,j.2)).1 = (C.decodeInner (col.val,j.2)).2 at on
    rw [C.inner_decode] at on
    exact bad (by simpa [withPhase,(C.columns col).property] using on)

theorem table_of_source (C : Chart aux blocks k) {f : CNF Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (size : ∀ s, 4 ≤ (blocks s).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (origin : ∀ s, (C.boundary s 0).val ∈ sideChoices f aux (blocks s) C.origin) :
    ValidTable k (offer C f) (takeRow C f) := by
  classical
  have nonempty (s : Bool) : (blocks s).Nonempty := Finset.card_pos.mp (by have h := size s; omega)
  have separate := boundary_disjoint_aux exact nonempty apart
  constructor
  · intro i inLeft j inRight
    obtain ⟨u,rfl⟩ := position_exists inLeft
    obtain ⟨v,rfl⟩ := position_exists inRight
    let p : Picks blocks := fun s => C.boundary s (if s then v else u)
    obtain ⟨w,accept⟩ := monotone_phase_product_cover positive exact nonempty apart p
    obtain ⟨q,inPhases,hq⟩ := C.phase_onto w
    refine ⟨q,inPhases,(offer_iff (pos_mem false u)).mpr ?_,(offer_iff (pos_mem true v)).mpr ?_⟩
    · simpa only [C.name_pos,hq,p,Bool.false_eq_true,ite_false] using accept false
    · simpa only [C.name_pos,hq,p,ite_true] using accept true
  · apply (offer_iff (pos_mem false (0 : Fin 6))).mpr
    rw [C.name_pos,C.phase_zero]
    exact origin false
  · apply (offer_iff (pos_mem true (0 : Fin 6))).mpr
    rw [C.name_pos,C.phase_zero]
    exact origin true
  · intro side q _ p inside
    obtain ⟨sub,len⟩ := combinations_iff.mp inside
    by_contra none
    have nodup : (p.map C.name).Nodup :=
      (sub.nodup (positions_nodup side)).map_on fun _ a _ b h => C.name_inj (sub.subset a) (sub.subset b) h
    have count : (p.map C.name).toFinset.card = 3 := by rw [List.toFinset_card_of_nodup nodup,List.length_map,len]
    have subChoices : (p.map C.name).toFinset ⊆ sideChoices f aux (blocks side) (C.phase q) := by
      intro v used
      obtain ⟨i,atP,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      apply (offer_iff (sub.subset atP)).mp
      cases h : offer C f i q
      · exact (none ⟨i,atP,h⟩).elim
      · rfl
    have small := sideChoices_card_le_two positive exact size width apart (C.phase q) side
    have large := Finset.card_le_card subChoices
    omega
  · intro side r included q _ active i inSide excluded taken
    exact candidate_gate (separate side) included active inSide excluded taken
  · intro side q _
    obtain ⟨raw,seen,off,_⟩ := local_refuting_row positive exact (C.phase q) side
    obtain ⟨inF,isLocal⟩ := List.mem_filter.mp seen
    have hiddenExists := positive_row_mentions_aux positive exact size inF (width raw inF)
    obtain ⟨r,listed,active,contained⟩ := refuting_candidate C (separate side)
      (isLocalRow_iff.mp isLocal) (positive raw inF) off hiddenExists (width raw inF)
    exact ⟨r,listed,active,takeRow_iff.mpr ⟨raw,inF,contained⟩⟩

theorem checker_sat_of_source {f : CNF Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (sizes : ∀ side, (blocks side).card = 6) (count : aux.card = k)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    ∃ a : Nat → Bool, (checkerFormula k).eval a = true := by
  classical
  let edge (side : Bool) : Fin 6 ≃ ↥(blocks side) := ((blocks side).equivFinOfCardEq (sizes side)).symm
  have nonempty (s : Bool) : (blocks s).Nonempty := Finset.card_pos.mp (by rw [sizes]; decide)
  obtain ⟨origin,pinned⟩ := monotone_phase_product_cover positive exact nonempty apart (fun s => edge s 0)
  let C : Chart aux blocks k := ⟨edge,(aux.equivFinOfCardEq count).symm,origin⟩
  exact checker_sat_of_table (table_of_source C positive exact (fun s => by rw [sizes]; decide) width apart pinned)

theorem five_aux_of_checker_unsat {f : CNF Nat}
    (refuted : (checkerFormula 4).Unsat)
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (sizes : ∀ side, (blocks side).card = 6)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    5 ≤ aux.card := by
  have available : 9 ≤ 2 ^ aux.card := by
    simpa using auxiliary_equal_blocks_lower (k := 3) exact sizes (by decide) width apart
  have prior : 4 ≤ aux.card := by
    by_contra limit
    have short : 2 ^ aux.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_contra limit
  have size : aux.card = 4 := by omega
  obtain ⟨a,allowed⟩ := checker_sat_of_source positive exact sizes size width apart
  simp [refuted a] at allowed

theorem five_aux_of_lrat_check {f : CNF Nat}
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (verified : Std.Tactic.BVDecide.LRAT.check proof (checkerFormula 4) = true)
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (sizes : ∀ side, (blocks side).card = 6)
    (width : ∀ r ∈ f, r.length ≤ 3) (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    5 ≤ aux.card :=
  five_aux_of_checker_unsat (Std.Tactic.BVDecide.LRAT.check_sound _ _ verified) positive exact sizes width apart

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.checker_sat_of_source
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.five_aux_of_lrat_check
