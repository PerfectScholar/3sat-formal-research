import ThreeGroupsOneException

/-! Restrict the old binary-summary replay to the literals that its callers
actually read. This is a proof of equality of two replays, not a new rule. -/
namespace CanonicalResidual.Coverage.ThreeGroupsOneException

open Cslib.Logic.PL Cslib.Complexity SemanticSupport ProjectionWidth
open BinaryAffine (Lit blocked binaryCore boundary summary)

def pendingRows (f : Formula) : Formula := ChoicePath.remaining f

def compactTable (f : Formula) : Formula :=
  summary (binaryCore f) (((pendingRows f).flatten.map Unate.flip).dedup)

private theorem compact_blocked {f : Formula} {pins : List Lit}
    (old : pins ⊆ (pendingRows f).flatten) : blocked (table f) pins = blocked (compactTable f) pins := by
  have near : ∀ l ∈ pins, Unate.flip l ∈ boundary f := by
    intro l hl
    obtain ⟨r,hr,lr⟩ := List.mem_flatten.mp (old hl)
    have present : r ∈ f := (List.mem_filter.mp hr).1
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,present,l.2,lr⟩))
  have compactNear : ∀ l ∈ pins, Unate.flip l ∈ ((pendingRows f).flatten.map Unate.flip).dedup :=
    fun _ h => List.mem_dedup.mpr (List.mem_map_of_mem (old h))
  change blocked (summary (binaryCore f) (boundary f)) pins = _
  apply Bool.eq_iff_iff.mpr
  exact (BinaryAffine.summary_blocks_iff (BinaryAffine.binaryCore_width f) near).trans
    (BinaryAffine.summary_blocks_iff (BinaryAffine.binaryCore_width f) compactNear).symm

def compactRows (f : Formula) := PinnedChoices.trim (compactTable f) [] (pendingRows f)

theorem liveRows_compact (f : Formula) : liveRows f = compactRows f := by
  unfold liveRows compactRows PinnedChoices.trim
  change List.map _ (pendingRows f) = List.map _ (pendingRows f)
  apply List.map_congr_left
  intro row seen
  apply List.filter_congr
  intro l used
  change (!blocked (table f) [l]) = (!blocked (compactTable f) [l])
  rw [compact_blocked (by simpa [List.subset_def] using List.mem_flatten.mpr ⟨row,seen,used⟩)]

private theorem option_in_pending {f : Formula} {x : ChoicePair.Choice}
    (h : x ∈ ChoicePair.options (compactRows f).zipIdx) : x.2 ∈ (pendingRows f).flatten := by
  obtain ⟨d,hd,atChoice⟩ := List.mem_flatMap.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp atChoice
  have seen := List.mem_map_of_mem (f := Prod.fst) hd
  rw [List.zipIdx_map_fst] at seen
  obtain ⟨row,hr,eq⟩ := List.mem_map.mp seen
  rw [← eq] at hl
  exact List.mem_flatten.mpr ⟨row,hr,(List.mem_filter.mp hl).1⟩

private theorem exception_lists_congr (a b : Formula) (xs : List ChoicePair.Choice)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, ChoicePath.compatible a x.2 y.2 = ChoicePath.compatible b x.2 y.2) :
    ChoiceRelaxation.exceptions a (ChoiceMatching.tags a xs) =
      ChoiceRelaxation.exceptions b (ChoiceMatching.tags b xs) := by
  have conflict (x y : ChoicePair.Choice) (hx : x ∈ xs) (hy : y ∈ xs) :
      ChoiceMatching.conflict a x y = ChoiceMatching.conflict b x y := by
    unfold ChoiceMatching.conflict
    rw [same x hx y hy]
  have tags : ChoiceMatching.tags a xs = ChoiceMatching.tags b xs := by
    apply List.map_congr_left
    intro x hx
    congr 1
    unfold ChoiceMatching.label
    congr 1
    apply List.find?_congr
    intro y hy
    unfold ChoiceMatching.near
    rw [conflict x y hx hy]
    congr 1
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    constructor <;> rintro ⟨m,hm,hit⟩ <;> refine ⟨m,hm,?_⟩
    · simpa only [conflict x m hx hm,conflict m y hm hy] using hit
    · simpa only [conflict x m hx hm,conflict m y hm hy] using hit
  rw [tags]
  unfold ChoiceRelaxation.exceptions
  congr 1
  apply List.flatMap_congr
  intro x hx
  congr 1
  apply List.filter_congr
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  simp only [ChoiceRelaxation.mismatch,ChoiceMatching.checkPair,same p hp q hq]

def compactExceptionCount (f : Formula) : Nat :=
  let t := compactTable f
  let opts := ChoicePair.options (PinnedChoices.trim t [] (pendingRows f)).zipIdx
  (ChoiceRelaxation.exceptions t (ChoiceMatching.tags t opts)).length

theorem full_list_eq_compact (f : Formula) :
    ChoiceRelaxation.exceptions (table f) (ChoiceMatching.tags (table f) (pool f)) =
      ChoiceRelaxation.exceptions (compactTable f)
        (ChoiceMatching.tags (compactTable f) (ChoicePair.options (compactRows f).zipIdx)) := by
  rw [pool,liveRows_compact]
  apply exception_lists_congr
  intro x hx y hy
  unfold ChoicePath.compatible
  have inside : [x.2,y.2] ⊆ (pendingRows f).flatten := by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h | h
    · exact h.symm ▸ option_in_pending hx
    · exact h.symm ▸ option_in_pending hy
  rw [compact_blocked inside]

theorem single_implies_compact_count {f : Formula} (h : WholeTableSingle f) :
    compactExceptionCount f = 1 := by
  obtain ⟨e,one,_⟩ := h
  rw [full_list_eq_compact] at one
  exact congrArg List.length one

/-- For a Horn binary background the two existing deciders certify exactly
the same local summary. This avoids replaying a global SCC computation for
every ground comparison in the small certificate. -/
private def cachedHorn (f : Formula) : Bool :=
  let forced := HornSAT.forced f (f.numVars + 1)
  f.all (fun c => decide ((c.filter Prod.snd).length ≤ 1)) && f.eval forced.contains

private theorem cachedHorn_eq (f : Formula) : cachedHorn f = HornSAT.solve f := rfl

def hornTable (f : Formula) : Formula :=
  (ConsequenceClosure.shortWords ((pendingRows f).flatten.map Unate.flip).dedup 2).filter
    (fun r => !cachedHorn (binaryCore f ++ AffineCertificate.assumptions r))

theorem compact_eq_horn {f : Formula} (horn : (binaryCore f).IsHorn) : compactTable f = hornTable f := by
  unfold compactTable summary hornTable
  apply List.filter_congr
  intro r _
  have gate : (binaryCore f).all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (BinaryAffine.binaryCore_width f r hr))
  have width : ∀ q ∈ binaryCore f ++ AffineCertificate.assumptions r, q.length ≤ 2 := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact BinaryAffine.binaryCore_width f q h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp
  have hornAll : (binaryCore f ++ AffineCertificate.assumptions r).IsHorn := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact horn q h
    · obtain ⟨lit,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨x,b⟩ := lit
      cases b <;> simp [Clause.IsHorn]
  simp only [JointPivot.implies,gate,ite_true,List.all_cons,List.all_nil,Bool.and_true,cachedHorn_eq]
  apply congrArg (! ·)
  apply Bool.eq_iff_iff.mpr
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width,
    HornSAT.solve_eq_true_iff,and_iff_right hornAll]

def hornExceptionCount (f : Formula) : Nat :=
  let t := hornTable f
  let opts := ChoicePair.options (PinnedChoices.trim t [] (pendingRows f)).zipIdx
  (ChoiceRelaxation.exceptions t (ChoiceMatching.tags t opts)).length

def hornAudit (f : Formula) : Bool :=
  (binaryCore f).all (fun c => decide ((c.filter Prod.snd).length ≤ 1)) && hornExceptionCount f != 1

theorem hornAudit_excludes {f : Formula} (h : hornAudit f = true) : ¬ WholeTableSingle f := by
  simp only [hornAudit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  intro single
  have one := single_implies_compact_count single
  unfold compactExceptionCount at one
  rw [compact_eq_horn h.1] at one
  exact h.2 one

end CanonicalResidual.Coverage.ThreeGroupsOneException

#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.full_list_eq_compact
