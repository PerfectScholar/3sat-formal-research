import ResidualChoiceFrontierRowProjection

/-! Test a Cartesian split by counts of represented rows, without generating the product. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection

def columns (t : Table) : List Nat := t.1.dedup
def left (t : Table) (s : List Nat) : List Nat := (columns t).filter s.contains
def right (t : Table) (s : List Nat) : List Nat := (columns t).filter fun v => !s.contains v

theorem mem_left {t : Table} {s : List Nat} {v : Nat} : v ∈ left t s ↔ v ∈ t.1 ∧ v ∈ s := by
  simp [left,columns]

theorem mem_right {t : Table} {s : List Nat} {v : Nat} : v ∈ right t s ↔ v ∈ t.1 ∧ v ∉ s := by
  simp [right,columns]

def mix (s : List Nat) (a b : Assignment) : Assignment := fun v => if s.contains v then a v else b v

def Rectangle (t : Table) (s : List Nat) : Prop :=
  ∀ a b,eval t a = true → eval t b = true → eval t (mix s a b) = true

def paired (t : Table) (s : List Nat) (w : Word) : Word × Word :=
  (draw t.1 w (left t s),draw t.1 w (right t s))

def productCheck (t : Table) (s : List Nat) : Bool :=
  (rows t).length == (project t (left t s)).2.length * (project t (right t s)).2.length

private theorem pair_inj {t : Table} {s : List Nat} {w z : Word} (hw : w ∈ rows t)
    (hz : z ∈ rows t) (same : paired t s w = paired t s z) : w = z := by
  have l := List.map_inj_left.mp (congrArg Prod.fst same)
  have r := List.map_inj_left.mp (congrArg Prod.snd same)
  refine (mem_rows.mp hw).2.symm.trans ((List.map_congr_left ?_).trans (mem_rows.mp hz).2)
  intro v hv
  by_cases found : v ∈ s
  · exact l v (mem_left.mpr ⟨hv,found⟩)
  · exact r v (mem_right.mpr ⟨hv,found⟩)

open Finset

private def imagePairs (t : Table) (s : List Nat) := (rows t).toFinset.image (paired t s)
private def allPairs (t : Table) (s : List Nat) :=
  (project t (left t s)).2.toFinset ×ˢ (project t (right t s)).2.toFinset

private theorem image_subset (t : Table) (s : List Nat) : imagePairs t s ⊆ allPairs t s := by
  intro pair hp
  obtain ⟨w,used,rfl⟩ := mem_image.mp hp
  have stored := List.mem_toFinset.mp used
  apply mem_product.mpr
  exact ⟨List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem stored)),
    List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem stored))⟩

private theorem image_count (t : Table) (s : List Nat) : (imagePairs t s).card = (rows t).length := by
  rw [imagePairs,card_image_of_injOn]
  · exact List.toFinset_card_of_nodup (show (rows t).Nodup from List.nodup_dedup _)
  · intro w hw z hz same
    exact pair_inj (List.mem_toFinset.mp hw) (List.mem_toFinset.mp hz) same

private theorem all_count (t : Table) (s : List Nat) :
    (allPairs t s).card = (project t (left t s)).2.length * (project t (right t s)).2.length := by
  have dl : (project t (left t s)).2.Nodup := List.nodup_dedup _
  have dr : (project t (right t s)).2.Nodup := List.nodup_dedup _
  rw [allPairs,card_product,List.toFinset_card_of_nodup dl,List.toFinset_card_of_nodup dr]

private theorem product_iff_image (t : Table) (s : List Nat) :
    productCheck t s = true ↔ imagePairs t s = allPairs t s := by
  rw [productCheck,beq_iff_eq,← image_count t s,← all_count t s]
  exact ⟨fun eq => eq_of_subset_of_card_le (image_subset t s) eq.ge,congrArg card⟩

private theorem paired_assignment (t : Table) (s : List Nat) (a : Assignment) :
    paired t s (t.1.map a) = ((left t s).map a,(right t s).map a) := by
  exact Prod.ext (List.map_congr_left fun _ h => read_map (mem_left.mp h).1)
    (List.map_congr_left fun _ h => read_map (mem_right.mp h).1)

theorem productCheck_iff {t : Table} {s : List Nat} :
    productCheck t s = true ↔ Rectangle t s := by
  rw [product_iff_image]
  constructor
  · intro split a b first second
    have inLeft : (left t s).map a ∈ (project t (left t s)).2 :=
      List.contains_iff_mem.mp ((project_exact (fun _ h => (mem_left.mp h).1) a).mpr
        ⟨a,fun _ _ => rfl,first⟩)
    have inRight : (right t s).map b ∈ (project t (right t s)).2 :=
      List.contains_iff_mem.mp ((project_exact (fun _ h => (mem_right.mp h).1) b).mpr
        ⟨b,fun _ _ => rfl,second⟩)
    have found : ((left t s).map a,(right t s).map b) ∈ imagePairs t s := by
      rw [split]
      exact mem_product.mpr ⟨List.mem_toFinset.mpr inLeft,List.mem_toFinset.mpr inRight⟩
    obtain ⟨w,listed,same⟩ := mem_image.mp found
    have firstEq := List.map_inj_left.mp (congrArg Prod.fst same)
    have secondEq := List.map_inj_left.mp (congrArg Prod.snd same)
    have agreesOn : ∀ v ∈ t.1,mix s a b v = read t.1 w v := by
      intro v hv
      by_cases here : v ∈ s
      · simpa [mix,here] using (firstEq v (mem_left.mpr ⟨hv,here⟩)).symm
      · simpa [mix,here] using (secondEq v (mem_right.mpr ⟨hv,here⟩)).symm
    exact (eval_congr agreesOn).trans (rows_valid (List.mem_toFinset.mp listed))
  · intro rect
    apply Subset.antisymm (image_subset t s)
    rintro ⟨l,r⟩ pair
    obtain ⟨a,ha,eqL⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp (mem_product.mp pair).1))
    obtain ⟨b,hb,eqR⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp (mem_product.mp pair).2))
    let combined := mix s (read t.1 a) (read t.1 b)
    have valid : eval t combined = true := rect _ _ (rows_valid ha) (rows_valid hb)
    refine mem_image.mpr ⟨t.1.map combined,List.mem_toFinset.mpr (rows_include valid),?_⟩
    rw [paired_assignment]
    apply Prod.ext
    · exact (List.map_congr_left (fun v hv => by simp [combined,mix,(mem_left.mp hv).2])).trans eqL
    · exact (List.map_congr_left (fun v hv => by simp [combined,mix,(mem_right.mp hv).2])).trans eqR

theorem rectangle_full (t : Table) : Rectangle t (columns t) := by
  intro a b first _
  exact (eval_congr (fun v hv => by simp [mix,columns,hv])).trans first

theorem rectangle_compl {t : Table} {s : List Nat} (split : Rectangle t s) : Rectangle t (right t s) := by
  intro a b first second
  have on (v : Nat) (used : v ∈ t.1) : mix (right t s) a b v = mix s b a v := by
    by_cases seen : v ∈ s <;> simp [mix,mem_right,used,seen]
  exact (eval_congr on).trans (split b a second first)

theorem rectangle_meet {t : Table} {l r s : List Nat} (hL : Rectangle t l) (hR : Rectangle t r)
    (shape : ∀ v ∈ t.1,v ∈ s ↔ v ∈ l ∧ v ∈ r) : Rectangle t s := by
  intro a b first second
  have on (v : Nat) (used : v ∈ t.1) : mix s a b v = mix l (mix r a b) b v := by
    by_cases left : v ∈ l <;> by_cases right : v ∈ r <;> simp [mix,shape v used,left,right]
  exact (eval_congr on).trans (hL _ _ (hR a b first second) second)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection
