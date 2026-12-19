import ResidualSharedImplication

/-! Recognize an explicit complete implication rectangle and replace it by a smaller extension. -/
namespace CanonicalResidual.SharedImplication

open Cslib.Logic.PL

abbrev Input := CNF Nat × (Edges × Nat)

def sources (es : Edges) : List Nat := (es.map Prod.fst).dedup
def targets (es : Edges) : List Nat := (es.map Prod.snd).dedup

def complete (es : Edges) : Bool := decide (es.dedup.length = (sources es).length * (targets es).length)

def original (p : Input) : CNF Nat := p.1 ++ rows p.2.1

def output (p : Input) : CNF Nat := p.1 ++ factor p.2.2 (sources p.2.1) (targets p.2.1)

def fresh (p : Input) : Bool :=
  !(p.1.vars.contains p.2.2) && (!((sources p.2.1).contains p.2.2) && !((targets p.2.1).contains p.2.2))

def saves (es : Edges) : Bool := decide ((sources es).length + (targets es).length < es.dedup.length)

def tryFactor (p : Input) : Option (CNF Nat) :=
  if complete p.2.1 && (fresh p && saves p.2.1) then some (output p) else none

theorem complete_members {es : Edges} (h : complete es = true) (e : Edge) :
    e ∈ es ↔ e ∈ rectangle (sources es) (targets es) := by
  have subset : es.toFinset ⊆ (sources es).toFinset ×ˢ (targets es).toFinset := by
    intro u hu
    have seen := List.mem_toFinset.mp hu
    exact Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem seen)),
       List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem seen))⟩
  have count : es.toFinset.card = ((sources es).toFinset ×ˢ (targets es).toFinset).card := by
    have sx : (sources es).Nodup := List.nodup_dedup _
    have sy : (targets es).Nodup := List.nodup_dedup _
    rw [List.card_toFinset,Finset.card_product,List.toFinset_card_of_nodup sx,
      List.toFinset_card_of_nodup sy]
    exact of_decide_eq_true h
  have equal := Finset.eq_of_subset_of_card_le subset count.ge
  rw [← List.mem_toFinset,equal,Finset.mem_product]
  simp only [mem_rectangle,List.mem_toFinset]

theorem complete_exact {es : Edges} (h : complete es = true) (a : Nat → Bool) :
    (rows es).eval a = (rows (rectangle (sources es) (targets es))).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [rows_eval,Holds,complete_members h]

private theorem fresh_spec {p : Input} (h : fresh p = true) :
    p.2.2 ∉ p.1.vars ∧ p.2.2 ∉ sources p.2.1 ∧ p.2.2 ∉ targets p.2.1 := by
  simpa [fresh,Bool.and_eq_true,and_assoc] using h

private theorem accepted {p : Input} {g : CNF Nat} (h : tryFactor p = some g) :
    g = output p ∧ complete p.2.1 = true ∧ fresh p = true ∧ saves p.2.1 = true := by
  unfold tryFactor at h
  split at h
  · rename_i gate
    exact ⟨(Option.some.inj h).symm,by simpa [Bool.and_eq_true,and_assoc] using gate⟩
  · contradiction

/-- The projection retains every old assignment and existentially quantifies the new pivot. -/
theorem accepted_projection {p : Input} {g : CNF Nat} (h : tryFactor p = some g) (a : Nat → Bool) :
    (original p).eval a = true ↔
      ∃ b : Bool, g.eval (Function.update a p.2.2 b) = true := by
  obtain ⟨rfl,shape,available,_⟩ := accepted h
  obtain ⟨frameFresh,leftFresh,rightFresh⟩ := fresh_spec available
  unfold original output
  have same :
      (p.1 ++ rows p.2.1).eval a =
        (p.1 ++ rows (rectangle (sources p.2.1) (targets p.2.1))).eval a := by
    simp only [CNF.eval_append,complete_exact shape]
  rw [same]
  exact frame_factor_exact p.1 p.2.2 _ _ leftFresh rightFresh frameFresh a

theorem accepted_length {p : Input} {g : CNF Nat} (h : tryFactor p = some g) :
    g.length < (original p).length := by
  obtain ⟨rfl,_,_,gain⟩ := accepted h
  have bound : (sources p.2.1).length + (targets p.2.1).length < p.2.1.dedup.length :=
    of_decide_eq_true gain
  have unique := (List.dedup_sublist p.2.1).length_le
  simp only [original,output,List.length_append,factor_size,rows,List.length_map]
  omega

private theorem vars_rows {es : Edges} {v : Nat} :
    v ∈ (rows es).vars ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  constructor
  · intro seen
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp seen
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hb
    exact ⟨e,he,hb.imp (congrArg Prod.fst) (congrArg Prod.fst)⟩
  · rintro ⟨e,he,rfl | rfl⟩
    · exact CNF.mem_vars.mpr ⟨row e,List.mem_map_of_mem he,false,by simp [row]⟩
    · exact CNF.mem_vars.mpr ⟨row e,List.mem_map_of_mem he,true,by simp [row]⟩

private theorem vars_append {f g : CNF Nat} {v : Nat} :
    v ∈ (f ++ g).vars ↔ v ∈ f.vars ∨ v ∈ g.vars := by
  simp only [CNF.mem_vars,List.mem_append]
  constructor
  · rintro ⟨r,hr,b,hb⟩
    exact hr.elim (fun h => Or.inl ⟨r,h,b,hb⟩) (fun h => Or.inr ⟨r,h,b,hb⟩)
  · rintro (⟨r,h,b,hb⟩ | ⟨r,h,b,hb⟩)
    · exact ⟨r,Or.inl h,b,hb⟩
    · exact ⟨r,Or.inr h,b,hb⟩

theorem fresh_iff_original (p : Input) :
    fresh p = true ↔ p.2.2 ∉ (original p).vars := by
  have names (v : Nat) : v ∈ (rows p.2.1).vars ↔ v ∈ sources p.2.1 ∨ v ∈ targets p.2.1 := by
    simp only [vars_rows,sources,targets,List.mem_dedup,List.mem_map]
    constructor
    · rintro ⟨e,he,left | right⟩
      · exact .inl ⟨e,he,left.symm⟩
      · exact .inr ⟨e,he,right.symm⟩
    · rintro (⟨e,he,left⟩ | ⟨e,he,right⟩)
      · exact ⟨e,he,.inl left.symm⟩
      · exact ⟨e,he,.inr right.symm⟩
  simp [fresh,original,vars_append,names,Bool.and_eq_true]

theorem output_names (p : Input) :
    (output p).vars.toFinset ⊆ insert p.2.2 (original p).vars.toFinset := by
  intro v hv
  have seen := vars_append.mp (List.mem_toFinset.mp hv)
  apply Finset.mem_insert.mpr
  rcases seen with frame | block
  · exact Or.inr (List.mem_toFinset.mpr (vars_append.mpr (Or.inl frame)))
  · obtain ⟨e,he,atEndpoint⟩ := vars_rows.mp block
    rcases List.mem_append.mp he with before | after
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp before
      rcases atEndpoint with rfl | rfl
      · obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
        exact Or.inr (List.mem_toFinset.mpr (vars_append.mpr (Or.inr (vars_rows.mpr ⟨old,ho,Or.inl rfl⟩))))
      · exact Or.inl rfl
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp after
      rcases atEndpoint with rfl | rfl
      · exact Or.inl rfl
      · obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
        exact Or.inr (List.mem_toFinset.mpr (vars_append.mpr (Or.inr (vars_rows.mpr ⟨old,ho,Or.inr rfl⟩))))

def potential (f : CNF Nat) : Nat := 2 * f.length + f.vars.toFinset.card

theorem accepted_decreases {p : Input} {g : CNF Nat} (h : tryFactor p = some g) :
    potential g < potential (original p) := by
  have count := accepted_length h
  have same := (accepted h).1
  have newNames : g.vars.toFinset.card ≤ (original p).vars.toFinset.card + 1 := by
    rw [same]
    exact (Finset.card_le_card (output_names p)).trans (Finset.card_insert_le _ _)
  unfold potential
  omega

theorem accepted_ancestry {seed g : CNF Nat} {p : Input} (h : tryFactor p = some g)
    (old : ∀ r ∈ original p, r.Subperm seed.flatten)
    (positive : (p.2.2,true) ∈ seed.flatten) (negative : (p.2.2,false) ∈ seed.flatten) :
    ∀ r ∈ g, r.Subperm seed.flatten := by
  obtain ⟨rfl,_,_,_⟩ := accepted h
  have signs {e : Edge} (member : e ∈ p.2.1) :
      (e.1,false) ∈ seed.flatten ∧ (e.2,true) ∈ seed.flatten := by
    have stored := old (row e) (List.mem_append_right _ (List.mem_map_of_mem member))
    exact ⟨stored.subset (by simp [row]),stored.subset (by simp [row])⟩
  intro r hr
  rcases List.mem_append.mp hr with frame | block
  · exact old r (List.mem_append_left _ frame)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp block
    have unique : (row e).Nodup := by simp [row]
    apply unique.subperm
    intro l hl
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases List.mem_append.mp he with left | right
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp left
      rcases hl with rfl | rfl
      · obtain ⟨f,hf,same⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
        exact same ▸ (signs hf).1
      · exact positive
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp right
      rcases hl with rfl | rfl
      · exact negative
      · obtain ⟨f,hf,same⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
        exact same ▸ (signs hf).2

theorem center_elimination_lower (z : Nat) (xs ys : List Nat)
    (nx : xs.Nodup) (ny : ys.Nodup) (apart : ∀ x ∈ xs, x ∉ ys)
    (freshX : z ∉ xs) (freshY : z ∉ ys) (g : CNF Nat)
    (exactProjection : ∀ a : Nat → Bool,
      g.eval a = true ↔ ∃ b : Bool, (factor z xs ys).eval (Function.update a z b) = true) :
    xs.length * ys.length ≤ g.length := by
  apply rectangle_lower xs ys nx ny apart g
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [exactProjection]
  have empty : z ∉ CNF.vars ([] : CNF Nat) := List.not_mem_nil
  simpa only [List.nil_append] using (frame_factor_exact [] z xs ys freshX freshY empty a).symm

end CanonicalResidual.SharedImplication

#print axioms CanonicalResidual.SharedImplication.accepted_projection
#print axioms CanonicalResidual.SharedImplication.accepted_decreases
#print axioms CanonicalResidual.SharedImplication.accepted_ancestry
#print axioms CanonicalResidual.SharedImplication.center_elimination_lower
