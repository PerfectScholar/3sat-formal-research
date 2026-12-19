import ResidualChoiceFrontierSemanticScope

/-! Read witnesses from an explicit relation, including tables with repeated columns. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection

open BlockSummary (agrees)
open SemanticScope (overwrite)

def draw (ns : List Nat) (w : Word) (target : List Nat) : Word := target.map (read ns w)

def rows (t : Table) : List Word :=
  (t.2.filter fun w => draw t.1 w t.1 == w).dedup

theorem mem_rows {t : Table} {w : Word} :
    w ∈ rows t ↔ w ∈ t.2 ∧ draw t.1 w t.1 = w := by
  simp [rows]

theorem rows_valid {t : Table} {w : Word} (used : w ∈ rows t) : eval t (read t.1 w) = true := by
  have ⟨member,same⟩ := mem_rows.mp used
  apply List.contains_iff_mem.mpr
  change draw t.1 w t.1 ∈ t.2
  rwa [same]

theorem rows_include {t : Table} {a : Assignment} (yes : eval t a = true) : t.1.map a ∈ rows t :=
  mem_rows.mpr ⟨List.contains_iff_mem.mp yes,List.map_congr_left fun _ hv => read_map hv⟩

def project (t : Table) (ns : List Nat) : Table :=
  (ns,((rows t).map fun w => draw t.1 w ns).dedup)

theorem project_exact {t : Table} {ns : List Nat} (within : ns ⊆ t.1) (a : Assignment) :
    eval (project t ns) a = true ↔ ∃ b,agrees ns b a ∧ eval t b = true := by
  constructor
  · intro good
    obtain ⟨w,used,eq⟩ := List.mem_map.mp (List.mem_dedup.mp (List.contains_iff_mem.mp good))
    exact ⟨read t.1 w,List.map_inj_left.mp eq,rows_valid used⟩
  · rintro ⟨b,same,valid⟩
    exact List.contains_iff_mem.mpr (List.mem_dedup.mpr (List.mem_map.mpr
      ⟨t.1.map b,rows_include valid,
        List.map_congr_left fun v hv => (read_map (within hv)).trans (same v hv)⟩))

theorem project_rows_le (t : Table) (ns : List Nat) : (project t ns).2.length ≤ t.2.length := by
  change ((rows t).map fun w => draw t.1 w ns).dedup.length ≤ t.2.length
  calc
    _ ≤ ((rows t).map fun w => draw t.1 w ns).length := (List.dedup_sublist _).length_le
    _ = (rows t).length := List.length_map _
    _ ≤ (t.2.filter fun w => draw t.1 w t.1 == w).length := (List.dedup_sublist _).length_le
    _ ≤ _ := List.length_filter_le ..

theorem row_projection_length {t : Table} {ns : List Nat} {w : Word}
    (used : w ∈ (project t ns).2) : w.length = ns.length := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact List.length_map _

def essential (t : Table) (v : Nat) : Bool :=
  (rows t).any fun w => palette.any fun x => !eval t (overwrite (read t.1 w) v x)

private theorem in_palette (x : Value) : x ∈ palette := by
  cases x with
  | none => simp [palette]
  | some b => cases b <;> simp [palette]

theorem essential_iff {t : Table} {v : Nat} :
    essential t v = true ↔ ∃ a x,eval t a = true ∧ eval t (overwrite a v x) = false := by
  constructor
  · intro found
    obtain ⟨w,used,tried⟩ := List.any_eq_true.mp found
    obtain ⟨x,_,fails⟩ := List.any_eq_true.mp tried
    exact ⟨read t.1 w,x,rows_valid used,by simpa using fails⟩
  · rintro ⟨a,x,on,off⟩
    let w := t.1.map a
    have same : eval t (overwrite (read t.1 w) v x) = eval t (overwrite a v x) := by
      apply eval_congr
      intro z hz
      by_cases self : z = v
      · simp [overwrite,self]
      · simpa [overwrite,self] using (read_map (a := a) hz)
    exact List.any_eq_true.mpr ⟨w,rows_include on,List.any_eq_true.mpr
      ⟨x,in_palette x,by simp [same,off]⟩⟩

theorem overwrite_safe {t : Table} {v : Nat} (independent : essential t v = false)
    (a : Assignment) (x : Value) : eval t (overwrite a v x) = eval t a := by
  have no : ¬∃ a x,eval t a = true ∧ eval t (overwrite a v x) = false := by
    rw [← essential_iff]
    simp [independent]
  cases before : eval t a <;> cases after : eval t (overwrite a v x)
  · rfl
  · have back : overwrite (overwrite a v x) v (a v) = a := by
      funext w
      by_cases self : w = v <;> simp [overwrite,self]
    exact (no ⟨overwrite a v x,a v,after,by rw [back]; exact before⟩).elim
  · exact (no ⟨a,x,before,after⟩).elim
  · rfl

theorem essential_agrees {t : Table} {v cap : Nat} (fits : t.1.length ≤ cap) :
    essential t v = SemanticScope.essential cap t v := by
  cases rowCheck : essential t v <;> cases oldCheck : SemanticScope.essential cap t v
  · rfl
  · obtain ⟨w,_,changed⟩ := List.any_eq_true.mp oldCheck
    obtain ⟨x,_,mismatch⟩ := List.any_eq_true.mp changed
    exact ((bne_iff_ne.mp mismatch) (overwrite_safe rowCheck (read t.1 w) x).symm).elim
  · obtain ⟨a,x,on,off⟩ := essential_iff.mp rowCheck
    have unchanged := SemanticScope.overwrite_safe fits oldCheck a x
    rw [on,off] at unchanged
    contradiction
  · rfl

def support (t : Table) : List Nat := t.1.filter (essential t)

theorem support_suffices {t : Table} {a b : Assignment} (same : agrees (support t) a b) :
    eval t a = eval t b := by
  have scopes : support t = SemanticScope.support t.1.length t := by
    unfold support SemanticScope.support
    apply List.filter_congr
    intro w _
    exact essential_agrees le_rfl
  exact SemanticScope.support_suffices le_rfl (scopes ▸ same)

theorem support_necessary {t : Table} {ns : List Nat}
    (factors : ∀ a b,agrees ns a b → eval t a = eval t b) : support t ⊆ ns := by
  have scopes : support t = SemanticScope.support t.1.length t := by
    unfold support SemanticScope.support
    apply List.filter_congr
    intro w _
    exact essential_agrees le_rfl
  rw [scopes]
  exact SemanticScope.support_necessary factors

def compact (t : Table) : Table := project t (support t).dedup

theorem compact_exact (t : Table) (a : Assignment) : eval (compact t) a = eval t a := by
  have sub : (support t).dedup ⊆ t.1 := fun _ h => (List.mem_filter.mp (List.mem_dedup.mp h)).1
  apply Bool.eq_iff_iff.mpr
  refine (project_exact sub a).trans ⟨?_,?_⟩
  · rintro ⟨b,same,yes⟩
    exact (support_suffices (fun v hv => same v (List.mem_dedup.mpr hv))).symm.trans yes
  · intro yes
    exact ⟨a,fun _ _ => rfl,yes⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection
