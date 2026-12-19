import ResidualChoiceFrontierBlockSummaryStructure

/-! Identify the columns on which a finite table's Boolean predicate really depends. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope

open BlockSummary (agrees profile profile_exact)

def overwrite (a : Assignment) (v : Nat) (x : Value) : Assignment :=
  fun w => if w == v then x else a w

def essential (cap : Nat) (t : Table) (v : Nat) : Bool :=
  (samples cap t.1).any fun w => palette.any fun x =>
    eval t (read t.1 w) != eval t (overwrite (read t.1 w) v x)

def support (cap : Nat) (t : Table) : List Nat := t.1.filter (essential cap t)

theorem mem_support {cap : Nat} {t : Table} {v : Nat} :
    v ∈ support cap t ↔ v ∈ t.1 ∧ essential cap t v = true := List.mem_filter

private theorem in_palette (x : Value) : x ∈ palette := by
  cases x with
  | none => simp [palette]
  | some b => cases b <;> simp [palette]

theorem overwrite_safe {cap : Nat} {t : Table} {v : Nat}
    (fits : t.1.length ≤ cap) (unused : essential cap t v = false) (a : Assignment) (x : Value) :
    eval t (overwrite a v x) = eval t a := by
  let w := t.1.map a
  have same : eval t (read t.1 w) = eval t a := eval_congr (fun _ hv => read_map hv)
  have patched : eval t (overwrite (read t.1 w) v x) = eval t (overwrite a v x) := by
    apply eval_congr
    intro z hz
    unfold overwrite
    split
    · rfl
    · exact read_map hz
  by_contra changed
  have differs : (eval t (read t.1 w) != eval t (overwrite (read t.1 w) v x)) = true := by
    rw [same,patched]
    exact bne_iff_ne.mpr (Ne.symm changed)
  have yes : essential cap t v = true :=
    List.any_eq_true.mpr ⟨w,samples_include fits a,List.any_eq_true.mpr ⟨x,in_palette x,differs⟩⟩
  simp [unused] at yes

private def clear (ns : List Nat) (a : Assignment) : Assignment :=
  fun v => if ns.contains v then none else a v

private theorem clear_safe {cap : Nat} {t : Table} (fits : t.1.length ≤ cap) (a : Assignment)
    (ns : List Nat) (unused : ∀ v ∈ ns,essential cap t v = false) :
    eval t (clear ns a) = eval t a := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    have eq : clear (v::ns) a = overwrite (clear ns a) v none := by
      funext w
      by_cases same : w = v <;> simp [clear,overwrite,same]
    rw [eq,overwrite_safe fits (unused v List.mem_cons_self)]
    exact ih (fun u hu => unused u (List.mem_cons_of_mem _ hu))

theorem support_suffices {cap : Nat} {t : Table} (fits : t.1.length ≤ cap)
    {a b : Assignment} (same : agrees (support cap t) a b) : eval t a = eval t b := by
  let clearNames := t.1.filter fun v => !essential cap t v
  have unused : ∀ v ∈ clearNames,essential cap t v = false := by
    intro v seen
    simpa using (List.mem_filter.mp seen).2
  have after : eval t (clear clearNames a) = eval t (clear clearNames b) := by
    apply eval_congr
    intro v hv
    cases mark : essential cap t v with
    | false =>
      have selected : v ∈ clearNames := List.mem_filter.mpr ⟨hv,by simp [mark]⟩
      simp [clear,selected]
    | true =>
      have off : v ∉ clearNames := fun h => by simpa [mark] using unused v h
      simpa [clear,off] using same v (mem_support.mpr ⟨hv,mark⟩)
  exact (clear_safe fits a clearNames unused).symm.trans (after.trans (clear_safe fits b clearNames unused))

theorem support_necessary {cap : Nat} {t : Table} {ns : List Nat}
    (factors : ∀ a b, agrees ns a b → eval t a = eval t b) : support cap t ⊆ ns := by
  intro v hv
  by_contra omitted
  obtain ⟨w,_,tested⟩ := List.any_eq_true.mp (mem_support.mp hv).2
  obtain ⟨x,_,different⟩ := List.any_eq_true.mp tested
  have same : agrees ns (read t.1 w) (overwrite (read t.1 w) v x) := by
    intro z hz
    have ne : z ≠ v := fun same => omitted (same ▸ hz)
    simp [overwrite,ne]
  exact (bne_iff_ne.mp different) (factors _ _ same)

def shrink (cap : Nat) (t : Table) : Table := profile cap (support cap t) t.1 [t]

theorem shrink_scope (cap : Nat) (t : Table) : (shrink cap t).1 = support cap t := rfl

theorem shrink_exact {cap : Nat} {t : Table} (fits : t.1.length ≤ cap) (a : Assignment) :
    eval (shrink cap t) a = eval t a := by
  have scope : (support cap t ++ t.1).dedup ⊆ t.1 := by
    intro v hv
    rcases List.mem_append.mp (List.mem_dedup.mp hv) with h | h
    · exact (mem_support.mp h).1
    · exact h
  have small := ((List.nodup_dedup _).length_le_of_subset scope).trans fits
  have inside : ∀ u ∈ [t],u.1 ⊆ support cap t ++ t.1 := by
    intro u hu v hv
    cases List.mem_singleton.mp hu
    exact List.mem_append_right _ hv
  apply Bool.eq_iff_iff.mpr
  refine (profile_exact small inside a).trans ⟨?_,?_⟩
  · rintro ⟨b,same,good⟩
    exact (support_suffices fits same).symm.trans (good _ List.mem_cons_self)
  · intro good
    refine ⟨a,fun _ _ => rfl,?_⟩
    intro u used
    exact (List.mem_singleton.mp used).symm ▸ good

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope
