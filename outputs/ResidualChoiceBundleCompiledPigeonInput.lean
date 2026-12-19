import ResidualChoiceBundlePairClosureNative
import ResidualChoiceBundlePigeonInput

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity

private def key (p h : Nat) : Nat := 3*p+h+1

private def row (p : Nat) : Clause Nat := (List.range 3).map (fun h => (key p h,true))

private def conflicts (p q : Nat) : CNF Nat :=
  (List.range 3).map (fun h => [(key p h,false),(key q h,false)])

def source : CNF Nat :=
  (List.range 4).map row ++ (List.range 4).flatMap (fun p =>
    ((List.range 4).filter (fun q => decide (p < q))).flatMap (conflicts p))

def expanded : Input := SeparateRows.fromThreeSAT source

theorem shape : Shape expanded := (SeparateRows.fromThreeSAT_shape source).1

theorem separated : SeparateRows.Separated expanded := (SeparateRows.fromThreeSAT_shape source).2

theorem unsatisfiable : ¬ source.Satisfiable := by
  classical
  rintro ⟨assignment,sat⟩
  have chooseHole (p : Fin 4) : ∃ h : Fin 3, assignment (key p.val h.val) = true := by
    have clause : row p.val ∈ source :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr p.isLt))
    obtain ⟨lit,offered,value⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp sat _ clause)
    obtain ⟨h,bound,rfl⟩ := List.mem_map.mp offered
    exact ⟨⟨h,List.mem_range.mp bound⟩,by simpa using value⟩
  let pick (p : Fin 4) : Fin 3 := Classical.choose (chooseHole p)
  have selected (p : Fin 4) : assignment (key p.val (pick p).val) = true :=
    Classical.choose_spec (chooseHole p)
  have clashes (p q : Fin 4) (less : p.val < q.val) (eq : pick p = pick q) : False := by
    let h := pick p
    have clause : [(key p.val h.val,false),(key q.val h.val,false)] ∈ source := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨p.val,List.mem_range.mpr p.isLt,List.mem_flatMap.mpr
        ⟨q.val,List.mem_filter.mpr ⟨List.mem_range.mpr q.isLt,decide_eq_true less⟩,
          List.mem_map_of_mem (List.mem_range.mpr h.isLt)⟩⟩
    have left : assignment (key p.val h.val) = true := selected p
    have right : assignment (key q.val h.val) = true := by simpa only [h,← eq] using selected q
    obtain ⟨lit,offered,value⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp sat _ clause)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at offered
    rcases offered with rfl | rfl
    · simp [left] at value
    · simp [right] at value
  have inj : Function.Injective pick := by
    intro p q eq
    by_contra ne
    have different : p.val ≠ q.val := fun same => ne (Fin.ext same)
    rcases lt_or_gt_of_ne different with less | more
    · exact clashes p q less eq
    · exact clashes q p more eq.symm
  have count := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_fin] at count
  omega

theorem source_not_ThreeSAT : source ∉ ThreeSAT := fun yes => unsatisfiable yes.2

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon
