import ResidualChoiceSingleBlocker

/-! Keep every eliminated row binary or ternary and bound each signed
occurrence by two using the actual occurrence-splitting construction. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker

open Cslib.Logic.PL Cslib.Complexity

def falseCore : CNF Nat := [[(0,true),(0,true)],[(0,false),(0,false)]]

def pad (r : Clause Nat) : Clause Nat := if r.length = 1 then r ++ r else r

def acceptsSyntax (f : CNF Nat) : Bool :=
  NAE.SharedSelectors.widthCheck f && !f.contains []

def normalize (f : CNF Nat) : CNF Nat := if acceptsSyntax f then f.map pad else falseCore
def prepared (f : CNF Nat) : CNF Nat := toThreeSATThree (normalize f)
def fromThreeSAT (f : CNF Nat) : Choices := compile (prepared f)

theorem acceptsSyntax_exact (f : CNF Nat) :
    acceptsSyntax f = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ [] ∉ f := by
  simp [acceptsSyntax,NAE.SharedSelectors.widthCheck,List.all_eq_true]

private theorem eval_pad (a : Nat → Bool) (r : Clause Nat) : (pad r).eval a = r.eval a := by
  unfold pad
  split <;> simp [Clause.eval,List.any_append]

private theorem eval_map_pad (a : Nat → Bool) (f : CNF Nat) :
    CNF.eval a (f.map pad) = f.eval a := by
  induction f with
  | nil => rfl
  | cons r tail ih => simp only [List.map_cons,CNF.eval_cons,eval_pad,ih]

private theorem falseCore_unsat : ¬ falseCore.Satisfiable := by
  rintro ⟨a,ha⟩
  cases h : a 0 <;> simp [falseCore,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at ha

theorem normalize_width (f : CNF Nat) : ∀ r ∈ normalize f, 2 ≤ r.length ∧ r.length ≤ 3 := by
  intro r hr
  by_cases valid : acceptsSyntax f = true
  · rw [normalize,ite_eq_left valid] at hr
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨width,noEmpty⟩ := (acceptsSyntax_exact f).mp valid
    have small := width r used
    have pos : 0 < r.length := List.length_pos_of_ne_nil (fun h => noEmpty (h ▸ used))
    unfold pad
    split
    · rw [List.length_append]; omega
    · omega
  · simp only [normalize,ite_eq_right valid,falseCore,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> decide

theorem normalize_exact (f : CNF Nat) : normalize f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  by_cases valid : acceptsSyntax f = true
  · obtain ⟨width,noEmpty⟩ := (acceptsSyntax_exact f).mp valid
    have w : ∀ r ∈ normalize f, r.length ≤ 3 := fun r hr => (normalize_width f r hr).2
    have sat : (normalize f).Satisfiable ↔ f.Satisfiable := by
      simp only [normalize,ite_eq_left valid,CNF.Satisfiable,eval_map_pad]
    exact ⟨fun h => ⟨width,sat.mp h.2⟩,fun h => ⟨w,sat.mpr h.2⟩⟩
  · constructor
    · intro h
      exact (falseCore_unsat (by simpa only [normalize,ite_eq_right valid] using h.2)).elim
    · intro h
      obtain ⟨a,sat⟩ := h.2
      have noEmpty : [] ∉ f := by
        intro used
        have hit := (CNF.eval_eq_true_iff ..).mp sat [] used
        simp at hit
      exact (valid ((acceptsSyntax_exact f).mpr ⟨h.1,noEmpty⟩)).elim

theorem prepared_sat (f : CNF Nat) : (prepared f).Satisfiable ↔ f ∈ ThreeSAT := by
  have width := width_toThreeSATThree (normalize f)
  have cap := count_vars_toThreeSATThree_le (normalize f)
  exact (show (prepared f).Satisfiable ↔ prepared f ∈ ThreeSATThree from
    ⟨fun h => ⟨width,cap,h⟩,fun h => h.2.2⟩).trans
      ((mem_ThreeSATThree_toThreeSATThree_iff _).trans (normalize_exact f))

private theorem prepared_split (f : CNF Nat) :
    prepared f = (normalize f).toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
  have width : (normalize f).all (fun c => decide (c.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true ((normalize_width f r hr).2))
  simp [prepared,toThreeSATThree,width]

private theorem flat_nodup_rows {α : Type} {rs : List (List α)}
    (nodup : rs.flatten.Nodup) : ∀ r ∈ rs, r.Nodup := by
  rw [List.flatten_eq_flatMap,List.nodup_flatMap] at nodup
  exact nodup.1

private theorem cycle_rows_nodup {V : Type} (xs : List V) :
    ∀ r ∈ CNF.implicationCycle xs, r.Nodup := by
  have path (root current : V) (tail : List V) :
      ∀ r ∈ CNF.implicationPath root current tail, r.Nodup := by
    induction tail generalizing current with
    | nil => simp [CNF.implicationPath]
    | cons u rest ih => simpa [CNF.implicationPath] using ih u
  cases xs with
  | nil => simp [CNF.implicationCycle]
  | cons x xs => exact path x x xs

theorem prepared_row (f : CNF Nat) {r : Clause Nat} (used : r ∈ prepared f) :
    (2 ≤ r.length ∧ r.length ≤ 3) ∧ r.Nodup := by
  have upper := width_toThreeSATThree (normalize f) r used
  rw [prepared_split] at used
  obtain ⟨raw,old,rfl⟩ := List.mem_map.mp used
  have shape : 2 ≤ raw.length ∧ raw.Nodup := by
    rcases List.mem_append.mp old with row | cycle
    · have all : (normalize f).occurrenceClauses.flatten.Nodup :=
        List.Nodup.of_map (f := Prod.fst) (CNF.nodup_vars_occurrenceClauses (normalize f))
      refine ⟨?_,flat_nodup_rows all raw row⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp row
      simpa using (normalize_width f p.1 (List.fst_mem_of_mem_zipIdx hp)).1
    · obtain ⟨v,_,row⟩ := List.mem_flatMap.mp cycle
      exact ⟨(CNF.length_of_mem_implicationCycle _ row).ge,cycle_rows_nodup _ raw row⟩
  refine ⟨⟨by simpa [Clause.relabel] using shape.1,upper⟩,?_⟩
  have inj : Function.Injective (fun q : Literal (Nat × Nat × Nat) =>
      (ThreeSATThree.numberCopy q.1,q.2)) := by
    intro x y same
    exact Prod.ext (ThreeSATThree.numberCopy_injective (congrArg (fun l : Lit => l.1) same))
      (congrArg (fun l : Lit => l.2) same)
  exact shape.2.map (fun _ _ same => inj same)

private theorem cycle_sign {V : Type} [DecidableEq V] (xs : List V) (v : V) (b : Bool) :
    (CNF.implicationCycle xs).flatten.count (v,b) = xs.count v := by
  have path (root current : V) (tail : List V) :
      (CNF.implicationPath root current tail).flatten.count (v,b) =
        tail.count v + if (if b then root else current) = v then 1 else 0 := by
    induction tail generalizing current with
    | nil => cases b <;> simp [CNF.implicationPath,List.count_cons,beq_iff_eq]
    | cons z tail ih =>
      simp only [CNF.implicationPath,List.flatten_cons,List.count_append,ih,List.count_cons,
        List.count_nil,beq_iff_eq,Prod.mk.injEq]
      cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,and_false,and_true]
      all_goals split_ifs <;> omega
  cases xs with
  | nil => simp [CNF.implicationCycle]
  | cons x tail => cases b <;> simp [CNF.implicationCycle,path,List.count_cons,beq_iff_eq]

private theorem split_signed_cap (f : CNF Nat) (x : Nat × Nat × Nat) (b : Bool) :
    f.toThreeOccurrence.flatten.count (x,b) ≤ 2 := by
  have first : f.occurrenceClauses.flatten.count (x,b) ≤ 1 :=
    (List.nodup_iff_count_le_one.mp
      (List.Nodup.of_map (f := Prod.fst) (CNF.nodup_vars_occurrenceClauses f))) _
  have filtered (v : Nat) : (f.occurrenceCopies v).count x =
      if v = x.1 then f.occurrenceClauses.vars.count x else 0 := by
    by_cases h : v = x.1
    · subst v
      simp [CNF.occurrenceCopies]
    · rw [ite_eq_right h]
      apply List.count_eq_zero.mpr
      simp only [CNF.occurrenceCopies,List.mem_filter,beq_iff_eq]
      intro used
      exact h used.2.symm
  have sum : (f.distinctVars.map (fun v => (f.occurrenceCopies v).count x)).sum =
      f.occurrenceClauses.vars.count x := by
    simp_rw [filtered]
    by_cases hx : x ∈ f.occurrenceClauses.vars
    · rw [List.sum_map_eq_nsmul_single x.1 _ (fun _ h _ => by simp [h])]
      have live : x.1 ∈ f.vars := by
        rw [← CNF.map_fst_vars_occurrenceClauses]
        exact List.mem_map_of_mem hx
      simp [CNF.nodup_distinctVars,CNF.mem_distinctVars,live]
    · simp [List.count_eq_zero.mpr hx]
  have rewrite (vs : List Nat) :
      (vs.flatMap (fun v => CNF.implicationCycle (f.occurrenceCopies v))).flatten =
        vs.flatMap (fun v => (CNF.implicationCycle (f.occurrenceCopies v)).flatten) := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [ih]
  rw [CNF.toThreeOccurrence,List.flatten_append,List.count_append,rewrite,List.count_flatMap]
  simp only [Function.comp_def,cycle_sign,sum]
  have next := (List.nodup_iff_count_le_one.mp (CNF.nodup_vars_occurrenceClauses f)) x
  omega

theorem prepared_signed_cap (f : CNF Nat) (l : Lit) : (prepared f).flatten.count l ≤ 2 := by
  let rename : Literal (Nat × Nat × Nat) → Lit :=
    fun q => (ThreeSATThree.numberCopy q.1,q.2)
  have inj : Function.Injective rename := fun _ _ h => Prod.ext
    (ThreeSATThree.numberCopy_injective (congrArg (fun l : Lit => l.1) h))
    (congrArg (fun l : Lit => l.2) h)
  have showList : (prepared f).flatten = (normalize f).toThreeOccurrence.flatten.map rename := by
    rw [prepared_split]
    exact (List.map_flatten).symm
  rw [showList]
  by_cases used : l ∈ (normalize f).toThreeOccurrence.flatten.map rename
  · obtain ⟨⟨x,b⟩,_,rfl⟩ := List.mem_map.mp used
    rw [List.count_map_of_injective _ _ inj]
    exact split_signed_cap (normalize f) x b
  · rw [List.count_eq_zero.mpr used]
    decide

theorem prepared_counts (f : CNF Nat) :
    (prepared f).distinctVars.length = (normalize f).vars.length ∧
    (prepared f).length = (normalize f).length + (normalize f).vars.length := by
  constructor
  · rw [CNF.length_distinctVars,prepared_split,CNF.numVars_relabel ThreeSATThree.numberCopy_injective,
      CNF.numVars_toThreeOccurrence]
  · exact length_toThreeSATThree _ (fun r hr => (normalize_width f r hr).2)

theorem fromThreeSAT_exact (f : CNF Nat) :
    (source (fromThreeSAT f)).Satisfiable ↔ f ∈ ThreeSAT :=
  (compile_sat _).trans (prepared_sat f)

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker
