import ResidualBinaryHeadBundles

namespace CanonicalResidual.BinaryHeadBundles

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open BinaryOneHotShortening (base base_width shorten row_exact row_sublist small_row)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000

abbrev Record := Head × Lit
abbrev Ready := Oracle × List Head

def order (x y : Lit) : Head :=
  if CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key x ≤ CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key y then (x,y) else (y,x)

def entry (r : Row) : List Record :=
  match r with
  | [x,y,z] => [(order x y,z),(order x z,y),(order y z,x)]
  | _ => []

def records (f : Rows) : List Record := f.flatMap entry

def tailsOf (rs : List Record) (h : Head) : List Lit :=
  (rs.filter fun r => r.1 == h).map Prod.snd

def heads (rs : List Record) : List Head := (rs.map Prod.fst).dedup

def deadOf (o : Oracle) (rs : List Record) : List Head :=
  (heads rs).filter fun h => !viable o h (tailsOf rs h)

def ready (f : Rows) : Ready :=
  let o := build (base f)
  (o,deadOf o (records f))

def compress (data : Ready) (r : Row) : Row :=
  match r with
  | [x,y,z] =>
      if data.2.contains (order x y) then [x,y]
      else if data.2.contains (order x z) then [x,z]
      else if data.2.contains (order y z) then [y,z]
      else shorten data.1 r
  | _ => r

def sweep (f : Rows) : Rows :=
  let data := ready f
  f.map (compress data)

theorem order_swap (x y : Lit) : order x y = order y x := by
  by_cases left : CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key x ≤ CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key y
  · by_cases right : CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key y ≤ CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key x
    · have eq := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key_injective (Nat.le_antisymm left right)
      subst y
      rfl
    · simp only [order,ite_eq_left left,ite_eq_right right]
  · have right : CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key y ≤ CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key x := Nat.le_of_lt (Nat.lt_of_not_ge left)
    simp only [order,ite_eq_right left,ite_eq_left right]

theorem eval_order (x y : Lit) (a : Nat → Bool) :
    (clause (order x y)).eval a = Clause.eval a [x,y] := by
  unfold order
  split
  · rfl
  · simp [clause,Clause.eval_cons,Clause.eval_nil,Bool.or_comm]

theorem entry_eval {r : Row} {p : Record} (used : p ∈ entry r) (a : Nat → Bool) :
    r.eval a = ((clause p.1).eval a || Literal.eval a p.2) := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try contradiction
  simp only [entry,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact (eval_triple a (x,y) z).trans (by rw [eval_order]; rfl)
  · simp only [eval_order,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_assoc]
    rw [Bool.or_comm (Literal.eval a y) (Literal.eval a z)]
  · simp only [eval_order,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_assoc]
    simpa only [Bool.or_assoc] using (Bool.or_comm (Literal.eval a x) (Literal.eval a y || Literal.eval a z))

theorem mem_tails {rs : List Record} {h : Head} {t : Lit} : t ∈ tailsOf rs h ↔ (h,t) ∈ rs := by
  constructor
  · intro used
    obtain ⟨⟨k,z⟩,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨live,key⟩ := List.mem_filter.mp hr
    have eq : k = h := beq_iff_eq.mp key
    exact eq ▸ live
  · intro used
    exact List.mem_map.mpr ⟨(h,t),List.mem_filter.mpr ⟨used,beq_self_eq_true h⟩,rfl⟩

theorem dead_sound {f : Rows} {h : Head} {a : Nat → Bool}
    (approved : h ∈ (ready f).2) (model : f.eval a = true) : (clause h).eval a = true := by
  have bad : (!viable (build (base f)) h (tailsOf (records f) h)) = true := (List.mem_filter.mp approved).2
  have no : viable (build (base f)) h (tailsOf (records f) h) = false := by
    simpa only [Bool.not_eq_true'] using bad
  by_contra falseHead
  have off := Bool.eq_false_of_not_eq_true falseHead
  have background : (base f).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  have every (t : Lit) (used : t ∈ tailsOf (records f) h) : Literal.eval a t = true := by
    obtain ⟨r,hr,found⟩ := List.mem_flatMap.mp (mem_tails.mp used)
    have rowModel := (CNF.eval_eq_true_iff ..).mp model r hr
    simpa only [entry_eval found,off,Bool.false_or] using rowModel
  exact Bool.false_ne_true (no.symm.trans ((viable_exact (base_width f) h _).mpr ⟨a,background,off,every⟩))

theorem dead_head_recognized {f : Rows} {h : Head} {t : Lit} (found : (h,t) ∈ records f)
    (fails : viable (build (base f)) h (tailsOf (records f) h) = false) : h ∈ (ready f).2 := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_dedup.mpr (List.mem_map_of_mem (f := Prod.fst) found),
    by simp only [fails,Bool.not_false]⟩

theorem compress_sublist (data : Ready) (r : Row) : (compress data r).Sublist r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  all_goals try exact List.Sublist.refl _
  simp only [compress]
  split
  · exact (List.Sublist.cons z (List.Sublist.refl ([] : Row))).cons_cons y |>.cons_cons x
  · split
    · exact (List.Sublist.cons y (List.Sublist.refl ([z] : Row))).cons_cons x
    · split
      · exact (List.Sublist.refl ([y,z] : Row)).cons x
      · exact row_sublist _ _

theorem compress_small {data : Ready} {r : Row} (h : r.length ≤ 2) : compress data r = r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  all_goals first | rfl | simp at h

theorem compress_sound {f : Rows} {a : Nat → Bool} (model : f.eval a = true)
    {r : Row} (member : r ∈ f) : (compress (ready f) r).eval a = true := by
  have original := (CNF.eval_eq_true_iff ..).mp model r member
  have frame : (base f).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun s hs => (CNF.eval_eq_true_iff ..).mp model s (List.mem_filter.mp hs).1)
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  all_goals try exact original
  simp only [compress]
  split
  · rename_i found
    exact (eval_order x y a).symm.trans (dead_sound (List.contains_iff_mem.mp found) model)
  · split
    · rename_i found
      exact (eval_order x z a).symm.trans (dead_sound (List.contains_iff_mem.mp found) model)
    · split
      · rename_i found
        exact (eval_order y z a).symm.trans (dead_sound (List.contains_iff_mem.mp found) model)
      · exact (row_exact (base_width f) frame _).trans original

theorem sweep_exact (f : Rows) (a : Nat → Bool) : (sweep f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro after
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have contains : compress (ready f) r ∈ sweep f := List.mem_map_of_mem hr
    obtain ⟨x,hx,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp after _ contains)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨x,(compress_sublist ..).subset hx,truth⟩
  · intro before
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨_,used,rfl⟩ := List.mem_map.mp hr
    exact compress_sound before used

#print axioms order_swap
#print axioms dead_sound
#print axioms dead_head_recognized
#print axioms compress_sublist
#print axioms sweep_exact

end CanonicalResidual.BinaryHeadBundles
