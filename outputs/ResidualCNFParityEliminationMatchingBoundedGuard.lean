import ResidualCNFParityEliminationMatchingHardnessTriangles

/-! A positive unit disables each position beyond the end of a short source clause. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3100000
set_option maxRecDepth 10300

def absent (f : CNF Nat) : List Slot :=
  f.zipIdx.flatMap fun d => ([0,1,2].filter fun j => decide (d.1.length ≤ j)).map (d.2, ·)

def forceHigh (p : Slot) : List ParityLiteral := [(support p,true)]

def guarded (f : CNF Nat) : ParityCNF := (absent f).map forceHigh ++ emit f

theorem absent_mem {f : CNF Nat} {p : Slot} :
    p ∈ absent f ↔ ∃ hi : p.1 < f.length,p.2 < 3 ∧ f[p.1].length ≤ p.2 := by
  rcases p with ⟨i,j⟩
  constructor
  · intro seen
    obtain ⟨⟨r,k⟩,hrow,hs⟩ := List.mem_flatMap.mp seen
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hs
    have one : k = i := congrArg Prod.fst eq
    have two : t = j := congrArg Prod.snd eq
    subst k
    subst t
    obtain ⟨hi,read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hrow)
    change f[i]'hi = r at read
    obtain ⟨listed,late⟩ := List.mem_filter.mp ht
    refine ⟨hi,?_,?_⟩
    · simpa [List.mem_cons,List.not_mem_nil] using
        (show j = 0 ∨ j = 1 ∨ j = 2 → j < 3 from by omega) (by simpa using listed)
    · rw [read]
      exact of_decide_eq_true late
  · rintro ⟨hi,small,late⟩
    have hrow : (f[i],i) ∈ f.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have inList : j ∈ ([0,1,2] : List Nat) := by interval_cases j <;> decide
    exact List.mem_flatMap.mpr ⟨_,hrow,List.mem_map_of_mem (List.mem_filter.mpr ⟨inList,decide_eq_true late⟩)⟩

theorem guard_eval (f : CNF Nat) (a : Potential) :
    parityEval (guarded f) a = true ↔ parityEval (emit f) a = true ∧ UnusedHigh f a := by
  unfold guarded parityEval
  rw [List.all_append,Bool.and_eq_true,and_comm]
  refine and_congr_right' ⟨?_,?_⟩
  · intro checked i j outside
    have yes := List.all_eq_true.mp checked _ (List.mem_map_of_mem
      ((absent_mem (p := (i.val,j.val))).mpr ⟨i.isLt,j.isLt,outside⟩))
    simpa [forceHigh] using yes
  · intro checked
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨p,match_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨rowIndex,slotIndex,outside⟩ := absent_mem.mp match_
    simpa [forceHigh] using checked ⟨p.1,rowIndex⟩ ⟨p.2,slotIndex⟩ outside

theorem guarded_sat {f : CNF Nat} (width : WidthThree f) :
    (∃ a,parityEval (guarded f) a = true) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨model,high⟩ := (guard_eval _ _).mp fit
    exact emit_backward_width ⟨a,model,high⟩
  · intro yes
    obtain ⟨a,fit,high⟩ := emit_forward_width width yes
    exact ⟨a,(guard_eval _ _).mpr ⟨fit,high⟩⟩

theorem guarded_shape (f : CNF Nat) : Shape (guarded f) := by
  intro r used
  rcases List.mem_append.mp used with extra | old
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp extra
    by_cases zero : j = 0 <;> by_cases one : j = 1 <;> simp [forceHigh,support,zero,one]
  · exact emit_shape f r old

private theorem guards_active (f : CNF Nat) :
    activeRows ((absent f).map forceHigh) = (absent f).map forceHigh := by
  unfold activeRows
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  simp [forceHigh,constantTrue]

private theorem all_active (f : CNF Nat) : activeRows (guarded f) = guarded f := by
  change List.filter (fun r => !(r.any constantTrue)) ((absent f).map forceHigh ++ emit f) = _
  rw [List.filter_append]
  exact congrArg₂ List.append (guards_active f) (active_emit f)

theorem guarded_support {f : CNF Nat} (width : WidthThree f) :
    supportEdges (guarded f) = supportEdges (emit f) := by
  unfold supportEdges
  rw [all_active,active_emit]
  simp only [guarded,List.flatten_append,List.flatMap_append]
  apply List.Subset.dedup_append_right
  intro e seen
  obtain ⟨l,fromRows,used⟩ := List.mem_flatMap.mp seen
  obtain ⟨r,listed,rIn⟩ := List.mem_flatten.mp fromRows
  obtain ⟨p,pIn,rfl⟩ := List.mem_map.mp listed
  have lEq : l = (support p,true) := List.mem_singleton.mp rIn
  subst l
  have address : e = physical p := by simpa [edgeOf_support] using used
  obtain ⟨hi,hj,_⟩ := absent_mem.mp pIn
  have hall := (support_catalog width).mpr ⟨p,hi,hj,address⟩
  simpa only [supportEdges,active_emit,List.mem_dedup] using hall

theorem guarded_board {f : CNF Nat} (width : WidthThree f) :
    (Fundamental.prepare (guarded f)).1 = (Fundamental.prepare (emit f)).1 := by
  simp [Fundamental.prepare,guarded_support width]

theorem guarded_frame {f : CNF Nat} {r : Clause Nat} :
    r ∈ labelFrame (guarded f) ↔
      (∃ p ∈ absent f,r = [(Fundamental.key (physical p),true)]) ∨ r ∈ labelFrame (emit f) := by
  unfold labelFrame toTwoCNF CNF.relabel
  rw [all_active,active_emit]
  simp only [guarded,List.map_append,List.map_map,List.mem_append]
  apply or_congr ?_ Iff.rfl
  constructor
  · intro used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    exact ⟨p,hp,by simp [forceHigh,Function.comp_apply,Clause.relabel,emitLiteral,edgeOf_support,Fundamental.key]⟩
  · rintro ⟨p,hp,rfl⟩
    exact List.mem_map.mpr ⟨p,hp,by simp
      [forceHigh,Function.comp_apply,Clause.relabel,emitLiteral,edgeOf_support,Fundamental.key]⟩

theorem guarded_ready {f : CNF Nat} (width : WidthThree f) :
    ready (Fundamental.prepare (guarded f)) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · unfold separate
    rw [guarded_board width]
    exact decide_eq_true (board_disjoint width)
  · apply (positiveCheck_exact _).mpr
    intro r used
    rcases guarded_frame.mp used with ⟨p,_,rfl⟩ | old
    · simp
    · exact emitted_positive f r old

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
