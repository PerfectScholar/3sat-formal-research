import ResidualCyclicWindowAnchorHeadCollapse
import ResidualPairTwoBoundaryNative
import ResidualBoundedPivotNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_iff)
open TwoTerminal (mem_outside)
open PairProjection.TwoBoundary (emit emit_eval emit_length emit_width emit_scope point)

set_option maxHeartbeats 7500000

def eligible (f : Formula) : List Nat :=
  f.distinctVars.filter (fun v => decide ((neighborNames f v).length ≤ 2))

def selected (f : Formula) : List Nat :=
  let low := eligible f
  low.filter (fun v => !(low.any fun w => decide (w<v) && adjacent f v w))

theorem neighbor_iff {f : Formula} {v w : Nat} :
    w ∈ neighborNames f v ↔ adjacent f v w = true := by
  unfold neighborNames
  rw [List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,r,hr,_,b,hb⟩ := adjacent_iff.mp h
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hb⟩)

theorem selected_scope {f : Formula} {v : Nat} (used : v ∈ selected f) :
    v ∈ f.distinctVars ∧ (neighborNames f v).length ≤ 2 := by
  have low : v ∈ eligible f := (List.mem_filter.mp used).1
  exact ⟨(List.mem_filter.mp low).1,of_decide_eq_true (List.mem_filter.mp low).2⟩

private theorem selected_separate {f : Formula} {v w : Nat} (hv : v ∈ selected f) (hw : w ∈ selected f)
    (edge : adjacent f v w = true) : False := by
  have no (x y : Nat) (hx : x ∈ selected f) (hy : y ∈ selected f) (less : y<x)
      (adj : adjacent f x y = true) : False := by
    have blocked := (List.mem_filter.mp hx).2
    have hit : (eligible f).any (fun w => decide (w < x) && adjacent f x w) = true :=
      List.any_eq_true.mpr ⟨y,(List.mem_filter.mp hy).1,Bool.and_eq_true_iff.mpr ⟨decide_eq_true less,adj⟩⟩
    simp [hit] at blocked
  have different := (adjacent_iff.mp edge).1
  rcases lt_or_gt_of_ne different with order | order
  · exact no w v hw hv order (by rwa [CommonNeighbors.adjacent_symmetric])
  · exact no v w hv hw order edge

theorem chosen_nonempty {f : Formula} (hit : eligible f ≠ []) : selected f ≠ [] := by
  intro empty
  obtain ⟨v,hmin⟩ : ∃ v, (eligible f).min? = some v := by
    cases h : (eligible f).min? with
    | none => exact (hit (List.min?_eq_none_iff.mp h)).elim
    | some v => exact ⟨v,rfl⟩
  obtain ⟨live,least⟩ := List.min?_eq_some_iff.mp hmin
  have chosen : v ∈ selected f := by
    apply List.mem_filter.mpr
    refine ⟨live,?_⟩
    have noneLower : (eligible f).any (fun w => decide (w < v) && adjacent f v w) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro h
      obtain ⟨w,hw,good⟩ := List.any_eq_true.mp h
      exact (Nat.not_lt_of_ge (least w hw)) (of_decide_eq_true (Bool.and_eq_true_iff.mp good).1)
    simp [noneLower]
  simp [empty] at chosen

private theorem local_not_chosen {f : Formula} {vs : List Nat} {v w : Nat}
    (separate : ∀ ⦃u v⦄, u ∈ vs → v ∈ vs → adjacent f u v ≠ true) (pv : v ∈ vs)
    (inScope : w ∈ (BoundedPivot.localRows (f,v)).vars) (apart : w≠v) : w ∉ vs := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp inScope
  obtain ⟨used,hit⟩ := List.mem_filter.mp hr
  obtain ⟨l,lh,owned⟩ := List.any_eq_true.mp hit
  have same : l.1=v := by simpa [BoundedPivot.endpoints] using owned
  intro pw
  exact separate pv pw (adjacent_iff.mpr ⟨Ne.symm apart,r,used,
    ⟨l.2,by simpa [← same] using lh⟩,⟨b,hl⟩⟩)

private theorem local_shared {f : Formula} {v w : Nat}
    (inScope : w ∈ (BoundedPivot.localRows (f,v)).vars) (apart : w≠v) :
    w ∈ neighborNames f v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp inScope
  obtain ⟨used,hit⟩ := List.mem_filter.mp hr
  obtain ⟨l,lh,owned⟩ := List.any_eq_true.mp hit
  have same : l.1=v := by simpa [BoundedPivot.endpoints] using owned
  exact neighbor_iff.mpr (adjacent_iff.mpr ⟨Ne.symm apart,r,used,
    ⟨l.2,by simpa [← same] using lh⟩,⟨b,hl⟩⟩)

def keys (f : Formula) (vs : List Nat) : List (List Nat) :=
  (vs.map (neighborNames f)).dedup

theorem mem_keys {f : Formula} {vs ks : List Nat} : ks ∈ keys f vs ↔ ∃ v ∈ vs, neighborNames f v = ks := by
  simp only [keys,List.mem_dedup,List.mem_map]

def extend (f : Formula) (v : Nat) (a : Nat → Bool) : Bool :=
  (BoundedPivot.phase (f,v) false).eval a || (BoundedPivot.phase (f,v) true).eval a

theorem extend_exact (f : Formula) (v : Nat) (a : Nat → Bool) :
    extend f v a = true ↔ ∃ b : Bool, (BoundedPivot.localRows (f,v)).eval (Function.update a v b) = true := by
  simp only [extend,BoundedPivot.phase,CNF.eval_restrict,Bool.or_eq_true,Bool.exists_bool]

theorem extend_congr {f : Formula} {v : Nat} {a b : Nat → Bool}
    (same : ∀ w ∈ neighborNames f v, a w = b w) : extend f v a = extend f v b := by
  have value (p : Bool) :
      (BoundedPivot.localRows (f,v)).eval (Function.update a v p) =
      (BoundedPivot.localRows (f,v)).eval (Function.update b v p) := by
    apply CNF.eval_congr
    intro w hw
    by_cases eq : w=v
    · simp [eq]
    · simp only [Function.update_of_ne eq]
      exact same w (local_shared hw eq)
  simp only [extend,BoundedPivot.phase,CNF.eval_restrict,value]

def ends (ks : List Nat) : Nat × Nat := (ks.headD 0,ks.tail.headD (ks.headD 0))

def compatible (f : Formula) (vs ks : List Nat) (a : Nat → Bool) : Bool :=
  vs.all fun v => if neighborNames f v == ks then extend f v a else true

theorem compatible_true {f : Formula} {vs ks : List Nat} {a : Nat → Bool} :
    compatible f vs ks a = true ↔ ∀ v ∈ vs, neighborNames f v = ks → extend f v a = true := by
  rw [compatible,List.all_eq_true]
  constructor
  · intro h v hv eq
    simpa [eq] using h v hv
  · intro h v hv
    by_cases eq : neighborNames f v = ks
    · simpa [eq] using h v hv eq
    · simp [eq]

theorem compatible_congr {f : Formula} {vs ks : List Nat} {a b : Nat → Bool}
    (same : ∀ w ∈ ks,a w = b w) : compatible f vs ks a = compatible f vs ks b := by
  rw [Bool.eq_iff_iff,compatible_true,compatible_true]
  constructor
  · intro h v hv eq
    exact (extend_congr (fun w hw => same w (eq ▸ hw))).symm.trans (h v hv eq)
  · intro h v hv eq
    exact (extend_congr (fun w hw => same w (eq ▸ hw))).trans (h v hv eq)

def table (f : Formula) (vs ks : List Nat) : PairProjection.TwoBoundary.Table :=
  let check (x y : Bool) := compatible f vs ks (point (ends ks) x y)
  (check false false,check false true,check true false,check true true)

def summarize (f : Formula) (vs ks : List Nat) : Formula :=
  if ks.isEmpty then
    if (table f vs ks).1 then [] else [[]]
  else emit (ends ks) (table f vs ks)

private theorem point_agrees {ks : List Nat} (small : ks.length ≤ 2) (a : Nat → Bool) :
    ∀ w ∈ ks, point (ends ks) (a (ends ks).1) (a (ends ks).2) w = a w := by
  rcases ks with _ | ⟨u,_ | ⟨v,_ | ⟨z,tail⟩⟩⟩
  · simp
  · intro w hit
    obtain rfl := List.mem_singleton.mp hit
    simp [point,ends]
  · intro w hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with h | h
    · subst w
      simp [point,ends]
    · subst w
      by_cases h : v=u
      · subst v
        simp [point,ends]
      · simp [point,ends,h]
  · simp at small

theorem summarize_exact {f : Formula} {vs ks : List Nat} (small : ks.length ≤ 2) (a : Nat → Bool) :
    (summarize f vs ks).eval a = compatible f vs ks a := by
  unfold summarize
  split
  · rename_i empty
    have nil : ks = [] := List.isEmpty_iff.mp empty
    have same := compatible_congr (f := f) (vs := vs) (ks := ks)
      (a := point (ends ks) false false) (b := a) (fun _ h => by simp [nil] at h)
    change CNF.eval a (if compatible f vs ks (point (ends ks) false false) then [] else [[]]) = _
    split <;> simp_all [CNF.eval_cons,Clause.eval_nil]
  · rw [emit_eval]
    have decode (x y : Bool) : PairProjection.TwoBoundary.read (table f vs ks) x y = compatible f vs ks (point (ends ks) x y) := by
      cases x <;> cases y <;> rfl
    rw [decode]
    exact compatible_congr (point_agrees small a)

theorem summarize_length (f : Formula) (vs ks : List Nat) : (summarize f vs ks).length ≤ 2 := by
  unfold summarize
  split
  · split <;> decide
  · exact emit_length ..

theorem summarize_width {f : Formula} {vs ks : List Nat} {r : Clause Nat}
    (used : r ∈ summarize f vs ks) : r.length ≤ 2 := by
  unfold summarize at used
  split at used
  · split at used
    · exact (List.not_mem_nil used).elim
    · obtain rfl := List.mem_singleton.mp used
      decide
  · exact emit_width used

def output (f : Formula) (vs : List Nat) : Formula :=
  TwoTerminal.outsideRows f vs ++ (keys f vs).flatMap (summarize f vs)

def project (f : Formula) : Formula := output f (selected f)

private theorem summaries_exact (f : Formula) (a : Nat → Bool) :
    CNF.eval a ((keys f (selected f)).flatMap (summarize f (selected f))) = true ↔
      ∀ v ∈ selected f, extend f v a = true := by
  rw [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro all v hv
    have chosen := all (neighborNames f v) (mem_keys.mpr ⟨v,hv,rfl⟩)
    rw [summarize_exact (selected_scope hv).2] at chosen
    exact compatible_true.mp chosen v hv rfl
  · intro all ks hs
    obtain ⟨v,hv,rfl⟩ := mem_keys.mp hs
    rw [summarize_exact (selected_scope hv).2]
    exact compatible_true.mpr (fun w hw _ => all w hw)

theorem independent_exact {f out : Formula} {vs : List Nat} (a : Nat → Bool)
    (separate : ∀ ⦃u v⦄, u ∈ vs → v ∈ vs → adjacent f u v ≠ true)
    (summary : out.eval a = true ↔ ∀ v ∈ vs, extend f v a = true) :
    CNF.eval a (TwoTerminal.outsideRows f vs ++ out) = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ vs,b v = a v) ∧ f.eval b = true := by
  rw [CNF.eval_append,Bool.and_eq_true,summary]
  constructor
  · rintro ⟨outside,inside⟩
    let b (v : Nat) := if v ∈ vs then !((BoundedPivot.phase (f,v) false).eval a) else a v
    have untouched (v : Nat) (away : v ∉ vs) : b v = a v := by simp [b,away]
    have valid (v : Nat) (hv : v ∈ vs) :
        (BoundedPivot.localRows (f,v)).eval (Function.update a v (b v)) = true := by
      have yes := inside v hv
      unfold extend at yes
      cases left : (BoundedPivot.phase (f,v) false).eval a with
      | true =>
        have bit : b v = false := by simp [b,hv,left]
        rw [bit,← CNF.eval_restrict]
        exact left
      | false =>
        have bit : b v = true := by simp [b,hv,left]
        rw [bit,← CNF.eval_restrict]
        change (BoundedPivot.phase (f,v) true).eval a = true
        simpa only [left,Bool.false_or] using yes
    refine ⟨b,untouched,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases shares : ∃ l ∈ r,l.1 ∈ vs
    · obtain ⟨l,hl,hv⟩ := shares
      have touched : r ∈ BoundedPivot.localRows (f,l.1) :=
        List.mem_filter.mpr ⟨hr,List.any_eq_true.mpr ⟨l,hl,by simp [BoundedPivot.endpoints]⟩⟩
      have same : (BoundedPivot.localRows (f,l.1)).eval b =
          (BoundedPivot.localRows (f,l.1)).eval (Function.update a l.1 (b l.1)) := by
        apply CNF.eval_congr
        intro w hw
        by_cases eq : w=l.1
        · simp [eq]
        · rw [Function.update_of_ne eq]
          exact untouched w (local_not_chosen separate hv hw eq)
      exact (CNF.eval_eq_true_iff ..).mp (same.trans (valid l.1 hv)) _ touched
    · have stays : r ∈ TwoTerminal.outsideRows f (vs) :=
        mem_outside.mpr ⟨hr,fun l hl h => shares ⟨l,hl,h⟩⟩
      have same : (TwoTerminal.outsideRows f (vs)).eval b =
          (TwoTerminal.outsideRows f (vs)).eval a := by
        apply CNF.eval_congr
        intro v hv
        obtain ⟨c,hc,s,hl⟩ := CNF.mem_vars.mp hv
        exact untouched v ((mem_outside.mp hc).2 (v,s) hl)
      exact (CNF.eval_eq_true_iff ..).mp (same.trans outside) _ stays
  · rintro ⟨b,untouched,model⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r hr
      have same : r.eval a = r.eval b := Clause.eval_congr (fun l hl =>
        (untouched l.1 ((mem_outside.mp hr).2 l hl)).symm)
      exact same.trans ((CNF.eval_eq_true_iff ..).mp model _ (mem_outside.mp hr).1)
    · intro v hv
      apply (extend_exact f v a).mpr
      refine ⟨b v,?_⟩
      have same : (BoundedPivot.localRows (f,v)).eval (Function.update a v (b v)) =
          (BoundedPivot.localRows (f,v)).eval b := by
        apply CNF.eval_congr
        intro w hw
        by_cases eq : w=v
        · simp [eq]
        · rw [Function.update_of_ne eq]
          exact (untouched w (local_not_chosen separate hv hw eq)).symm
      exact same.trans ((CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1))

theorem project_exact (f : Formula) (a : Nat → Bool) :
    (project f).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ selected f,b v = a v) ∧ f.eval b = true :=
  independent_exact a (fun _ _ hu hv => selected_separate hu hv) (summaries_exact f a)

theorem project_sat (f : Formula) : (project f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (project_exact f a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(project_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩


private theorem summarize_names {f : Formula} {vs ks : List Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ summarize f vs ks) (hl : l ∈ r) : l.1 ∈ ks := by
  unfold summarize at hr
  split at hr
  · split at hr
    · exact (List.not_mem_nil hr).elim
    · obtain rfl := List.mem_singleton.mp hr
      exact (List.not_mem_nil hl).elim
  · rename_i nonempty
    have which := emit_scope hr hl
    rcases ks with _ | ⟨u,_ | ⟨v,tail⟩⟩
    · simp at nonempty
    · simpa [ends] using which
    · rcases which with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))

theorem project_names {f : Formula} {v : Nat} (used : v ∈ (project f).distinctVars) :
    v ∈ f.distinctVars ∧ v ∉ selected f := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with stay | new
  · obtain ⟨old,outside⟩ := mem_outside.mp stay
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,b,hl⟩),outside (v,b) hl⟩
  · obtain ⟨ks,hk,hs⟩ := List.mem_flatMap.mp new
    obtain ⟨w,hw,rfl⟩ := mem_keys.mp hk
    have near : v ∈ neighborNames f w := summarize_names hs hl
    exact ⟨(List.mem_filter.mp near).1,fun hv => selected_separate hw hv (neighbor_iff.mp near)⟩

theorem project_fixed {f : Formula} : project f = f ↔ eligible f = [] := by
  constructor
  · intro same
    by_contra live
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil (selected f) (chosen_nonempty live)
    have occurs : v ∈ (project f).distinctVars := by rw [same]; exact (selected_scope hv).1
    exact (project_names occurs).2 hv
  · intro empty
    simp [project,output,selected,empty,keys,TwoTerminal.outsideRows,TwoTerminal.touches]

#print axioms project_fixed
#print axioms selected_separate
#print axioms summarize_exact
#print axioms project_exact
#print axioms project_sat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
