import ResidualScopeGuardMiddleCutNative
import ResidualScopeGuardMiddleCutConvergence

/-! Every private selector in the #453 encoding can retain all three phases. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Barrier

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorChain (Lit)
open GuardManyChains (original first last link block carry selector)

def pair (i : Nat) : Anchors := ((first i,true),(last i,true))

def trial (f : CNF Nat) (i : Nat) : Trial := ((GuardManyChains.encode f).1,pair i)

def middleEverywhere (a : Nat → Bool) (v : Nat) : Bool :=
  if v%3 = 0 then a (v/3) else decide (v%3 = 2)

def modified (a : Nat → Bool) (i : Nat) (l r : Bool) : Nat → Bool :=
  writePhase (pair i) (middleEverywhere a) l r

private theorem first_ne_last (i j : Nat) : first i ≠ last j := by unfold first last; omega
private theorem original_ne_first (v i : Nat) : original v ≠ first i := by unfold original first; omega
private theorem original_ne_last (v i : Nat) : original v ≠ last i := by unfold original last; omega

private theorem different_first {i j : Nat} (different : i ≠ j) : first i ≠ first j := by
  intro h
  apply different
  unfold first at h
  omega

private theorem different_last {i j : Nat} (different : i ≠ j) : last i ≠ last j := by
  intro h
  apply different
  unfold last at h
  omega

@[simp] theorem middle_first (a : Nat → Bool) (i : Nat) : middleEverywhere a (first i) = false := by
  have phase : first i % 3 = 1 := by unfold first; omega
  simp [middleEverywhere,phase]

@[simp] theorem middle_last (a : Nat → Bool) (i : Nat) : middleEverywhere a (last i) = true := by
  have phase : last i % 3 = 2 := by unfold last; omega
  simp [middleEverywhere,phase]

@[simp] theorem middle_original (a : Nat → Bool) (v : Nat) : middleEverywhere a (original v) = a v := by
  have residue : original v % 3 = 0 := by unfold original; omega
  have division : original v / 3 = v := by unfold original; omega
  simp [middleEverywhere,residue,division]

@[simp] theorem modified_first (a : Nat → Bool) (i : Nat) (l r : Bool) : modified a i l r (first i) = l := by
  cases l <;> simp [modified,writePhase,pair,bit]

@[simp] theorem modified_last (a : Nat → Bool) (i : Nat) (l r : Bool) : modified a i l r (last i) = r := by
  cases r <;> simp [modified,writePhase,pair,bit,Function.update_of_ne,Ne.symm (first_ne_last i i)]

@[simp] theorem modified_original (a : Nat → Bool) (i : Nat) (l r : Bool) : GuardManyChains.restrict (modified a i l r) = a := by
  funext v
  simp [GuardManyChains.restrict,modified,writePhase,pair,Function.update_of_ne,original_ne_first,original_ne_last]

private theorem modified_other (a : Nat → Bool) {i j : Nat} (different : j ≠ i) (l r : Bool) :
    modified a i l r (first j) = false ∧ modified a i l r (last j) = true := by
  have left := different_first different
  have right := different_last different
  simp [modified,writePhase,pair,Function.update_of_ne,left,right,first_ne_last,Ne.symm (first_ne_last i j)]

theorem touches_block (i j : Nat) (r c : Clause Nat) (found : c ∈ block (r,j)) :
    touches (pair i) c = decide (j = i) := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at found
  by_cases h : j = i
  · subst j
    rcases found with rfl | rfl | rfl | rfl <;> simp [touches,pair,link,CommonPivot.touches]
  · have left := different_first h
    have right := different_last h
    rcases found with rfl | rfl | rfl | rfl <;>
      simp [touches,pair,link,CommonPivot.touches,carry,h,left,right,first_ne_last,Ne.symm (first_ne_last i j),
        original_ne_first,original_ne_last]

theorem incident_exact {f : CNF Nat} {r : Clause Nat} {i : Nat} (chosen : (r,i) ∈ f.zipIdx) (c : Clause Nat) :
    c ∈ incident (trial f i) ↔ c ∈ block (r,i) := by
  constructor
  · intro hc
    obtain ⟨emitted,touched⟩ := List.mem_filter.mp hc
    obtain ⟨⟨q,j⟩,used,h⟩ := List.mem_flatMap.mp emitted
    have sameIdx : j = i := of_decide_eq_true ((touches_block i j q c h).symm.trans touched)
    subst j
    have sameRow : q = r := Option.some.inj
      ((List.mem_zipIdx_iff_getElem?.mp used).symm.trans (List.mem_zipIdx_iff_getElem?.mp chosen))
    exact sameRow ▸ h
  · intro used
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(r,i),chosen,used⟩,
      (touches_block i i r c used).trans (by simp)⟩

private theorem binary_rows_hold {a : Nat → Bool} {q : Clause Nat × Nat}
    (atMiddle : a (first q.2) = false ∧ a (last q.2) = true)
    {c : Clause Nat} (found : c ∈ block q) (small : c.length ≤ 2) : c.eval a = true := by
  rcases q with ⟨r,i⟩
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · simp [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,atMiddle.1,atMiddle.2]
  · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,atMiddle.1]
  · simp at small
  · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,atMiddle.2]

private theorem frame_models {f : CNF Nat} {a : Nat → Bool}
    (each : ∀ q ∈ f.zipIdx, (a (first q.2) = false ∧ a (last q.2) = true) ∨ (block q).eval a = true) :
    (GuardFactor.frame (GuardManyChains.encode f).1).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨seen,short⟩ := List.mem_filter.mp used
  obtain ⟨q,hq,hc⟩ := List.mem_flatMap.mp seen
  exact (each q hq).elim (fun h => binary_rows_hold h hc (of_decide_eq_true short))
    (fun yes => (CNF.eval_eq_true_iff ..).mp yes c hc)

theorem binary_frame_unrestricted (f : CNF Nat) (a : Nat → Bool) :
    (GuardFactor.frame (GuardManyChains.encode f).1).eval (middleEverywhere a) = true ∧ GuardManyChains.restrict (middleEverywhere a) = a := by
  refine ⟨frame_models (fun ⟨_,i⟩ _ => Or.inl ⟨middle_first a i,middle_last a i⟩),?_⟩
  funext v
  exact middle_original a v

theorem phase_condition {f : CNF Nat} {x y z : Lit} {i : Nat} (chosen : ([x,y,z],i) ∈ f.zipIdx)
    (a : Nat → Bool) (l r : Bool) : (sectionAt (trial f i) l r).eval (middleEverywhere a) = true ↔
      match l,r with
      | true,true => x.eval a = true
      | false,true => y.eval a = true
      | false,false => z.eval a = true
      | true,false => False := by
  rw [section_eval]
  change (incident (trial f i)).eval (modified a i l r) = true ↔ _
  have localEval : (incident (trial f i)).eval (modified a i l r) = (block ([x,y,z],i)).eval (modified a i l r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,incident_exact chosen]
  rw [localEval,GuardManyChains.block_exact,modified_first,modified_last,modified_original]
  rfl

def literalValues (x y z : Lit) (l m r : Bool) (v : Nat) : Bool :=
  if v = x.1 then bit x l else if v = y.1 then bit y m else bit z r

private theorem eval_bit {a : Nat → Bool} {l : Lit} {b : Bool} (set : a l.1 = bit l b) : l.eval a = b := by
  rcases l with ⟨v,s⟩
  cases b <;> cases s <;> simp_all [bit,Literal.eval]

theorem literalValues_exact (x y z : Lit) (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1) (l m r : Bool) :
    x.eval (literalValues x y z l m r) = l ∧
    y.eval (literalValues x y z l m r) = m ∧ z.eval (literalValues x y z l m r) = r := by
  exact ⟨eval_bit (by simp [literalValues]),eval_bit (by simp [literalValues,Ne.symm xy]),
    eval_bit (by simp [literalValues,Ne.symm xz,Ne.symm yz])⟩

theorem all_local_profiles {f : CNF Nat} {x y z : Lit} {i : Nat} (chosen : ([x,y,z],i) ∈ f.zipIdx)
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1) (l m r : Bool) :
    ∃ a : Nat → Bool, (GuardFactor.frame (GuardManyChains.encode f).1).eval a = true ∧
      (sectionAt (trial f i) true true).eval a = l ∧
      (sectionAt (trial f i) false true).eval a = m ∧
      (sectionAt (trial f i) false false).eval a = r := by
  let b := literalValues x y z l m r
  obtain ⟨left,mid,right⟩ := literalValues_exact x y z xy xz yz l m r
  refine ⟨middleEverywhere b,(binary_frame_unrestricted f b).1,?_,?_,?_⟩
  · exact Bool.eq_iff_iff.mpr ((phase_condition chosen b true true).trans (by rw [left]))
  · exact Bool.eq_iff_iff.mpr ((phase_condition chosen b false true).trans (by rw [mid]))
  · exact Bool.eq_iff_iff.mpr ((phase_condition chosen b false false).trans (by rw [right]))

theorem none_removable {f : CNF Nat} (shape : f.IsExactThreeDistinct) {i : Nat} (live : i < f.length) :
    removable (trial f i) = false := by
  have loc : (f[i],i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem live)
  obtain ⟨x,y,z,eq,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp (shape f[i] (List.getElem_mem live))
  have chosen : ([x,y,z],i) ∈ f.zipIdx := by simpa only [eq] using loc
  obtain ⟨a,frameModel,earlyNo,midYes,lateNo⟩ := all_local_profiles chosen xy xz yz false true false
  let p := trial f i
  let background := GuardFactor.frame (exterior p)
  have narrow : ∀ c ∈ background,c.length ≤ 2 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have frame : background.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨source,short⟩ := List.mem_filter.mp used
    have full : c ∈ GuardFactor.frame (GuardManyChains.encode f).1 := List.mem_filter.mpr ⟨(List.mem_filter.mp source).1,short⟩
    exact (CNF.eval_eq_true_iff ..).mp frameModel _ full
  apply Bool.eq_false_iff.mpr
  intro accepted
  have premise := (Bool.and_eq_true_iff.mp accepted).2
  have options := ((covered_exact narrow (prepare p)).mp premise).2.2.2 a frame midYes
  exact options.elim (fun early => Bool.false_ne_true (earlyNo.symm.trans early))
    (fun late => Bool.false_ne_true (lateNo.symm.trans late))

theorem candidates_encoded (f : CNF Nat) : candidates (GuardManyChains.encode f) = (List.range f.length).map pair := by
  simp [candidates,GuardManyChains.encode,GuardManyChains.chains,GuardManyChains.singleton,selector,anchors,pair,List.filter_append,
    List.filter_map,List.map_map,Function.comp_def]

theorem normalize_encoded {f : CNF Nat} (shape : f.IsExactThreeDistinct) : normalize (GuardManyChains.encode f) = (GuardManyChains.encode f).1 := by
  have all : ∀ q ∈ schedule (GuardManyChains.encode f), add (GuardManyChains.encode f).1 q = (GuardManyChains.encode f).1 := by
    intro q used
    have present : q ∈ candidates (GuardManyChains.encode f) := (List.mem_flatMap.mp used).choose_spec.2
    rw [candidates_encoded] at present
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp present
    have no : removable ((GuardManyChains.encode f).1,pair i) = false := none_removable shape (List.mem_range.mp inside)
    simp [add,no]
  have loop (xs : List Anchors) (fixed : ∀ q ∈ xs, add (GuardManyChains.encode f).1 q = (GuardManyChains.encode f).1) :
      xs.foldl add (GuardManyChains.encode f).1 = (GuardManyChains.encode f).1 := by
    induction xs with
    | nil => rfl
    | cons q rest ih =>
      rw [List.foldl_cons,fixed q List.mem_cons_self]
      exact ih fun t ht => fixed t (List.mem_cons_of_mem _ ht)
  exact loop _ all

private theorem frame_with_modified_block {f : CNF Nat} {r : Clause Nat} {i : Nat}
    (chosen : (r,i) ∈ f.zipIdx) (a : Nat → Bool) (l u : Bool)
    (satisfied : (block (r,i)).eval (modified a i l u) = true) :
    (GuardFactor.frame (GuardManyChains.encode f).1).eval (modified a i l u) = true := by
  apply frame_models
  rintro ⟨q,j⟩ used
  by_cases equal : j = i
  · subst j
    have sameRow : q = r := Option.some.inj
      ((List.mem_zipIdx_iff_getElem?.mp used).symm.trans (List.mem_zipIdx_iff_getElem?.mp chosen))
    subst q
    exact Or.inr satisfied
  · exact Or.inl (modified_other a equal l u)

def middleRow (i : Nat) (y : Lit) : Clause Nat := [(first i,true),(last i,false),carry y]

private theorem carry_eval (a : Nat → Bool) (l : Lit) : (carry l).eval a = l.eval (GuardManyChains.restrict a) := rfl

theorem encoded_row_fixed {f : CNF Nat} {x y z : Lit} {i : Nat} (chosen : ([x,y,z],i) ∈ f.zipIdx)
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1) :
    LocalBinary.tryRow (GuardFactor.frame (GuardManyChains.encode f).1) (middleRow i y) = none := by
  let b := GuardFactor.frame (GuardManyChains.encode f).1
  let h : Lit := (first i,true)
  let t : Lit := (last i,false)
  let m := carry y
  change LocalBinary.tryRow b [h,t,m] = none
  have width : LocalBinary.Binary b := fun _ used => of_decide_eq_true (List.mem_filter.mp used).2
  have atMiddle : LocalBinary.probe b h t m = true := by
    let a := literalValues x y z false true false
    have ym := (literalValues_exact x y z xy xz yz false true false).2.1
    have frame := binary_frame_unrestricted f a
    apply (LocalBinary.probe_iff width h t m).mpr
    refine ⟨middleEverywhere a,frame.1,?_,?_,?_⟩
    · simp [h,Literal.eval]
    · simp [t,Literal.eval]
    · exact (carry_eval _ _).trans (frame.2.symm ▸ ym)
  have atLate : LocalBinary.probe b h m t = true := by
    let a := literalValues x y z false false true
    have ribs := literalValues_exact x y z xy xz yz false false true
    have blockOK : (block ([x,y,z],i)).eval (modified a i false false) = true := by
      rw [GuardManyChains.block_exact,modified_first,modified_last,modified_original]
      exact ribs.2.2
    apply (LocalBinary.probe_iff width h m t).mpr
    refine ⟨modified a i false false,frame_with_modified_block chosen a false false blockOK,?_,?_,?_⟩
    · simp [h,Literal.eval]
    · simpa only [m,carry_eval,modified_original] using ribs.2.1
    · simp [t,Literal.eval]
  have atEarly : LocalBinary.probe b t m h = true := by
    let a := literalValues x y z true false false
    have ribs := literalValues_exact x y z xy xz yz true false false
    have blockOK : (block ([x,y,z],i)).eval (modified a i true true) = true := by
      rw [GuardManyChains.block_exact,modified_first,modified_last,modified_original]
      exact ribs.1
    apply (LocalBinary.probe_iff width t m h).mpr
    refine ⟨modified a i true true,frame_with_modified_block chosen a true true blockOK,?_,?_,?_⟩
    · simp [t,Literal.eval]
    · simpa only [m,carry_eval,modified_original] using ribs.2.1
    · simp [h,Literal.eval]
  simp [LocalBinary.tryRow,LocalBinary.shorten,atMiddle,atLate,atEarly]

theorem encoded_start_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    LocalBinary.Fixed (LocalBinary.start (GuardManyChains.encode f).1) := by
  intro c used
  obtain ⟨present,wide⟩ := List.mem_filter.mp used
  obtain ⟨⟨r,i⟩,chosen,emitted⟩ := List.mem_flatMap.mp present
  obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp (shape r (List.fst_mem_of_mem_zipIdx chosen))
  simp only [block,GuardManyChains.middle,List.getD_cons_succ,List.getD_cons_zero,
    List.mem_cons,List.not_mem_nil,or_false] at emitted
  rcases emitted with rfl | rfl | rfl | rfl
  · simp [LocalBinary.isBinary,link] at wide
  · simp [LocalBinary.isBinary] at wide
  · exact encoded_row_fixed chosen xy xz yz
  · simp [LocalBinary.isBinary] at wide

theorem encoded_saturation_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    LocalBinary.saturate (GuardManyChains.encode f).1 = LocalBinary.start (GuardManyChains.encode f).1 := by
  unfold LocalBinary.saturate
  rw [Function.iterate_fixed (LocalBinary.sweep_of_fixed (encoded_start_fixed shape))]

theorem solve_declines_encoded {f : CNF Nat} (shape : f.IsExactThreeDistinct) (live : f ≠ []) :
    solve (GuardManyChains.encode f) = none := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f live
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp hr
  have chosen : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
  have emitted : middleRow i (GuardManyChains.middle r) ∈ (GuardManyChains.encode f).1 :=
    List.mem_flatMap.mpr ⟨(r,i),chosen,by simp [block,middleRow]⟩
  have pending : middleRow i (GuardManyChains.middle r) ∈ (LocalBinary.start (GuardManyChains.encode f).1).2 :=
    List.mem_filter.mpr ⟨emitted,rfl⟩
  have still : (LocalBinary.start (GuardManyChains.encode f).1).2.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro done
    have empty := List.isEmpty_iff.mp done
    simp [empty] at pending
  simp [solve,normalize_encoded shape,LocalBinary.tryBinary,encoded_saturation_fixed shape,LocalBinary.finishBinary,still]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Barrier
