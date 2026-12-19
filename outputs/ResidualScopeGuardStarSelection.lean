import ResidualScopeGuardDiscoveredStarsNative

/-! A private star cover is an exact-one Boolean constraint on the candidate pivots. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection

open Cslib.Logic.PL Cslib.Complexity
open Discovered (base pending star eligible)

def pivots (f : CNF Nat) : List Nat := f.distinctVars.filter (eligible f)

def choices (ps : List Nat) (r : Clause Nat) : List Nat :=
  (r.map Prod.fst).dedup.filter ps.contains

theorem choice_mem {ps : List Nat} {r : Clause Nat} {v : Nat} :
    v ∈ choices ps r ↔ v ∈ ps ∧ CommonPivot.touches v r = true := by
  rw [CommonPivot.touches_iff]
  constructor
  · intro seen
    obtain ⟨inRow,inPivots⟩ := List.mem_filter.mp seen
    obtain ⟨l,used,eq⟩ := List.mem_map.mp (List.mem_dedup.mp inRow)
    exact ⟨List.contains_iff_mem.mp inPivots,l,used,eq⟩
  · rintro ⟨listed,l,used,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map_of_mem used),List.contains_iff_mem.mpr listed⟩

def pairs (names : List Nat) : CNF Nat :=
  names.flatMap fun v => (names.filter fun w => w != v).map fun w => [(v,false),(w,false)]

def rowBoard (names : List Nat) : CNF Nat := (names.map fun v => (v,true)) :: pairs names

def ExactlyOne (names : List Nat) (a : Nat → Bool) : Prop :=
  ∃ v ∈ names, a v = true ∧ ∀ w ∈ names, a w = true → w = v

theorem pairs_exact (names : List Nat) (a : Nat → Bool) :
    (pairs names).eval a = true ↔ ∀ v ∈ names, ∀ w ∈ names, a v = true → a w = true → w = v := by
  constructor
  · intro good v hv w hw onV onW
    by_contra ne
    have row : [(v,false),(w,false)] ∈ pairs names := List.mem_flatMap.mpr
      ⟨v,hv,List.mem_map_of_mem (List.mem_filter.mpr ⟨hw,by simp [ne]⟩)⟩
    have impossible := (CNF.eval_eq_true_iff ..).mp good _ row
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,onV,onW] at impossible
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp hr
    obtain ⟨w,used,rfl⟩ := List.mem_map.mp inside
    obtain ⟨hw,ne⟩ := List.mem_filter.mp used
    have diff : w ≠ v := by simpa only [bne_iff_ne] using ne
    cases onV : a v <;> cases onW : a w <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,onV,onW]
    exact diff (good v hv w hw onV onW)

theorem rowBoard_exact (names : List Nat) (a : Nat → Bool) :
    (rowBoard names).eval a = true ↔ ExactlyOne names a := by
  rw [rowBoard,CNF.eval_cons,Bool.and_eq_true,pairs_exact]
  have positive : Clause.eval a (names.map fun v => (v,true)) = true ↔ ∃ v ∈ names, a v = true := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,used,yes⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact ⟨v,hv,yes⟩
    · rintro ⟨v,hv,yes⟩
      exact ⟨(v,true),List.mem_map_of_mem hv,yes⟩
  rw [positive]
  constructor
  · rintro ⟨⟨v,has,hit⟩,unique⟩
    exact ⟨v,has,hit,fun w hw => unique v has w hw hit⟩
  · rintro ⟨v,has,hit,unique⟩
    exact ⟨⟨v,has,hit⟩,fun u hu w hw onU onW => (unique w hw onW).trans (unique u hu onU).symm⟩

def board (f : CNF Nat) : CNF Nat :=
  let ps := pivots f
  (pending f).flatMap fun r => rowBoard (choices ps r)

def Valid (f : CNF Nat) (a : Nat → Bool) : Prop :=
  ∀ r ∈ pending f, ExactlyOne (choices (pivots f) r) a

theorem board_exact (f : CNF Nat) (a : Nat → Bool) :
    (board f).eval a = true ↔ Valid f a := by
  simp only [board,CNF.eval_flatMap_eq_true_iff,rowBoard_exact,Valid]

theorem board_binary {f : CNF Nat}
    (width : ∀ r ∈ pending f, (choices (pivots f) r).length ≤ 2) : LocalBinary.Binary (board f) := by
  intro c used
  obtain ⟨r,hr,fromRow⟩ := List.mem_flatMap.mp used
  rcases List.mem_cons.mp fromRow with rfl | pair
  · simpa using width r hr
  · obtain ⟨_,_,has⟩ := List.mem_flatMap.mp pair
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp has
    exact le_rfl

def picked (f : CNF Nat) (a : Nat → Bool) : List Nat := (pivots f).filter a

theorem picked_mem {f : CNF Nat} {a : Nat → Bool} {v : Nat} :
    v ∈ picked f a ↔ v ∈ pivots f ∧ a v = true := List.mem_filter

def selected (f : CNF Nat) (a : Nat → Bool) : Distributed.Network :=
  (base f,(picked f a).map (star f))

theorem stars_disjoint {f : CNF Nat} {a : Nat → Bool} (valid : Valid f a)
    {v w : Nat} (onV : v ∈ picked f a) (onW : w ∈ picked f a) (different : w ≠ v) :
    ∀ r ∈ star f v, r ∉ star f w := by
  intro r hr hw
  obtain ⟨used,touchV⟩ := List.mem_filter.mp hr
  have touchW := (List.mem_filter.mp hw).2
  obtain ⟨p,_,_,unique⟩ := valid r used
  have hv := picked_mem.mp onV
  have hw' := picked_mem.mp onW
  have sameV := unique v (choice_mem.mpr ⟨hv.1,touchV⟩) hv.2
  have sameW := unique w (choice_mem.mpr ⟨hw'.1,touchW⟩) hw'.2
  exact different (sameW.trans sameV.symm)

theorem valid_iff_disjoint_cover {f : CNF Nat} {a : Nat → Bool} :
    Valid f a ↔ pending f ⊆ (selected f a).2.flatten ∧
      ∀ v ∈ picked f a, ∀ w ∈ picked f a, w ≠ v → ∀ r ∈ star f v, r ∉ star f w := by
  constructor
  · intro valid
    refine ⟨?_,fun v hv w hw apart => stars_disjoint valid hv hw apart⟩
    intro r hr
    obtain ⟨v,hv,on,_⟩ := valid r hr
    obtain ⟨allowed,hit⟩ := choice_mem.mp hv
    exact List.mem_flatten.mpr ⟨star f v,List.mem_map_of_mem (picked_mem.mpr ⟨allowed,on⟩),
      List.mem_filter.mpr ⟨hr,hit⟩⟩
  · rintro ⟨cover,disjoint⟩ r hr
    obtain ⟨g,listed,member⟩ := List.mem_flatten.mp (cover hr)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp listed
    have vInfo := picked_mem.mp hv
    refine ⟨v,choice_mem.mpr ⟨vInfo.1,(List.mem_filter.mp member).2⟩,vInfo.2,?_⟩
    intro w hw on
    obtain ⟨allowed,hit⟩ := choice_mem.mp hw
    by_contra apart
    exact disjoint v hv w (picked_mem.mpr ⟨allowed,on⟩) apart r member (List.mem_filter.mpr ⟨hr,hit⟩)

theorem selected_exact {f : CNF Nat} {a : Nat → Bool} (valid : Valid f a) (x : Nat → Bool) :
    (Distributed.formula (selected f a)).eval x = f.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Distributed.formula,selected,CNF.eval_eq_true_iff]
  constructor
  · intro yes r used
    cases h : LocalBinary.isBinary r with
    | true => exact yes r (List.mem_append_left _ (List.mem_filter.mpr ⟨used,h⟩))
    | false =>
      have inPending : r ∈ pending f := List.mem_filter.mpr ⟨used,by simp [h]⟩
      obtain ⟨v,witness,on,_⟩ := valid r inPending
      obtain ⟨allowed,touches⟩ := choice_mem.mp witness
      have chosen := picked_mem.mpr ⟨allowed,on⟩
      exact yes r (List.mem_append_right _ (List.mem_flatten.mpr
        ⟨star f v,List.mem_map_of_mem chosen,List.mem_filter.mpr ⟨inPending,touches⟩⟩))
  · intro yes r used
    rcases List.mem_append.mp used with inBase | inGroups
    · exact yes r (List.mem_filter.mp inBase).1
    · obtain ⟨g,listed,hr⟩ := List.mem_flatten.mp inGroups
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp listed
      exact yes r (List.mem_filter.mp (List.mem_filter.mp hr).1).1

private theorem pivot_private {f : CNF Nat} {a : Nat → Bool} (valid : Valid f a) {v : Nat}
    (onV : v ∈ picked f a) : v ∉ Distributed.boundary (selected f a) (star f v) := by
  have good := (List.mem_filter.mp (picked_mem.mp onV).1).2
  intro visible
  rcases (Distributed.boundary_mem.mp visible).2 with baseUse | ⟨t,listed,distinct,live⟩
  · have absent := good
    simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at absent
    have appears : (base f).distinctVars.contains v = true :=
      List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr baseUse)
    have off := absent.1
    rw [appears] at off
    contradiction
  · obtain ⟨w,onW,rfl⟩ := List.mem_map.mp listed
    have diff : w ≠ v := fun h => distinct (h ▸ rfl)
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp live
    have inStar : r ∈ star f v := List.mem_filter.mpr ⟨(List.mem_filter.mp hr).1,
      (CommonPivot.touches_iff v r).mpr ⟨(v,b),lit,rfl⟩⟩
    exact stars_disjoint valid onV onW diff r inStar hr

theorem selected_compiles {f : CNF Nat} {a : Nat → Bool} (width : ∀ r ∈ f, r.length ≤ 3)
    (valid : Valid f a) : (Distributed.compile (selected f a)).isSome = true := by
  apply Distributed.compile_complete (LocalBinary.start_binary f)
  intro g listed
  obtain ⟨v,on,rfl⟩ := List.mem_map.mp listed
  exact Discovered.eligible_private_covered width (List.mem_filter.mp (picked_mem.mp on).1).2
    (pivot_private valid on)

def selectBoard (q : CNF Nat) : Option (CNF Nat) :=
  let s := LocalBinary.saturate q
  if s.2.isEmpty && TwoSAT.solve s.1 then some s.1 else none

theorem selectBoard_model {q g : CNF Nat} (chosen : selectBoard q = some g) :
    q.eval (TwoSAT.assignment g) = true := by
  dsimp only [selectBoard] at chosen
  split at chosen
  · rename_i pass
    have equal := Option.some.inj chosen
    subst g
    simp only [Bool.and_eq_true] at pass
    have empty := List.isEmpty_iff.mp pass.1
    have yes := (TwoSAT.solve_eq_true_iff _).mp pass.2
    have model := TwoSAT.eval_assignment_of_satisfiable yes.1 yes.2
    have preserves := (LocalBinary.saturate_preserves q (TwoSAT.assignment (LocalBinary.saturate q).1)).2
    rw [← preserves]
    simpa [LocalBinary.output,empty] using model
  · contradiction

theorem selectBoard_complete {q : CNF Nat}
    (narrow : (LocalBinary.saturate q).2.isEmpty = true) (sat : q.Satisfiable) :
    (selectBoard q).isSome = true := by
  have empty := List.isEmpty_iff.mp narrow
  have good : (LocalBinary.saturate q).1.Satisfiable := by
    obtain ⟨a,model⟩ := sat
    have eq := (LocalBinary.saturate_preserves q a).2
    exact ⟨a,by simpa [LocalBinary.output,empty,model] using eq⟩
  have hit := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨(LocalBinary.saturate_preserves q (fun _ => false)).1,good⟩
  simp [selectBoard,narrow,hit]

theorem saturated_empty_of_binary {q : CNF Nat} (narrow : LocalBinary.Binary q) :
    (LocalBinary.saturate q).2.isEmpty = true := by
  have empty : (LocalBinary.start q).2 = [] := List.filter_eq_nil_iff.mpr (fun r hr => by
    simp [LocalBinary.isBinary,narrow r hr])
  have fixed : LocalBinary.Fixed (LocalBinary.start q) := by
    intro r hr
    simp [empty] at hr
  have same (n : Nat) : LocalBinary.sweep^[n] (LocalBinary.start q) = LocalBinary.start q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,LocalBinary.sweep_of_fixed fixed]
  simp [LocalBinary.saturate,same,empty]

def solve (f : CNF Nat) : Option Bool :=
  (selectBoard (board f)).bind fun plan => Distributed.solve (selected f (TwoSAT.assignment plan))

theorem solve_exact {f : CNF Nat} {b : Bool} (answer : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : selectBoard (board f) with
  | none => simp [solve,h] at answer
  | some g =>
    have valid := (board_exact f _).mp (selectBoard_model h)
    have got : Distributed.solve (selected f (TwoSAT.assignment g)) = some b := by simpa [solve,h] using answer
    exact (Distributed.solve_exact got).trans (exists_congr fun a => by rw [selected_exact valid a])

theorem solve_complete {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (narrow : (LocalBinary.saturate (board f)).2.isEmpty = true) (supported : ∃ a, Valid f a) :
    (solve f).isSome = true := by
  obtain ⟨a,ok⟩ := supported
  have ready := selectBoard_complete narrow ⟨a,(board_exact f a).mpr ok⟩
  cases h : selectBoard (board f) with
  | none => simp [h] at ready
  | some g =>
    have valid := (board_exact f _).mp (selectBoard_model h)
    have compiled := selected_compiles width valid
    cases built : Distributed.compile (selected f (TwoSAT.assignment g)) with
    | none => simp [built] at compiled
    | some _ => simp [solve,h,Distributed.solve,built]

theorem solve_iff_plan {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (two : ∀ r ∈ pending f, (choices (pivots f) r).length ≤ 2) :
    (solve f).isSome = true ↔ ∃ a, Valid f a := by
  constructor
  · intro answered
    cases h : selectBoard (board f) with
    | none => simp [solve,h] at answered
    | some g => exact ⟨_,(board_exact f _).mp (selectBoard_model h)⟩
  · exact solve_complete width (saturated_empty_of_binary (board_binary two))

theorem solve_declines_of_no_plan {f : CNF Nat} (blocked : ¬ ∃ a, Valid f a) :
    solve f = none := by
  cases h : selectBoard (board f) with
  | none => simp [solve,h]
  | some g => exact (blocked ⟨_,(board_exact f _).mp (selectBoard_model h)⟩).elim

theorem triple_not_binary {u v w : Nat} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    ¬ ∃ q : CNF Nat, LocalBinary.Binary q ∧
      ∀ a, GuardedCoreProjection.Projects q [u,v,w] a ↔ ExactlyOne [u,v,w] a := by
  rintro ⟨q,small,rep⟩
  let one (n t : Nat) : Bool := t == n
  have single (n : Nat) (seen : n ∈ [u,v,w]) : ExactlyOne [u,v,w] (one n) :=
    ⟨n,seen,by simp [one],fun t _ on => beq_iff_eq.mp on⟩
  have a := (rep (one u)).mpr (single u (by simp))
  have b := (rep (one v)).mpr (single v (by simp))
  have c := (rep (one w)).mpr (single w (by simp))
  let m (t : Nat) := BoundaryStates.majority (one u t) (one v t) (one w t)
  have mad : ExactlyOne [u,v,w] m := (rep m).mp
    (BinaryCoreSummary.projected_majority q [u,v,w] small _ _ _ a b c)
  obtain ⟨t,seen,on,_⟩ := mad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl <;>
    simp [m,one,BoundaryStates.majority,uv,uw,vw,Ne.symm uv,Ne.symm uw,Ne.symm vw] at on

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection
