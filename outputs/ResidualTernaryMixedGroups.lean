import ResidualTernaryMixedRelation
import ResidualAffineScopedShorteningNative
import ResidualBinaryFrameOrientationNative

/-! Compile each distinct three-name support once and retain declined groups verbatim. -/
namespace CanonicalResidual.TernaryMixedRelation

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open AffineScopedShortening (Scope labels order3 order3_perm)
open PhaseJoin.AffineClauseVolume (Satisfiable)

abbrev scopeOf := AffineScopedShortening.support

def distinct (s : Scope) : Bool := decide (s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)

theorem distinct_exact (s : Scope) : distinct s = true ↔ s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 :=
  decide_eq_true_iff

def scopes (f : CNF Nat) : List Scope := ((f.filterMap scopeOf).dedup).filter distinct

theorem scopes_mem {f : CNF Nat} {s : Scope} : s ∈ scopes f ↔ distinct s = true ∧ ∃ r ∈ f, scopeOf r = some s := by
  simp only [scopes,List.mem_filter,List.mem_dedup,List.mem_filterMap,and_comm]

def admitted (r : Clause Nat) : Bool := (scopeOf r).any distinct

def groupRows (f : CNF Nat) (s : Scope) : CNF Nat := f.filter fun r => scopeOf r == some s

theorem row_in_group {f : CNF Nat} {s : Scope} {r : Clause Nat} :
    r ∈ groupRows f s ↔ r ∈ f ∧ scopeOf r = some s := by
  simp only [groupRows,List.mem_filter,beq_iff_eq]

theorem support_contains {s : Scope} {r : Clause Nat} (same : scopeOf r = some s)
    {l : Literal Nat} (used : l ∈ r) : l.1 ∈ labels s := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  · simp [AffineScopedShortening.support] at same
  · simp [AffineScopedShortening.support] at same
  · simp [AffineScopedShortening.support] at same
  · have eq : order3 (x.1,y.1,z.1) = s := Option.some.inj same
    rw [← eq,(order3_perm _).mem_iff]
    exact List.mem_map_of_mem used
  · simp [AffineScopedShortening.support] at same

def nameAt (s : Scope) (i : Coordinate) : Nat :=
  if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2

def pointOf (s : Scope) (a : Nat → Bool) : Point := (a s.1,a s.2.1,a s.2.2)

theorem nameAt_read (s : Scope) (a : Nat → Bool) (i : Coordinate) : a (nameAt s i) = reads (pointOf s a) i := by
  fin_cases i <;> rfl

def liftPoint (s : Scope) (p : Point) (v : Nat) : Bool :=
  if v = s.1 then p.1 else if v = s.2.1 then p.2.1 else p.2.2

theorem liftPoint_agrees {s : Scope} (apart : distinct s = true) (a : Nat → Bool) :
    ∀ v ∈ labels s, liftPoint s (pointOf s a) v = a v := by
  obtain ⟨xy,xz,yz⟩ := (distinct_exact s).mp apart
  intro v used
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · simp [liftPoint,pointOf]
  · simp [liftPoint,pointOf,xy.symm]
  · simp [liftPoint,pointOf,xz.symm,yz.symm]

def modelTable (f : CNF Nat) (s : Scope) : Table :=
  points.filter fun p => (groupRows f s).eval (liftPoint s p)

theorem modelTable_exact (f : CNF Nat) {s : Scope} (apart : distinct s = true) (a : Nat → Bool) :
    (modelTable f s).contains (pointOf s a) = true ↔ (groupRows f s).eval a = true := by
  have same : (groupRows f s).eval (liftPoint s (pointOf s a)) = (groupRows f s).eval a := by
    apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    exact liftPoint_agrees apart a v (support_contains (row_in_group.mp hr).2 hl)
  simp [modelTable,points_complete,same]

def relabelRows (s : Scope) (g : CNF Coordinate) : CNF Nat :=
  g.map fun r => r.map fun l => (nameAt s l.1,l.2)

theorem relabelRows_exact (s : Scope) (g : CNF Coordinate) (a : Nat → Bool) :
    (relabelRows s g).eval a = g.eval (reads (pointOf s a)) := by
  have row (r : Clause Coordinate) : Clause.eval a (r.map fun l => (nameAt s l.1,l.2)) =
      r.eval (reads (pointOf s a)) := by
    induction r with
    | nil => rfl
    | cons l r ih => simp only [List.map_cons,Clause.eval_cons,Literal.eval,nameAt_read,ih]
  induction g with
  | nil => rfl
  | cons r g ih =>
    change CNF.eval a ((r.map fun l => (nameAt s l.1,l.2)) :: relabelRows s g) = _
    simp only [CNF.eval_cons,row,ih]

def localState (f : CNF Nat) (s : Scope) : State :=
  let t := modelTable f s
  match mode t with
  | none => ([],groupRows f s)
  | some rhs => (rhs.toList.map (fun b => ⟨labels s,b⟩),relabelRows s (output t rhs))

theorem localState_exact (f : CNF Nat) {s : Scope} (apart : distinct s = true) (a : Nat → Bool) :
    (localState f s).1.Holds a ∧ (localState f s).2.eval a = true ↔ (groupRows f s).eval a = true := by
  let t := modelTable f s
  cases found : mode t with
  | none => simp [localState,show mode (modelTable f s) = none from found,AffineSystem.Holds]
  | some rhs =>
    rw [localState,show mode (modelTable f s) = some rhs from found]
    change AffineSystem.Holds (rhs.toList.map (fun b => ⟨labels s,b⟩)) a ∧
      (relabelRows s (output t rhs)).eval a = true ↔ _
    rw [relabelRows_exact,← modelTable_exact f apart a,output_exact found]
    have holds (b : Bool) : (⟨labels s,b⟩ : AffineEquation Nat).Holds a ↔ parity (pointOf s a) = b := by
      simp [AffineEquation.Holds,labels,parity,pointOf,Bool.add_eq_xor]
    simp only [AffineSystem.Holds,List.forall_mem_map,holds]

def residualRows (f : CNF Nat) : CNF Nat := f.filter fun r => !(admitted r)

def prepare (f : CNF Nat) : State :=
  let groups := (scopes f).map (localState f)
  (groups.flatMap Prod.fst,residualRows f ++ groups.flatMap Prod.snd)

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).1.Holds a ∧ (prepare f).2.eval a = true ↔ f.eval a = true := by
  have affine : (prepare f).1.Holds a ↔ ∀ s ∈ scopes f, (localState f s).1.Holds a := by
    simp only [prepare,AffineSystem.Holds,List.forall_mem_flatMap,List.forall_mem_map]
  have ordinary : (prepare f).2.eval a = true ↔ (residualRows f).eval a = true ∧
      ∀ s ∈ scopes f, (localState f s).2.eval a = true := by
    simp only [prepare,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff,List.forall_mem_map]
  rw [affine,ordinary]
  constructor
  · rintro ⟨es,residual,groups⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    by_cases check : admitted c = true
    · cases h : scopeOf c with
      | none => simp [admitted,h] at check
      | some s =>
        have hs : distinct s = true := by simpa [admitted,h] using check
        have seen : s ∈ scopes f := scopes_mem.mpr ⟨hs,c,used,h⟩
        have localModel := (localState_exact f hs a).mp ⟨es s seen,groups s seen⟩
        exact (CNF.eval_eq_true_iff ..).mp localModel c (row_in_group.mpr ⟨used,h⟩)
    · exact (CNF.eval_eq_true_iff ..).mp residual c (List.mem_filter.mpr ⟨used,by simp [check]⟩)
  · intro model
    have groups (s : Scope) (seen : s ∈ scopes f) := (localState_exact f (scopes_mem.mp seen).1 a).mpr
      ((CNF.eval_eq_true_iff ..).mpr fun c used => (CNF.eval_eq_true_iff ..).mp model c (row_in_group.mp used).1)
    exact ⟨fun s hs => (groups s hs).1,
      (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1,
      fun s hs => (groups s hs).2⟩

def attempt (f : CNF Nat) : Option Bool := BinaryFrameMonomials.SharedProjection.solve f.length (prepare f)

theorem attempt_exact {f : CNF Nat} {b : Bool} (found : attempt f = some b) : b = true ↔ f.Satisfiable :=
  (BinaryFrameMonomials.SharedProjection.solve_exact found).trans (exists_congr (prepare_exact f))

def decideCNF (fallbackCap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt f).elim (BinaryFrameMonomials.SharedProjection.Orientation.decideCNF fallbackCap f) some

theorem decideCNF_exact {fallbackCap : Nat} {f : CNF Nat} {b : Bool} (found : decideCNF fallbackCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases test : attempt f with
  | none => exact BinaryFrameMonomials.SharedProjection.Orientation.decideCNF_exact (by simpa [decideCNF,test] using found)
  | some c => exact attempt_exact (by simpa [decideCNF,test] using found)

theorem decideCNF_retains {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (old : BinaryFrameMonomials.SharedProjection.Orientation.decideCNF fallbackCap f = some b) :
    decideCNF fallbackCap f = some b := by
  cases test : attempt f with
  | none => simpa [decideCNF,test] using old
  | some c =>
    have eq := (attempt_exact test).trans (BinaryFrameMonomials.SharedProjection.Orientation.decideCNF_exact old).symm
    simp [decideCNF,test,Bool.eq_iff_iff.mpr eq]

end CanonicalResidual.TernaryMixedRelation
