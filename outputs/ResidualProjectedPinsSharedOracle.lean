import ResidualPhaseRelativeBorderPortChainProjectedPinsNative
import ResidualScopeGuardImplicationTableNative

/-! Reuse one binary implication table for all extensions of each retained boundary phase. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes path)
abbrev Reach := GuardImplicationTable.Path

set_option maxHeartbeats 1300000

def compatible (o : Oracle) (l r : Literal Nat) : Bool := !precedes o l r.negate

def check (o : Oracle) (p : Pins) : Bool :=
  !o.1 && p.all (fun l => p.all (compatible o l))

private theorem twice (l : Literal Nat) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem pinned_lit (a : Nat → Bool) (l : Literal Nat) :
    l.eval a = true ↔ a l.1 = l.2 := Literal.eval_eq_true_iff a l

private theorem pair_conflict_of_paths {f : CNF Nat} {l r x : Literal Nat}
    (fromL : Reach f l x) (fromR : Reach f r x.negate) : Reach f l r.negate := by
  have backwards := CNF.reach_negate fromR
  rw [twice] at backwards
  exact fromL.trans backwards

private theorem keep_model {f : CNF Nat} (width : Binary f) {p : Pins}
    (live : f.Satisfiable) (consistent : ∀ (l : Literal Nat), l ∈ p →
      ∀ (r : Literal Nat), r ∈ p → ¬ Reach f l r.negate) :
    ∃ a : Nat → Bool, f.eval a = true ∧ ∀ l ∈ p,a l.1 = l.2 := by
  classical
  obtain ⟨base,wasModel⟩ := live
  let kept (u : Literal Nat) := ∃ l ∈ p,Reach f l u
  have closed {u v : Literal Nat} (on : kept u) (edge : f.Implies u v) : kept v := by
    obtain ⟨l,seen,route⟩ := on
    exact ⟨l,seen,route.tail edge⟩
  have coherent {u : Literal Nat} (on : kept u) (off : kept u.negate) : False := by
    obtain ⟨l,hl,fromL⟩ := on
    obtain ⟨r,hr,fromR⟩ := off
    exact consistent l hl r hr (pair_conflict_of_paths fromL fromR)
  let a (v : Nat) := if kept (v,true) then true else if kept (v,false) then false else base v
  have reads {u : Literal Nat} (on : kept u) : a u.1 = u.2 := by
    rcases u with ⟨v,b⟩
    cases b
    · have absent : ¬ kept (v,true) := fun h => coherent on h
      simp [a,on,absent]
    · simp [a,on]
  have keeps_old (u : Literal Nat) (off : ¬ kept u.negate) (yes : base u.1 = u.2) :
      a u.1 = u.2 := by
    by_cases on : kept u
    · exact reads on
    · rcases u with ⟨v,b⟩
      cases b <;> simp_all [a,Std.Sat.Literal.negate]
  refine ⟨a,?_,fun l seen => reads ⟨l,seen,.refl⟩⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp wasModel c used)
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases changed : kept l.negate
  · have short := width c used
    have partner : ∃ r ∈ c,∀ x ∈ c,x = l ∨ x = r := by
      rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
      · simp at hl
      · obtain rfl := List.mem_singleton.mp hl
        exact ⟨l,by simp,by simp⟩
      · rcases List.mem_pair.mp hl with rfl | rfl
        · exact ⟨y,by simp,by simp⟩
        · exact ⟨x,by simp,by simp [or_comm]⟩
      · simp at short
    obtain ⟨r,hr,all⟩ := partner
    have edge : f.Implies l.negate r :=
      ⟨c,used,by rwa [twice],hr,by simpa only [twice] using all⟩
    exact ⟨r,hr,reads (closed changed edge)⟩
  · exact ⟨l,hl,keeps_old l changed yes⟩

private theorem check_exact {f : CNF Nat} (width : Binary f) (p : Pins) :
    check (build f) p = true ↔ viable f p = true := by
  rw [viable_exact width]
  constructor
  · intro ready
    obtain ⟨notDead,pairs⟩ := Bool.and_eq_true_iff.mp ready
    have alive : f.Satisfiable := by
      by_contra no
      have dead : (build f).1 = true := (GuardImplicationTable.conflict_exact width).mpr no
      simp [dead] at notDead
    apply keep_model width alive
    intro l hl r hr route
    have bad : precedes (build f) l (Std.Sat.Literal.negate r) = true := by
      have known : path (build f).2 l (Std.Sat.Literal.negate r) = true :=
        (GuardImplicationTable.path_exact f l _).mpr route
      simp [precedes,known]
    have ok := List.all_eq_true.mp (List.all_eq_true.mp pairs l hl) r hr
    simp [compatible,bad] at ok
  · rintro ⟨a,model,pins⟩
    have notDead : (build f).1 ≠ true := fun no =>
      (GuardImplicationTable.conflict_exact width).mp no ⟨a,model⟩
    refine Bool.and_eq_true_iff.mpr ⟨by simpa using notDead,?_⟩
    apply List.all_eq_true.mpr
    intro l hl
    apply List.all_eq_true.mpr
    intro r hr
    rw [compatible,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro denied
    let y : Literal Nat := r
    have opposite := (GuardImplicationTable.precedes_exact width l y.negate).mp denied a model
      ((pinned_lit a l).mpr (pins l hl))
    exact (holds_negate a y).mp ((pinned_lit a y.negate).mp opposite) (pins r hr)

theorem pairwise_extend {f : CNF Nat} (width : Binary f) (p : Pins) :
    check (build f) p = viable f p :=
  Bool.eq_iff_iff.mpr (check_exact width p)

def extend (o : Oracle) (l : Literal Nat) (p : Pins) : Bool :=
  compatible o l l && p.all (compatible o l)

theorem extend_exact {f : CNF Nat} (width : Binary f) {l : Literal Nat} {p : Pins}
    (old : viable f p = true) :
    extend (build f) l p = viable f (l :: p) := by
  apply Bool.eq_iff_iff.mpr
  rw [← pairwise_extend width]
  rw [← pairwise_extend width] at old
  obtain ⟨live,tail⟩ := Bool.and_eq_true_iff.mp old
  have symmetry (x y : Literal Nat) :
      compatible (build f) x y = true → compatible (build f) y x = true := by
    intro first
    rw [compatible,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro second
    have forward := (GuardImplicationTable.precedes_exact width y x.negate).mp second
    have back : GuardAnchorOrder.Precedes f x y.negate := by
      intro a model hx
      by_contra no
      have hy : a y.1 = y.2 := by
        by_contra absent
        exact no ((pinned_lit a y.negate).mpr ((holds_negate a y).mpr absent))
      exact (holds_negate a x).mp ((pinned_lit a x.negate).mp (forward a model ((pinned_lit a y).mpr hy)))
        ((pinned_lit a x).mp hx)
    have bad := (GuardImplicationTable.precedes_exact width x y.negate).mpr back
    simp [compatible,bad] at first
  constructor
  · intro next
    obtain ⟨self,cross⟩ := Bool.and_eq_true_iff.mp next
    refine Bool.and_eq_true_iff.mpr ⟨live,?_⟩
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    rcases List.mem_cons.mp hx with sameX | pastX
    · subst x
      rcases List.mem_cons.mp hy with rfl | hy
      · exact self
      · exact List.all_eq_true.mp cross y hy
    · rcases List.mem_cons.mp hy with sameY | pastY
      · subst y
        exact symmetry _ _ (List.all_eq_true.mp cross x pastX)
      · exact List.all_eq_true.mp (List.all_eq_true.mp tail x pastX) y pastY
  · intro all
    have top := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l List.mem_cons_self
    exact top

abbrev Request := Oracle × Nat

def seed (o : Oracle) : Candidates := if o.1 then [] else [[]]

def next (o : Oracle) (v : Nat) (rows : Candidates) : Candidates :=
  (rows.filter (extend o (v,false))).map ((v,false)::·) ++
  (rows.filter (extend o (v,true))).map ((v,true)::·)

def step (q : Request) (previous : Option Candidates) (v : Nat) : Option Candidates :=
  previous.bind fun rows => fit q.2 (next q.1 v rows)

def run (q : Request) (ns : List Nat) : Option Candidates :=
  ns.reverse.foldl (step q) (fit q.2 (seed q.1))

theorem seed_eq (f : CNF Nat) (width : Binary f) : seed (build f) = ProjectedPins.seed f := by
  have seen := pairwise_extend width []
  change (! (build f).1 && ([] : Pins).all _) = _ at seen
  simp only [List.all_nil,Bool.and_true] at seen
  rw [seed,ProjectedPins.seed,← seen]
  cases (build f).1 <;> rfl

theorem next_eq {f : CNF Nat} (width : Binary f) (v : Nat) (rows : Candidates)
    (live : ∀ p ∈ rows,viable f p = true) :
    next (build f) v rows = ProjectedPins.next f v rows := by
  unfold next ProjectedPins.next children
  rw [List.filter_append,List.filter_map,List.filter_map]
  congr 2 <;> apply List.filter_congr <;> intro r used <;> exact extend_exact width (live r used)

theorem run_cons (q : Request) (v : Nat) (ns : List Nat) :
    run q (v::ns) = step q (run q ns) v := by simp [run,List.foldl_append]

theorem run_eq {f : CNF Nat} (width : Binary f) (cap : Nat) (ns : List Nat) :
    run (build f,cap) ns = ProjectedPins.run (f,cap) ns := by
  induction ns with
  | nil => simp only [run,ProjectedPins.run,List.reverse_nil,List.foldl_nil,seed_eq f width]
  | cons v vs ih =>
    rw [run_cons,ProjectedPins.run_cons,ih]
    cases hit : ProjectedPins.run (f,cap) vs with
    | none => rfl
    | some rows =>
      have shapes := (ProjectedPins.run_some width hit).1
      have seen (p : Pins) (used : p ∈ rows) : viable f p = true := by
        rw [shapes] at used
        obtain ⟨a,model,eq⟩ := (projection_exact width _ _).mp used
        apply (viable_exact width _).mpr
        refine ⟨a,model,?_⟩
        intro l hl
        rw [eq] at hl
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
        rfl
      change fit cap (next (build f) v rows) = fit cap (ProjectedPins.next f v rows)
      rw [next_eq width v rows seen]

theorem run_shape {q : Request} {ns : List Nat} {rows : Candidates} (hit : run q ns = some rows) :
    rows.length ≤ q.2 ∧ ∀ p ∈ rows,p.map Prod.fst = ns := by
  induction ns generalizing rows with
  | nil =>
    obtain ⟨rfl,cap⟩ := fit_some hit
    refine ⟨cap,?_⟩
    unfold seed
    split <;> simp
  | cons v vs ih =>
    rw [run_cons] at hit
    cases prior : run q vs with
    | none => simp [step,prior] at hit
    | some kept =>
      have result : fit q.2 (next q.1 v kept) = some rows := by simpa [step,prior] using hit
      obtain ⟨rfl,cap⟩ := fit_some result
      refine ⟨cap,fun p hp => ?_⟩
      rcases List.mem_append.mp hp with low | high
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp low
        simp [(ih prior).2 r (List.mem_filter.mp hr).1]
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp high
        simp [(ih prior).2 r (List.mem_filter.mp hr).1]

/-- Count compatibility lookups when neither the self-check nor a tail check short-circuits. -/
def extensionBudget (rows : Candidates) : Nat := 2 * (rows.map (fun p => p.length + 1)).sum

theorem extension_budget {q : Request} {ns : List Nat} {rows : Candidates} (hit : run q ns = some rows) :
    extensionBudget rows ≤ 2 * q.2 * (ns.length + 1) := by
  obtain ⟨cap,shape⟩ := run_shape hit
  have len (r : Pins) (used : r ∈ rows) : r.length = ns.length := by
    simpa only [List.length_map] using congrArg List.length (shape r used)
  have exactSum : (rows.map (fun p => p.length + 1)).sum = rows.length * (ns.length + 1) := by
    have same : rows.map (fun p => p.length + 1) = rows.map (fun _ => ns.length + 1) :=
      List.map_congr_left (fun r hr => congrArg (· + 1) (len r hr))
    rw [same,List.map_const',List.sum_replicate_nat]
  rw [extensionBudget,exactSum,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
