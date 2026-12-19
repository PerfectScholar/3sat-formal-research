import AffinePlaneCoordinates
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! An independent common set of coordinates permits one exact binary formula. -/
namespace AffinePlaneCoordinates

open AffinePivotDefect
open Cslib.Logic.PL

variable {V : Type} [AddCommGroup V] [Module F₂ V] [DecidableEq V]

abbrev Axis (axes : Finset V) := ↥(↑axes : Set V)

omit [DecidableEq V] in
theorem extend_evaluations {axes : Finset V} (indep : Independent axes) (a : Axis axes → F₂) :
    ∃ f : V →ₗ[F₂] F₂, ∀ i : Axis axes, f i.val = a i := by
  let b := Module.Basis.span indep
  let S := Submodule.span F₂ (Set.range (fun i : Axis axes => i.val))
  obtain ⟨C,complement⟩ := S.exists_isCompl
  let g : S →ₗ[F₂] F₂ := b.constr F₂ a
  refine ⟨g.comp (S.projectionOnto C complement),fun i => ?_⟩
  calc
    (g.comp (S.projectionOnto C complement)) i.val =
        (g.comp (S.projectionOnto C complement)) (b i : V) := by
          rw [show (b i : V) = i.val from Module.Basis.coe_span_apply indep i]
    _ = g (b i) := by rw [LinearMap.comp_apply,Submodule.projectionOnto_apply_left]
    _ = a i := Module.Basis.constr_basis _ _ _ _

structure Presented (axes : Finset V) where
  body : AffinePivotDefect.Clause V
  first : Axis axes
  second : Axis axes
  within : ∀ l ∈ body, l.1 = 0 ∨ l.1 ∈ triangle first.val second.val

def bit (b : Bool) : F₂ := if b then 1 else 0

def asBool (v : F₂) : Bool := v == 1

theorem bit_asBool (v : F₂) : bit (asBool v) = v := by
  rcases bit_cases v with rfl | rfl <;> decide

theorem asBool_bit (v : Bool) : asBool (bit v) = v := by
  cases v <;> decide

def readPair (x y : V) (p : Bool × Bool) (v : V) : F₂ :=
  if v = 0 then 0 else if v = x then bit p.1 else if v = y then bit p.2 else bit p.1 + bit p.2

theorem readPair_exact (f : V →ₗ[F₂] F₂) {x y v : V} (covered : v = 0 ∨ v ∈ triangle x y) :
    readPair x y (asBool (f x),asBool (f y)) v = f v := by
  unfold readPair
  split
  · rename_i zero
    simp [zero]
  · split
    · rename_i same
      simp [same,bit_asBool]
    · split
      · rename_i same
        simp [same,bit_asBool]
      · rename_i nonzero nx ny
        have sum : v = x+y := by simpa [triangle,nonzero,nx,ny] using covered
        simp [sum,bit_asBool]

def words : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

theorem all_words (p : Bool × Bool) : p ∈ words := by
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> decide

def rejectWord {axes : Finset V} (r : Presented axes) (p : Bool × Bool) : Bool :=
  !(r.body.any fun l => readPair r.first.val r.second.val p l.1 == l.2)

def forbidWord {α : Type} (i j : α) (p : Bool × Bool) : Cslib.Logic.PL.Clause α :=
  [(i,!p.1),(j,!p.2)]

theorem forbidWord_false {α : Type} (a : α → Bool) (i j : α) (p : Bool × Bool) :
    (forbidWord i j p).eval a = false ↔ (a i,a j) = p := by
  obtain ⟨x,y⟩ := p
  cases hi : a i <;> cases hj : a j <;> cases x <;> cases y <;>
    simp [forbidWord,Clause.eval_cons,Literal.eval,hi,hj]

def encodePlane {axes : Finset V} (r : Presented axes) : CNF (Axis axes) :=
  (words.filter (rejectWord r)).map (forbidWord r.first r.second)

theorem reject_matching {axes : Finset V} (r : Presented axes) (f : V →ₗ[F₂] F₂) :
    rejectWord r (asBool (f r.first.val),asBool (f r.second.val)) = true ↔
      ¬ ∃ l ∈ r.body, f l.1 = l.2 := by
  rw [rejectWord,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  simp only [beq_iff_eq]
  constructor
  · rintro absent ⟨l,hl,yes⟩
    exact absent ⟨l,hl,(readPair_exact f (r.within l hl)).trans yes⟩
  · rintro absent ⟨l,hl,yes⟩
    exact absent ⟨l,hl,(readPair_exact f (r.within l hl)).symm.trans yes⟩

theorem encodePlane_exact {axes : Finset V} (r : Presented axes) (f : V →ₗ[F₂] F₂) :
    (encodePlane r).eval (fun i => asBool (f i.val)) = true ↔ ∃ l ∈ r.body, f l.1 = l.2 := by
  classical
  let a (i : Axis axes) := asBool (f i.val)
  let p := (a r.first,a r.second)
  constructor
  · intro fits
    by_contra failed
    have rejected : rejectWord r p = true := (reject_matching r f).mpr failed
    have included : forbidWord r.first r.second p ∈ encodePlane r :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨all_words p,rejected⟩)
    have bad := (forbidWord_false a r.first r.second p).mpr rfl
    exact Bool.false_ne_true (bad.symm.trans ((CNF.eval_eq_true_iff ..).mp fits _ included))
  · intro original
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    cases ev : (forbidWord r.first r.second w).eval a with
    | true => rfl
    | false =>
      have same : p = w := (forbidWord_false ..).mp ev
      have bad : rejectWord r p = true := same.symm ▸ (List.mem_filter.mp hw).2
      exact (((reject_matching r f).mp bad) original).elim

def encodePlanes {axes : Finset V} (rows : List (Presented axes)) : CNF (Axis axes) :=
  rows.flatMap encodePlane

omit [Module F₂ V] in
theorem encodePlanes_width {axes : Finset V} (rows : List (Presented axes)) :
    ∀ c ∈ encodePlanes rows, c.length ≤ 2 := by
  intro c hc
  obtain ⟨r,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
  exact Nat.le_refl 2

omit [Module F₂ V] in
theorem encodePlanes_count {axes : Finset V} (rows : List (Presented axes)) :
    (encodePlanes rows).length ≤ 4 * rows.length := by
  have localCount (r : Presented axes) : (encodePlane r).length ≤ 4 := by
    change (encodePlane r).length ≤ words.length
    rw [encodePlane,List.length_map]
    exact List.length_filter_le ..
  induction rows with
  | nil => simp [encodePlanes]
  | cons r rs ih =>
    have head := localCount r
    change (rs.flatMap encodePlane).length ≤ 4 * rs.length at ih
    change ((r::rs).flatMap encodePlane).length ≤ 4 * (r::rs).length
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem encodePlanes_sat {axes : Finset V} (indep : Independent axes) (rows : List (Presented axes)) :
    (encodePlanes rows).Satisfiable ↔ ∃ f : V →ₗ[F₂] F₂, Satisfied (rows.map Presented.body) f := by
  have exactness (f : V →ₗ[F₂] F₂) :
      (encodePlanes rows).eval (fun i => asBool (f i.val)) = true ↔
        Satisfied (rows.map Presented.body) f := by
    rw [CNF.eval_eq_true_iff]
    simp only [encodePlanes,List.forall_mem_flatMap,Satisfied,List.forall_mem_map]
    exact ⟨fun h r hr => (encodePlane_exact r f).mp ((CNF.eval_eq_true_iff ..).mpr (h r hr)),
      fun h r hr => (CNF.eval_eq_true_iff ..).mp ((encodePlane_exact r f).mpr (h r hr))⟩
  constructor
  · rintro ⟨a,accepted⟩
    obtain ⟨f,reads⟩ := extend_evaluations indep (bit ∘ a)
    have same : (fun i : Axis axes => asBool (f i.val)) = a := by
      funext i
      rw [reads i,Function.comp_apply,asBool_bit]
    exact ⟨f,(exactness f).mp (same.symm ▸ accepted)⟩
  · rintro ⟨f,accepted⟩
    exact ⟨_,(exactness f).mpr accepted⟩

theorem solve_planes_exact {axes : Finset V} (indep : Independent axes) (rows : List (Presented axes)) :
    Cslib.Complexity.TwoSAT.solve (encodePlanes rows) = true ↔
      ∃ f : V →ₗ[F₂] F₂, Satisfied (rows.map Presented.body) f := by
  rw [Cslib.Complexity.TwoSAT.solve_eq_true_iff,and_iff_right (encodePlanes_width rows)]
  exact encodePlanes_sat indep rows

theorem simultaneous_binary_formula {planes : Finset (Finset V)} {f : ClauseSet V}
    (wellFormed : ∀ P ∈ planes, IsPlane P)
    (fits : ∀ r ∈ f, ∃ P ∈ planes, ∀ l ∈ r, l.1 = 0 ∨ l.1 ∈ P)
    (yes : Realizable planes) :
    ∃ (axes : Finset V) (out : CNF (Axis axes)), Independent axes ∧
      (∀ c ∈ out, c.length ≤ 2) ∧ (out.Satisfiable ↔ ∃ a : V →ₗ[F₂] F₂, Satisfied f a) := by
  classical
  obtain ⟨axes,indep,each⟩ := yes
  have prepare (r : AffinePivotDefect.Clause V) (hr : r ∈ f) :
      ∃ entry : Presented axes, entry.body = r := by
    obtain ⟨P,hP,hits⟩ := fits r hr
    obtain ⟨pair,inside,chosen,two⟩ := each P hP
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp two
    have hx : x ∈ axes := chosen (by simp)
    have hy : y ∈ axes := chosen (by simp)
    have spanEq : span ({x,y} : Finset V) = span P := pair_spans_plane (wellFormed P hP) inside two
    have eq : triangle x y = P := plane_eq_of_span_eq
      ⟨x,y,plane_nonzero (wellFormed P hP) (inside (by simp)),
        plane_nonzero (wellFormed P hP) (inside (by simp)),ne,rfl⟩
      (wellFormed P hP) ((span_triangle x y).trans spanEq)
    exact ⟨⟨r,⟨x,hx⟩,⟨y,hy⟩,fun l hl => by simpa only [eq] using hits l hl⟩,rfl⟩
  choose entry same using prepare
  let rows := f.attach.map fun r => entry r.val r.property
  have original : rows.map Presented.body = f := by
    simp [rows,List.map_map,Function.comp_def,same]
  refine ⟨axes,encodePlanes rows,indep,encodePlanes_width rows,?_⟩
  rw [encodePlanes_sat indep,original]

end AffinePlaneCoordinates
