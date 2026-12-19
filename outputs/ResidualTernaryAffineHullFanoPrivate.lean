import ResidualTernaryAffineHullSaturationNative
import ResidualTernaryAffinePatternFanoWidth

/-! Models that fail exactly one omitted clause restrict the support of any learned parity. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

def namesOf (c : Clause Nat) : Names := c.map Prod.fst

def PrivateModel (f : Form) (c : Clause Nat) (a : Assignment) : Prop :=
  c.eval a = false ∧ ∀ d ∈ f, d ≠ c → d.eval a = true

theorem private_satisfies_omission {f todo : Form} {c : Clause Nat} {a : Assignment}
    (privateModel : PrivateModel f c a) (subset : todo ⊆ f) (missing : c ∉ todo) :
    todo.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d used
  exact privateModel.2 d (subset used) (fun eq => missing (eq ▸ used))

private theorem changing_read (ns : Names) {v : Nat} (distinct : ns.Nodup) (used : v ∈ ns)
    (a b : Assignment) (changeAt : a v ≠ b v) (sameOff : ∀ w ≠ v, a w = b w) :
    (ns.map a).sum ≠ (ns.map b).sum := by
  induction ns with
  | nil => exact (List.not_mem_nil used).elim
  | cons w ns ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons,List.sum_cons]
    by_cases here : w = v
    · subst w
      have sameTail : ns.map a = ns.map b :=
        List.map_congr_left (fun x hx => sameOff x (fun eq => absent (eq ▸ hx)))
      rw [sameTail]
      exact fun eq => changeAt (add_right_cancel eq)
    · rw [sameOff w here]
      exact fun eq => ih nodup ((List.mem_cons.mp used).resolve_left (Ne.symm here)) (add_left_cancel eq)

theorem omission_restricts_support {f todo : Form} {c : Clause Nat} (subset : todo ⊆ f)
    (missing : c ∉ todo) (e : Eqn) (reduced : e.vars.Nodup)
    (entails : ∀ a : Assignment, todo.eval a = true → e.Holds a)
    (directions : ∀ v ∉ namesOf c, ∃ a b : Assignment,
      PrivateModel f c a ∧ PrivateModel f c b ∧ a v ≠ b v ∧ ∀ w ≠ v, a w = b w) :
    e.vars ⊆ namesOf c := by
  intro v used
  by_contra outside
  obtain ⟨a,b,pa,pb,changes,off⟩ := directions v outside
  have eA : (e.vars.map a).sum = e.rhs := entails a (private_satisfies_omission pa subset missing)
  have eB : (e.vars.map b).sum = e.rhs := entails b (private_satisfies_omission pb subset missing)
  exact changing_read e.vars reduced used a b changes off (eA.trans eB.symm)

def activeNames : Names := [1,2,3,4,5,6,7]

def signed (line : Names) (s : Bool) : Clause Nat := line.map (·,s)

theorem row_geometry {r : Clause Nat} (used : r ∈ fano) :
    ∃ line ∈ fanoTriples, ∃ s : Bool, r = signed line s := by
  obtain ⟨line,found,hs⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  exact hs.elim (fun h => ⟨line,found,true,h⟩) (fun h => ⟨line,found,false,h⟩)

@[simp] theorem namesOf_signed (line : Names) (s : Bool) : namesOf (signed line s) = line := by
  simp [namesOf,signed,List.map_map,Function.comp_def]

private theorem line_inside : ∀ line ∈ fanoTriples, ∀ v ∈ line, v ∈ activeNames := by decide +kernel

theorem row_inside {c : Clause Nat} (hc : c ∈ fano) : namesOf c ⊆ activeNames := by
  obtain ⟨line,used,s,rfl⟩ := row_geometry hc
  rw [namesOf_signed]
  exact line_inside line used

private theorem line_nonempty : ∀ line ∈ fanoTriples, line ≠ [] := by decide +kernel

private theorem intersection_shape : ∀ L ∈ fanoTriples, ∀ M ∈ fanoTriples, L ≠ M →
    ∃ u ∈ M, u ∈ L ∧ ∃ x ∈ M, x ∉ L ∧ ∃ y ∈ M, y ∉ L ∧ x ≠ y := by
  let check (L M : Names) : Bool := M.any fun u => L.contains u &&
    M.any (fun x => !(L.contains x) && M.any fun y => !(L.contains y) && decide (x ≠ y))
  have table : fanoTriples.all (fun L => fanoTriples.all (fun M => L == M || check L M)) = true := by
    decide +kernel
  intro L hL M hM different
  have found := List.all_eq_true.mp (List.all_eq_true.mp table L hL) M hM
  have witnesses := (Bool.or_eq_true_iff.mp found).resolve_left (fun h => different (beq_iff_eq.mp h))
  simp only [check,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',
    Bool.eq_false_iff,decide_eq_true_eq] at witnesses
  obtain ⟨u,hu,uL,x,hx,xL,y,hy,yL,different⟩ := witnesses
  exact ⟨u,hu,uL,x,hx,fun h => xL (List.contains_iff_mem.mpr h),
    y,hy,fun h => yL (List.contains_iff_mem.mpr h),different⟩

def phase (line : Names) (b : Bool) (extra : Option Nat) : Assignment :=
  fun v => if v ∈ line ∨ extra = some v then b else !b

private theorem signed_hit {line : Names} {b : Bool} {a : Assignment} {v : Nat}
    (hit : v ∈ line) (sign : a v = b) : (signed line b).eval a = true :=
  (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),List.mem_map_of_mem hit,sign⟩

theorem phase_private {line : Names} (used : line ∈ fanoTriples) (s : Bool) (extra : Option Nat) :
    PrivateModel fano (signed line s) (phase line (!s) extra) := by
  refine ⟨?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    simp [phase,hv] at hit
  · intro r hr different
    obtain ⟨M,hM,b,rfl⟩ := row_geometry hr
    by_cases same : line = M
    · subst M
      have other : b = !s := by
        have h : b ≠ s := fun eq => different (by rw [eq])
        cases b <;> cases s <;> simp_all
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (line_nonempty line used)
      exact signed_hit hv (by simp [phase,hv,other])
    · obtain ⟨u,hu,hul,x,hx,hxl,y,hy,hyl,xy⟩ := intersection_shape line used M hM same
      by_cases side : b = !s
      · exact signed_hit hu (by simp [phase,hul,side])
      · have polarity : b = s := by cases b <;> cases s <;> simp_all
        have spare : ∃ v ∈ M, v ∉ line ∧ extra ≠ some v := by
          by_cases taken : extra = some x
          · exact ⟨y,hy,hyl,fun eq => xy (Option.some.inj (taken.symm.trans eq))⟩
          · exact ⟨x,hx,hxl,taken⟩
        obtain ⟨v,hv,outside,notExtra⟩ := spare
        exact signed_hit hv (by simp [phase,outside,notExtra,polarity])

theorem private_exists {r : Clause Nat} (used : r ∈ fano) : ∃ a, PrivateModel fano r a := by
  obtain ⟨line,hl,s,rfl⟩ := row_geometry used
  exact ⟨_,phase_private hl s none⟩

theorem private_directions {r : Clause Nat} (used : r ∈ fano) (v : Nat) (outside : v ∉ namesOf r) :
    ∃ a b : Assignment, PrivateModel fano r a ∧ PrivateModel fano r b ∧
      a v ≠ b v ∧ ∀ w ≠ v, a w = b w := by
  obtain ⟨line,hl,s,rfl⟩ := row_geometry used
  rw [namesOf_signed] at outside
  refine ⟨_,_,phase_private hl s none,phase_private hl s (some v),?_,?_⟩
  · cases s <;> simp [phase,outside]
  · intro w diff
    simp [phase,Ne.symm diff]

theorem fano_omission_support {todo : Form} {r : Clause Nat} (sub : todo ⊆ fano)
    (used : r ∈ fano) (missing : r ∉ todo) {e : Eqn} (reduced : e.vars.Nodup)
    (entails : ∀ a : Assignment, todo.eval a = true → e.Holds a) : e.vars ⊆ namesOf r :=
  omission_restricts_support sub missing e reduced entails (private_directions used)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks
