import ResidualAdaptivePairRowQuotientNative
import BinaryCoreBarrier

namespace CanonicalResidual.BinaryOneHotShortening

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 19500
set_option maxHeartbeats 2500000

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Rows := CNF Nat

def base (f : Rows) : Rows := f.filter fun r => decide (r.length ≤ 2)

def one (o : Oracle) (x y z : Lit) : Bool :=
  ProjectedPins.Shared.check o [x,y.negate,z.negate]

def Exclusive (g : Rows) (x y z : Lit) : Prop :=
  ∃ a : Nat → Bool,g.eval a = true ∧ Literal.eval a x = true ∧
    Literal.eval a y = false ∧ Literal.eval a z = false

def pick (o : Oracle) (x y z : Lit) : Row :=
  if one o x y z then
    if one o y x z then
      if one o z x y then [x,y,z] else [x,y]
    else [x,z]
  else [y,z]

def shorten (o : Oracle) (r : Row) : Row :=
  match r with
  | [x,y,z] => pick o x y z
  | _ => r

def sweep (f : Rows) : Rows :=
  let oracle := build (base f)
  f.map (shorten oracle)

theorem base_width (f : Rows) : ∀ r ∈ base f,r.length ≤ 2 :=
  fun _ h => decide_eq_true_eq.mp (List.mem_filter.mp h).2

private theorem negate_truth (a : Nat → Bool) (x : Lit) :
    Literal.eval a x.negate = !Literal.eval a x := by
  obtain ⟨v,b⟩ := x
  cases b <;> cases h : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,h]

theorem one_exact {g : Rows} (wide : ∀ r ∈ g,r.length ≤ 2) (x y z : Lit) :
    one (build g) x y z = true ↔ Exclusive g x y z := by
  rw [one,pins_exact wide]
  constructor
  · rintro ⟨a,model,pins⟩
    have hx := (Literal.eval_eq_true_iff ..).mpr (pins x (by simp))
    have hy := (Literal.eval_eq_true_iff ..).mpr (pins y.negate (by simp))
    have hz := (Literal.eval_eq_true_iff ..).mpr (pins z.negate (by simp))
    exact ⟨a,model,hx,by simpa only [negate_truth,Bool.not_eq_true'] using hy,
      by simpa only [negate_truth,Bool.not_eq_true'] using hz⟩
  · rintro ⟨a,model,hx,hy,hz⟩
    refine ⟨a,model,fun l used => ?_⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact (Literal.eval_eq_true_iff ..).mp hx
    · exact (Literal.eval_eq_true_iff ..).mp (by simp only [negate_truth,hy,Bool.not_false])
    · exact (Literal.eval_eq_true_iff ..).mp (by simp only [negate_truth,hz,Bool.not_false])

private theorem eval_reorder_left (a : Nat → Bool) (x y z : Lit) :
    Clause.eval a [y,x,z] = Clause.eval a [x,y,z] := by
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false]
  exact Bool.or_left_comm _ _ _

private theorem eval_reorder_right (a : Nat → Bool) (x y z : Lit) :
    Clause.eval a [z,x,y] = Clause.eval a [x,y,z] := by
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false]
  rw [← Bool.or_assoc,Bool.or_comm (Literal.eval a z) (Literal.eval a x),
      Bool.or_assoc,Bool.or_comm (Literal.eval a z) (Literal.eval a y)]

theorem drop_exact {g : Rows} {a : Nat → Bool} {x y z : Lit}
    (baseOK : g.eval a = true) (blocked : ¬ Exclusive g x y z) :
    Clause.eval a [y,z] = Clause.eval a [x,y,z] := by
  cases h : Literal.eval a x <;> cases k : Literal.eval a y <;> cases l : Literal.eval a z <;>
    simp only [Clause.eval_cons,Clause.eval_nil,h,k,l] <;> try rfl
  exact (blocked ⟨a,baseOK,h,k,l⟩).elim

theorem pick_exact {g : Rows} (wide : ∀ r ∈ g,r.length ≤ 2)
    {a : Nat → Bool} (model : g.eval a = true) (x y z : Lit) :
    (pick (build g) x y z).eval a = Clause.eval a [x,y,z] := by
  have ruled {u v w : Lit} (bad : one (build g) u v w = false) : ¬ Exclusive g u v w :=
    fun h => Bool.false_ne_true (bad.symm.trans ((one_exact wide u v w).mpr h))
  by_cases h₁ : one (build g) x y z = true
  · by_cases h₂ : one (build g) y x z = true
    · by_cases h₃ : one (build g) z x y = true
      · simp only [pick,ite_eq_left h₁,ite_eq_left h₂,ite_eq_left h₃]
      · rw [pick,ite_eq_left h₁,ite_eq_left h₂,ite_eq_right h₃]
        exact (drop_exact model (ruled (Bool.eq_false_of_not_eq_true h₃))).trans (eval_reorder_right a x y z)
    · rw [pick,ite_eq_left h₁,ite_eq_right h₂]
      exact (drop_exact model (ruled (Bool.eq_false_of_not_eq_true h₂))).trans (eval_reorder_left a x y z)
  · rw [pick,ite_eq_right h₁]
    exact drop_exact model (ruled (Bool.eq_false_of_not_eq_true h₁))

theorem row_exact {g : Rows} (wide : ∀ r ∈ g,r.length ≤ 2)
    {a : Nat → Bool} (model : g.eval a = true) (r : Row) :
    (shorten (build g) r).eval a = r.eval a := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,more⟩⟩⟩⟩
  all_goals first | rfl | exact pick_exact wide model x y z

theorem row_sublist (o : Oracle) (r : Row) : (shorten o r).Sublist r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,more⟩⟩⟩⟩
  all_goals try exact List.Sublist.refl _
  change (pick o x y z).Sublist [x,y,z]
  unfold pick
  split
  · split
    · split
      · exact List.Sublist.refl _
      · exact (List.Sublist.cons z (List.Sublist.refl ([] : Row))).cons_cons y |>.cons_cons x
    · exact (List.Sublist.cons y (List.Sublist.refl ([z] : Row))).cons_cons x
  · exact (List.Sublist.refl ([y,z] : Row)).cons x

theorem small_row {o : Oracle} {r : Row} (thin : r.length ≤ 2) : shorten o r = r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  all_goals first | rfl | simp at thin

theorem sweep_exact (f : Rows) (a : Nat → Bool) : (sweep f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  have stays (r : Row) (hr : r ∈ base f) : r ∈ sweep f := by
    have h := List.mem_map_of_mem (f := shorten (build (base f))) (List.mem_filter.mp hr).1
    simpa only [small_row (base_width f r hr),sweep] using h
  constructor
  · intro live
    have background : (base f).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp live r (stays r hr)
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have included : shorten (build (base f)) r ∈ sweep f := List.mem_map_of_mem hr
    exact (row_exact (base_width f) background r).symm.trans
      ((CNF.eval_eq_true_iff ..).mp live _ included)
  · intro live
    have background : (base f).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp live r (List.mem_filter.mp hr).1
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨before,used,rfl⟩ := List.mem_map.mp hr
    exact (row_exact (base_width f) background before).trans
      ((CNF.eval_eq_true_iff ..).mp live before used)

def Relative (g : Rows) (x y z : Lit) (a : Nat → Bool) : Prop :=
  g.eval a = true ∧ Clause.eval a [x,y,z] = true

private theorem literal_majority (a b c : Nat → Bool) (x : Lit) :
    Literal.eval (fun v => BoundaryStates.majority (a v) (b v) (c v)) x =
      BoundaryStates.majority (Literal.eval a x) (Literal.eval b x) (Literal.eval c x) := by
  obtain ⟨v,sign⟩ := x
  cases sign <;> cases h : a v <;> cases j : b v <;> cases k : c v <;>
    simp [Literal.eval,BoundaryStates.majority,h,j,k]

theorem all_live_obstructs {g : Rows} {x y z : Lit}
    (a : Exclusive g x y z) (b : Exclusive g y x z) (c : Exclusive g z x y) :
    ¬ BoundaryStates.MajorityClosed (Relative g x y z) := by
  rintro closed
  obtain ⟨a,ha,ax,ay,az⟩ := a
  obtain ⟨b,hb,by',bx,bz⟩ := b
  obtain ⟨c,hc,cz,cx,cy⟩ := c
  have holds := closed a b c
    ⟨ha,by simp [Clause.eval_cons,Clause.eval_nil,ax]⟩
    ⟨hb,by simp [Clause.eval_cons,Clause.eval_nil,by']⟩
    ⟨hc,by simp [Clause.eval_cons,Clause.eval_nil,cz]⟩
  have clause : Clause.eval (fun v => BoundaryStates.majority (a v) (b v) (c v)) [x,y,z] = true := holds.2
  rw [Clause.eval_cons,Clause.eval_cons,Clause.eval_cons,Clause.eval_nil,
    literal_majority a b c x,literal_majority a b c y,literal_majority a b c z] at clause
  simp [BoundaryStates.majority,ax,ay,az,bx,by',bz,cx,cy,cz] at clause

def ProjectedBinary (g : Rows) (x y z : Lit) : Prop :=
  ∃ h : Rows,(∀ r ∈ h,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
    GuardedCoreProjection.Projects h ((g ++ [[x,y,z]]).distinctVars) a ↔ Relative g x y z a

theorem exact_binary_boundary {g : Rows} (wide : ∀ r ∈ g,r.length ≤ 2) (x y z : Lit) :
    ProjectedBinary g x y z ↔
      one (build g) x y z = false ∨ one (build g) y x z = false ∨ one (build g) z x y = false := by
  constructor
  · rintro ⟨h,thin,same⟩
    by_contra impossible
    push Not at impossible
    have xOn := (one_exact wide x y z).mp (Bool.eq_true_of_not_eq_false impossible.1)
    have yOn := (one_exact wide y x z).mp (Bool.eq_true_of_not_eq_false impossible.2.1)
    have zOn := (one_exact wide z x y).mp (Bool.eq_true_of_not_eq_false impossible.2.2)
    apply all_live_obstructs xOn yOn zOn
    intro a b c ma mb mc
    exact (same _).mp (BinaryCoreSummary.projected_majority h _ thin _ _ _
      ((same _).mpr ma) ((same _).mpr mb) ((same _).mpr mc))
  · intro possible
    let row := pick (build g) x y z
    have thin : row.length ≤ 2 := by
      rcases possible with xNo | yNo | zNo
      · simp [row,pick,xNo]
      · cases hx : one (build g) x y z <;> simp [row,pick,hx,yNo]
      · cases hx : one (build g) x y z <;> cases hy : one (build g) y x z <;>
          simp [row,pick,hx,hy,zNo]
    let h := g ++ [row]
    have rowSub : row.Sublist [x,y,z] := row_sublist (build g) [x,y,z]
    have ext (a : Nat → Bool) : h.eval a = true ↔ Relative g x y z a := by
      simp only [h,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true,Relative]
      exact and_congr_right fun model => by rw [pick_exact wide model]
    refine ⟨h,fun r hr => (List.mem_append.mp hr).elim (wide r)
      (fun here => (List.mem_singleton.mp here).symm ▸ thin),fun a => ?_⟩
    constructor
    · rintro ⟨b,model,agree⟩
      have enough (v : Nat) (hv : v ∈ h.vars) : v ∈ (g ++ [[x,y,z]]).distinctVars := by
        obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp hv
        apply CNF.mem_distinctVars.mpr
        rcases List.mem_append.mp hr with prior | newRow
        · exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ prior,bit,lit⟩
        · obtain rfl := List.mem_singleton.mp newRow
          exact CNF.mem_vars.mpr ⟨[x,y,z],List.mem_append_right _ (by simp),bit,rowSub.subset lit⟩
      exact (ext a).mp ((CNF.eval_congr (fun v hv => agree v (enough v hv))).symm.trans model)
    · intro model
      exact ⟨a,(ext a).mpr model,fun _ _ => rfl⟩

#print axioms one_exact
#print axioms row_sublist
#print axioms sweep_exact
#print axioms all_live_obstructs
#print axioms exact_binary_boundary

end CanonicalResidual.BinaryOneHotShortening
