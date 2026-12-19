import ResidualPrivateParityProjection
import ResidualJointParityFixed
import AffineRowConsistency

/-! Projection of guarded affine rows with shared internal variables via enabled columns. -/
namespace CanonicalResidual.PhaseJoin.JointParitySpan

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open Cofactor.HornBlock (assemble agreement)
open AffineRows (Eqn Equations)
open PrivateParity (Guard hidden guards exterior guard_frame guard_scope clause_agrees exterior_outside)
open AffinePivotDefect (F₂ bit_cases)
open scoped BigOperators

abbrev Word (rows : Equations) := Fin rows.length → F₂
abbrev Vector := Nat → F₂

private def bit (b : Bool) : F₂ := if b then 1 else 0
private def lift (a : Assignment) : Vector := fun v => bit (a v)
private def decode (z : F₂) : Bool := decide (z = 1)

private theorem bit_add (a b : Bool) : bit (a+b) = bit a+bit b := by
  cases a <;> cases b <;> decide

private theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

private theorem decode_bit (x : F₂) : bit (decode x) = x := by
  rcases bit_cases x with rfl | rfl <;> decide

def rowForm (e : Eqn) : Vector →ₗ[F₂] F₂ := (e.vars.map fun v => LinearMap.proj v).sum

def matrix (rows : Equations) : Vector →ₗ[F₂] Word rows := LinearMap.pi (fun i => rowForm rows[i])

def rhs (rows : Equations) : Word rows := fun i => bit rows[i].rhs

private theorem row_bits (e : Eqn) (a : Assignment) : rowForm e (lift a) = bit (e.vars.map a).sum := by
  unfold rowForm
  generalize e.vars = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.proj_apply,bit_add,ih,lift]

theorem matrix_exact (rows : Equations) (a : Assignment) : matrix rows (lift a) = rhs rows ↔ rows.Holds a := by
  constructor
  · intro eq e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have point : rowForm (rows[i]) (lift a) = bit rows[i].rhs := congrFun eq ⟨i,hi⟩
    exact bit_inj ((row_bits _ a).symm.trans point)
  · intro h
    funext i
    change rowForm rows[i] (lift a) = bit rows[i].rhs
    exact (row_bits _ a).trans (congrArg bit (h rows[i] (List.getElem_mem i.isLt)))

noncomputable def column (rows : Equations) (v : Nat) : Word rows := matrix rows (Pi.single v 1)

private def supported (xs : Finset Nat) : Submodule F₂ Vector where
  carrier := {z | ∀ v ∉ xs, z v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy v hv
    change x v+y v = 0
    rw [hx v hv,hy v hv,zero_add]
  smul_mem' := by
    intro b x hx v hv
    change b*x v = 0
    rw [hx v hv,mul_zero]

private theorem expand {xs : Finset Nat} {z : Vector} (hz : z ∈ supported xs) :
    z = ∑ v ∈ xs, z v • (Pi.single v 1 : Vector) := by
  classical
  funext w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases inside : w ∈ xs
  · rw [Finset.sum_eq_single w]
    · simp
    · intro v _ neq
      simp [Ne.symm neq]
    · exact fun bad => (bad inside).elim
  · rw [show z w = 0 from hz w inside]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have ne : w ≠ v := fun eq => inside (eq ▸ hv)
    simp [ne]

theorem span_exact (rows : Equations) (xs : Finset Nat) (target : Word rows) :
    target ∈ Submodule.span F₂ (column rows '' (↑xs : Set Nat)) ↔
      ∃ z : Vector, (∀ v ∉ xs, z v = 0) ∧ matrix rows z = target := by
  classical
  let reachable := (supported xs).map (matrix rows)
  have same : Submodule.span F₂ (column rows '' (↑xs : Set Nat)) = reachable := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      refine ⟨Pi.single v 1,?_ ,rfl⟩
      intro w outside
      have neq : w ≠ v := fun eq => outside (eq ▸ hv)
      simp [neq]
    · rintro _ ⟨z,hz,rfl⟩
      rw [expand hz,map_sum]
      apply Submodule.sum_mem
      intro v hv
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,hv,rfl⟩)
  rw [same]
  rfl

theorem dual_exact (rows : Equations) (xs : Finset Nat) (target : Word rows) :
    target ∈ Submodule.span F₂ (column rows '' (↑xs : Set Nat)) ↔
      ∀ w : Module.Dual F₂ (Word rows), w target = 1 → ∃ v ∈ xs, w (column rows v) = 1 := by
  constructor
  · intro mem w value
    by_contra absent
    push Not at absent
    have included : Submodule.span F₂ (column rows '' (↑xs : Set Nat)) ≤ LinearMap.ker w := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      exact LinearMap.mem_ker.mpr ((bit_cases _).resolve_right (absent v hv))
    exact one_ne_zero (value.symm.trans (LinearMap.mem_ker.mp (included mem)))
  · intro rule
    by_contra absent
    obtain ⟨w,active,vanishes⟩ := Submodule.exists_dual_map_eq_bot_of_notMem absent inferInstance
    obtain ⟨v,hv,one⟩ := rule w ((bit_cases _).resolve_left active)
    have hit : w (column rows v) ∈ (Submodule.span F₂ (column rows '' (↑xs : Set Nat))).map w :=
      ⟨_,Submodule.subset_span ⟨v,hv,rfl⟩,rfl⟩
    rw [vanishes,Submodule.mem_bot,one] at hit
    exact one_ne_zero hit

noncomputable def enabled (ns : List Nat) (f : CNF Nat) (a : Assignment) : Finset Nat := by
  classical
  exact ns.toFinset.filter (fun v => ∀ g ∈ guards (ns,f), g.1.1 = v → g.2.eval a = true)

theorem enabled_exact (ns : List Nat) (f : CNF Nat) (a : Assignment) (v : Nat) :
    v ∈ enabled ns f a ↔ v ∈ ns ∧ ∀ g ∈ guards (ns,f), g.1.1 = v → g.2.eval a = true := by
  simp only [enabled,Finset.mem_filter,List.mem_toFinset]

def syndrome (rows : Equations) (ns : List Nat) (idle a : Assignment) : Word rows :=
  rhs rows - matrix rows (lift (assemble ns a idle))

theorem guarded_projection (rows : Equations) (ns : List Nat) (f : CNF Nat) (idle a : Assignment)
    (shape : ∀ c ∈ f, (hidden (ns,c)).length ≤ 1)
    (signs : ∀ g ∈ guards (ns,f), g.2.eval a ≠ true → idle g.1.1 = g.1.2) :
    (∃ b : Assignment, AgreesOutside ns b a ∧ rows.Holds b ∧ f.eval b = true) ↔
      (exterior (ns,f)).eval a = true ∧
        syndrome rows ns idle a ∈ Submodule.span F₂ (column rows '' (↑(enabled ns f a) : Set Nat)) := by
  let base := assemble ns a idle
  let xs := enabled ns f a
  have outer {b : Assignment} (same : AgreesOutside ns b a) : (exterior (ns,f)).eval b = (exterior (ns,f)).eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff]
    have agree (c : Clause Nat) (hc : c ∈ exterior (ns,f)) : c.eval b = c.eval a :=
      clause_agrees same (fun _ hl => exterior_outside (List.mem_filter.mp hc).2 hl)
    exact ⟨fun h c hc => (agree c hc).symm.trans (h c hc),fun h c hc => (agree c hc).trans (h c hc)⟩
  have body {b : Assignment} (same : AgreesOutside ns b a) (g : Guard) (hg : g ∈ guards (ns,f)) :
      g.2.eval b = g.2.eval a := clause_agrees same (guard_scope shape hg).2
  constructor
  · rintro ⟨b,same,F,C⟩
    obtain ⟨ext,checked⟩ := (guard_frame shape b).mp C
    refine ⟨(outer same).symm.trans ext,(span_exact _ _ _).mpr ?_⟩
    refine ⟨lift b-lift base,?_,?_⟩
    · intro v off
      have equal : b v = base v := by
        by_cases i : v ∈ ns
        · have fail : ¬ ∀ g ∈ guards (ns,f), g.1.1 = v → g.2.eval a = true := fun h =>
            off ((enabled_exact ns f a v).mpr ⟨i,h⟩)
          push Not at fail
          obtain ⟨g,hg,key,absent⟩ := fail
          have value := (checked g hg).resolve_right (fun h => absent ((body same g hg).symm.trans h))
          have origin := signs g hg absent
          rw [key] at value origin
          simpa [base,assemble,i] using value.trans origin.symm
        · exact (same v i).trans ((agreement ns a idle v i).symm)
      simp [lift,equal]
    · rw [map_sub,(matrix_exact rows b).mpr F]
      rfl
  · rintro ⟨ext,span⟩
    obtain ⟨z,support,sum⟩ := (span_exact _ _ _).mp span
    let b : Assignment := fun v => decode ((lift base+z) v)
    have decodeEq : lift b = lift base+z := funext fun _ => decode_bit _
    have off (v : Nat) (absent : v ∉ xs) : b v = base v := by
      apply bit_inj
      change lift b v = lift base v
      rw [decodeEq,Pi.add_apply,support v absent,add_zero]
    have same : AgreesOutside ns b a := by
      intro v external
      have absent : v ∉ xs := fun h => external ((enabled_exact ns f a v).mp h).1
      exact (off v absent).trans (agreement ns a idle v external)
    refine ⟨b,same,(matrix_exact _ _).mp ?_,(guard_frame shape b).mpr ⟨(outer same).trans ext,?_⟩⟩
    · rw [decodeEq,map_add,sum]
      change matrix rows (lift base) + (rhs rows - matrix rows (lift base)) = rhs rows
      abel
    · intro g hg
      by_cases load : g.2.eval a = true
      · exact Or.inr ((body same g hg).trans load)
      · have absent : g.1.1 ∉ xs := fun h => load (((enabled_exact ns f a g.1.1).mp h).2 g hg rfl)
        have i := (guard_scope shape hg).1
        exact Or.inl ((off _ absent).trans (by simpa [base,assemble,i] using signs g hg load))

theorem guarded_projection_general (rows : Equations) (ns : List Nat) (f : CNF Nat) (a : Assignment)
    (shape : ∀ c ∈ f, (hidden (ns,c)).length ≤ 1) :
    (∃ b : Assignment, AgreesOutside ns b a ∧ rows.Holds b ∧ f.eval b = true) ↔
      ∃ idle : Assignment, (∀ g ∈ guards (ns,f), g.2.eval a ≠ true → idle g.1.1 = g.1.2) ∧
        (exterior (ns,f)).eval a = true ∧
          syndrome rows ns idle a ∈ Submodule.span F₂ (column rows '' (↑(enabled ns f a) : Set Nat)) := by
  constructor
  · rintro ⟨b,agree,H,C⟩
    have pinned (g : Guard) (hg : g ∈ guards (ns,f)) (off : g.2.eval a ≠ true) : b g.1.1 = g.1.2 := by
      have eq := clause_agrees agree (guard_scope shape hg).2
      exact (((guard_frame shape b).mp C).2 g hg).resolve_right (fun yes => off (eq.symm.trans yes))
    exact ⟨b,pinned,(guarded_projection rows ns f b a shape pinned).mp ⟨b,agree,H,C⟩⟩
  · rintro ⟨idle,pinned,ext,span⟩
    exact (guarded_projection rows ns f idle a shape pinned).mpr ⟨ext,span⟩

theorem evaluate_span {q : Cofactor.AffineHorn.Query} (xs : TernaryTable.Sample)
    (shape : ∀ c ∈ q.1.2, (hidden (q.2,c)).length ≤ 1) :
    let a := TernaryTable.assignment xs
    Cofactor.AffineHorn.JointParity.evaluate (q,xs) = some true ↔
      ∃ idle : Assignment, (∀ g ∈ guards (q.2,q.1.2), g.2.eval a ≠ true → idle g.1.1 = g.1.2) ∧
        (exterior (q.2,q.1.2)).eval a = true ∧
          syndrome q.1.1 q.2 idle a ∈ Submodule.span F₂ (column q.1.1 '' (↑(enabled q.2 q.1.2 a) : Set Nat)) := by
  dsimp only
  rw [Cofactor.AffineHorn.JointParity.evaluate_complete shape,Option.some.injEq,Cofactor.project_exact]
  simp only [Cofactor.AffineHorn.original,Bool.and_eq_true,AffineRows.test_exact]
  exact guarded_projection_general q.1.1 q.2 q.1.2 _ shape

end CanonicalResidual.PhaseJoin.JointParitySpan

#print axioms CanonicalResidual.PhaseJoin.JointParitySpan.span_exact
#print axioms CanonicalResidual.PhaseJoin.JointParitySpan.dual_exact
#print axioms CanonicalResidual.PhaseJoin.JointParitySpan.guarded_projection
#print axioms CanonicalResidual.PhaseJoin.JointParitySpan.guarded_projection_general
#print axioms CanonicalResidual.PhaseJoin.JointParitySpan.evaluate_span
