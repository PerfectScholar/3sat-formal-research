import ResidualGuardedParityCutSymbolic
import AffineProjectionBlowup

/-! Exact visible-only summaries may need wide clauses or exponentially many clauses. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.Lower

open Cslib.Logic.PL
open AffinePivotDefect (F₂ bit_cases)
open Cofactor (Assignment)

def BoardHolds {V : Type} [AddCommGroup V] [Module F₂ V]
    (rows : List ((V →ₗ[F₂] F₂) × F₂)) (x : V) : Prop := ∀ p ∈ rows, p.1 x = p.2

theorem exponential {n : Nat} (many : 2 ≤ n)
    (rows : List (AffineProjectionBlowup.Row n × F₂)) (clauses : List (AffineProjectionBlowup.Clause n))
    (exactOn : ∀ x : AffineProjectionBlowup.Word n,
      (BoardHolds rows x ∧ AffineProjectionBlowup.Holds clauses x) ↔
        ∃ pick carry, AffineProjectionBlowup.ordinaryHolds
          (AffineProjectionBlowup.valuation x pick carry) (AffineProjectionBlowup.encoding n)) :
    (∀ p ∈ rows, p = 0) ∧ 3^n ≤ clauses.length * 2^n := by
  open AffineProjectionBlowup in
  have equivalent (x : Word n) := (exactOn x).trans (small_encoding_projects x)
  have trivial : ∀ p ∈ rows, p = 0 := by
    intro p hp
    have r : p.1 = 0 := AffineProjectionBlowup.no_nonzero_constant_row many p.1 p.2
      (fun x hit => ((equivalent x).mpr hit).1 p hp)
    let i : Fin n := ⟨0,by omega⟩
    let y : AffineProjectionBlowup.Word n := fun _ => AffineProjectionBlowup.both
    have rhs := ((equivalent y).mpr ⟨i,rfl⟩).1 p hp
    rw [r] at rhs
    exact Prod.ext r (by simpa using rhs.symm)
  refine ⟨trivial,AffineProjectionBlowup.clauses_times_cube_bound clauses ?_⟩
  intro x
  exact ⟨fun ok => (equivalent x).mp ⟨fun p hp => by rw [trivial p hp]; rfl,ok⟩,
    fun yes => ((equivalent x).mpr yes).2⟩

abbrev Word (m : Nat) := Fin m → F₂
abbrev Clause (m : Nat) := List ((Word m →ₗ[F₂] F₂) × F₂)

def Accepts {m : Nat} (cs : List (Clause m)) (x : Word m) : Prop :=
  ∀ c ∈ cs, ∃ l ∈ c, l.1 x = l.2

theorem punctured_clause {m : Nat} (cs : List (Clause m))
    (exactOn : ∀ x : Word m, Accepts cs x ↔ x ≠ 0) :
    ∃ c ∈ cs, m ≤ c.length := by
  classical
  have rejects : ¬ Accepts cs (0 : Word m) := fun ok => (exactOn 0).mp ok rfl
  unfold Accepts at rejects
  push Not at rejects
  obtain ⟨c,hc,no⟩ := rejects
  let read : Word m →ₗ[F₂] (Fin c.length → F₂) := LinearMap.pi (fun i => ((c.get i).1))
  have inj : Function.Injective read := by
    intro a b same
    by_contra different
    have zeros : read (a-b) = 0 := by rw [map_sub,same,sub_self]
    obtain ⟨l,hl,yes⟩ := (exactOn (a-b)).mpr (sub_ne_zero.mpr different) c hc
    obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp hl
    let j : Fin c.length := ⟨i,inside⟩
    have atZero : l.1 (a-b) = 0 := by
      have z : (c.get j).1 (a-b) = 0 := congrFun zeros j
      simpa only [List.get_eq_getElem,j,eq] using z
    exact no l hl ((map_zero l.1).trans (atZero.symm.trans yes))
  have bound := Fintype.card_le_of_injective read inj
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at bound
  refine ⟨c,hc,?_⟩
  by_contra h
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge h))

def twoClauses : CNF Nat := [[(4,true),(0,true),(1,true)],[(4,false),(2,true),(3,true)]]

def asAssignment (x : Word 4) : Assignment :=
  fun v => if h : v < 4 then decide (x ⟨v,h⟩ = 1) else false

theorem two_clauses_project (x : Word 4) :
    (∃ b : Bool, twoClauses.eval (Function.update (asAssignment x) 4 b) = true) ↔ x ≠ 0 := by
  have shown (b : Bool) :
      twoClauses.eval (Function.update (asAssignment x) 4 b) = true ↔
        (b = true ∨ x 0 = 1 ∨ x 1 = 1) ∧ (b = false ∨ x 2 = 1 ∨ x 3 = 1) := by
    simp [twoClauses,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_eq_true,asAssignment]
  constructor
  · rintro ⟨b,sat⟩ nil
    have yes := (shown b).mp sat
    cases b <;> simp [nil] at yes
  · intro nonzero
    have one : ∃ i : Fin 4, x i = 1 := by
      by_contra! no
      exact nonzero (funext fun i => (bit_cases (x i)).resolve_right (no i))
    obtain ⟨i,hit⟩ := one
    have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases index with rfl | rfl | rfl | rfl
    · exact ⟨false,(shown false).mpr ⟨.inr (.inl hit),.inl rfl⟩⟩
    · exact ⟨false,(shown false).mpr ⟨.inr (.inr hit),.inl rfl⟩⟩
    · exact ⟨true,(shown true).mpr ⟨.inl rfl,.inr (.inl hit)⟩⟩
    · exact ⟨true,(shown true).mpr ⟨.inl rfl,.inr (.inr hit)⟩⟩

theorem two_clauses_require_four (cs : List (Clause 4))
    (exactOn : ∀ x : Word 4, Accepts cs x ↔
      ∃ b : Bool, twoClauses.eval (Function.update (asAssignment x) 4 b) = true) :
    ∃ c ∈ cs, 4 ≤ c.length :=
  punctured_clause cs fun x => (exactOn x).trans (two_clauses_project x)

theorem mixed_two_clauses_require_four
    (rows : List ((Word 4 →ₗ[F₂] F₂) × F₂)) (cs : List (Clause 4))
    (exactOn : ∀ x : Word 4, (BoardHolds rows x ∧ Accepts cs x) ↔
      ∃ b : Bool, twoClauses.eval (Function.update (asAssignment x) 4 b) = true) :
    (∀ p ∈ rows, p = 0) ∧ ∃ c ∈ cs, 4 ≤ c.length := by
  have exactMixed (x : Word 4) := (exactOn x).trans (two_clauses_project x)
  have trivial : ∀ p ∈ rows, p = 0 := by
    intro p hp
    let u : Word 4 := Pi.single 0 1
    let v : Word 4 := Pi.single 1 1
    have uNe : u ≠ 0 := fun h => by simpa [u] using congrFun h (0 : Fin 4)
    have vNe : v ≠ 0 := fun h => by simpa [v] using congrFun h (1 : Fin 4)
    have bothNe : u+v ≠ 0 := fun h => by
      have h10 : (0 : Fin 4) ≠ 1 := by decide
      simpa [u,v,h10] using congrFun h (0 : Fin 4)
    have const (x : Word 4) (nonzero : x ≠ 0) := ((exactMixed x).mpr nonzero).1 p hp
    have atSum := const (u+v) bothNe
    rw [map_add,const u uNe,const v vNe,AffineBatchProjection.add_self_zero] at atSum
    have rowZero : p.1 = 0 := by
      apply LinearMap.ext
      intro x
      by_cases h : x = 0
      · simp [h]
      · exact (const x h).trans atSum.symm
    exact Prod.ext rowZero atSum.symm
  refine ⟨trivial,punctured_clause cs fun x => ?_⟩
  exact ⟨fun ok => (exactMixed x).mp ⟨fun p hp => by rw [trivial p hp]; rfl,ok⟩,
    fun yes => ((exactMixed x).mpr yes).2⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.Lower

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.Lower.exponential
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.Lower.two_clauses_require_four
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Symbolic.Lower.mixed_two_clauses_require_four
