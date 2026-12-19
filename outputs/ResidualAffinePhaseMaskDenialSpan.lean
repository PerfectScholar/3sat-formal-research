import ResidualAffinePhaseMaskPairHalf

/-! A live denial supplies a complete list of relative affine consequences by subset sums. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open PairHalf (holds_cons)

def value (e : Eqn) (a : Assignment) : Bool := (e.vars.map a).sum + e.rhs

theorem value_zero (e : Eqn) (a : Assignment) : value e a = false ↔ e.Holds a := by
  unfold value AffineEquation.Holds
  cases (e.vars.map a).sum <;> cases e.rhs <;> decide

theorem value_one (e : Eqn) (a : Assignment) : value e a = true ↔ ¬ e.Holds a := by
  rw [← value_zero, Bool.not_eq_false]

def xorRow (e r : Eqn) : Eqn := ⟨e.vars ++ r.vars,e.rhs + r.rhs⟩

theorem value_xor (e r : Eqn) (a : Assignment) : value (xorRow e r) a = value e a + value r a := by
  simp only [value,xorRow,List.map_append,List.sum_append]
  ac_rfl

theorem value_mix (e : Eqn) (a b c : Assignment) :
    value e (fun v => a v + b v + c v) = value e a + value e b + value e c := by
  simp only [value,List.sum_map_add]
  cases (e.vars.map a).sum <;> cases (e.vars.map b).sum <;> cases (e.vars.map c).sum <;> cases e.rhs <;> rfl

private theorem eq_of_zero_iff {x y : Bool} (equiv : x = false ↔ y = false) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem consequence_of_one {F : Equations} {p e : Eqn} (live : XORSAT.Satisfiable (p::F))
    (imp : ∀ a : Assignment, F.Holds a → p.Holds a → e.Holds a) :
    (∀ a : Assignment, F.Holds a → e.Holds a) ∨
    (∀ a : Assignment, F.Holds a → (p.Holds a ↔ e.Holds a)) := by
  by_cases always : ∀ a : Assignment, F.Holds a → e.Holds a
  · exact Or.inl always
  · push Not at always
    obtain ⟨y,yF,offE⟩ := always
    obtain ⟨x,hx⟩ := live
    obtain ⟨onP,xF⟩ := (holds_cons ..).mp hx
    have onE := imp x xF onP
    have offP : ¬ p.Holds y := fun on => offE (imp y yF on)
    refine Or.inr (fun a aF => ⟨imp a aF,fun aE => ?_⟩)
    by_contra aOff
    let mix : Assignment := fun v => a v + y v + x v
    have model : F.Holds mix := AffineWidthTwo.mix3 aF yF xF
    have gotP : p.Holds mix := by
      apply (value_zero p _).mp
      rw [value_mix,(value_one ..).mpr aOff,(value_one ..).mpr offP,(value_zero ..).mpr onP]
      rfl
    have missingE : ¬ e.Holds mix := by
      apply (value_one e _).mp
      rw [value_mix,(value_zero ..).mpr aE,(value_one ..).mpr offE,(value_zero ..).mpr onE]
      rfl
    exact missingE (imp mix model gotP)

def sums : Equations → Equations
  | [] => [⟨[],false⟩]
  | e::es => let tail := sums es; tail ++ tail.map (xorRow e)

theorem sums_count (rows : Equations) : (sums rows).length = 2^rows.length := by
  induction rows with
  | nil => rfl
  | cons e es ih =>
    simp only [sums,List.length_append,List.length_map,List.length_cons,ih,pow_succ,Nat.mul_two]

theorem sums_represent {F D : Equations} {e : Eqn} (live : XORSAT.Satisfiable (D ++ F))
    (imp : ∀ a : Assignment, F.Holds a → D.Holds a → e.Holds a) :
    ∃ g ∈ sums D, ∀ a : Assignment, F.Holds a → value g a = value e a := by
  induction D generalizing F with
  | nil =>
    refine ⟨⟨[],false⟩,List.mem_cons_self,fun a base => ?_⟩
    exact ((value_zero e a).mpr (imp a base (by simp [AffineSystem.Holds]))).symm
  | cons p ds ih =>
    have history (a : Assignment) : AffineSystem.Holds ((p::ds) ++ F) a ↔ AffineSystem.Holds (ds ++ p::F) a := by
      simp only [List.cons_append,holds_cons,holds_append]
      tauto
    obtain ⟨m,hm⟩ := live
    have shifted : XORSAT.Satisfiable (ds ++ p::F) := ⟨m,(history m).mp hm⟩
    have values (a : Assignment) (base : AffineSystem.Holds (p::F) a)
        (localRows : AffineSystem.Holds ds a) : e.Holds a := by
      obtain ⟨pinned,old⟩ := (holds_cons ..).mp base
      exact imp a old ((holds_cons ..).mpr ⟨pinned,localRows⟩)
    obtain ⟨g,used,matchOn⟩ := ih shifted values
    have pLive : XORSAT.Satisfiable (p::F) := ⟨m,((holds_append ..).mp ((history m).mp hm)).2⟩
    have agree (a : Assignment) (base : F.Holds a) (on : p.Holds a) : (xorRow g e).Holds a := by
      apply (value_zero ..).mp
      rw [value_xor,matchOn a ((holds_cons ..).mpr ⟨on,base⟩)]
      cases value e a <;> rfl
    rcases consequence_of_one pLive agree with always | tracks
    · refine ⟨g,List.mem_append_left _ used,fun a base => ?_⟩
      have zero := (value_zero ..).mpr (always a base)
      rw [value_xor] at zero
      have same (x y : Bool) : x + y = false → x = y := by cases x <;> cases y <;> decide
      exact same _ _ zero
    · refine ⟨xorRow p g,List.mem_append_right _ (List.mem_map_of_mem used),fun a base => ?_⟩
      have eq : value p a = value (xorRow g e) a := eq_of_zero_iff
        ((value_zero ..).trans ((tracks a base).trans (value_zero ..).symm))
      rw [value_xor,eq,value_xor]
      cases value g a <;> cases value e a <;> rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
