import ResidualScopeAffineSamplesNative
import ResidualTernaryAffineHomogeneousHullProjection
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextNative

/-! Complete an explicit partial relation on an arbitrary finite list of Boolean names. -/
namespace CanonicalResidual.WideRelativeCompletion

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table Names Words value)
open ScopeConsistency (Word)
open PhaseJoin
open AffineAbsorption (State)

namespace EvenExport
export CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
  (exportEven exportEven_exact exportEven_length exportEven_poly privateNames undouble visible)
end EvenExport

namespace BinarySummary
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (hull hull_shape hull_count hull_poly row_yes_exact)
end BinarySummary

abbrev Request := Table × Words

def pins (ns : Names) (w : Word) : Clause Nat := ns.map fun v => (v,value ns w v)

def binary (t : Table) : CNF Nat := BinarySummary.hull t.1 (t.2.map (pins t.1))

def affine (t : Table) : XORSAT.System :=
  EvenExport.exportEven (ScopeAffineSamples.board [t])

def candidate (t : Table) : State := (affine t,binary t)

def check (s : State) (ns : Names) (w : Word) : Bool :=
  AffineRows.test s.1 (value ns w) && s.2.eval (value ns w)

def compile (q : Request) : Option State :=
  let s := candidate q.1
  if q.2.all (fun w => !(check s q.1.1 w)) then some s else none

def Scoped (ns : Names) (s : State) : Prop :=
  (∀ e ∈ s.1,e.vars ⊆ ns) ∧ (∀ c ∈ s.2,c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ ns)

def Fits (q : Request) (s : State) : Prop :=
  (∀ w ∈ q.1.2,check s q.1.1 w = true) ∧ (∀ w ∈ q.2,check s q.1.1 w = false)

set_option maxHeartbeats 1600000

theorem check_exact (s : State) (ns : Names) (w : Word) :
    check s ns w = true ↔ s.1.Holds (value ns w) ∧ s.2.eval (value ns w) = true := by
  simp only [check,Bool.and_eq_true,AffineRows.test_exact]

theorem binary_clause {t : Table} {c : Clause Nat}
    (shape : c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ t.1) :
    c ∈ binary t ↔ ∀ w ∈ t.2,c.eval (value t.1 w) = true := by
  unfold binary BinarySummary.hull
  rw [List.mem_filter,BinaryCoreSummary.catalog_spec _ _,and_iff_right shape]
  simp only [List.all_eq_true,List.forall_mem_map,pins,BinarySummary.row_yes_exact shape.2]

theorem binary_shape (t : Table) : ∀ c ∈ binary t,c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ t.1 :=
  BinarySummary.hull_shape _ _

theorem binary_length (t : Table) :
    (binary t).length ≤ 1 + 2 * t.1.length + 4 * t.1.length ^ 2 :=
  BinarySummary.hull_count _ _

theorem affine_exact (t : Table) (a : Nat → Bool) :
    (affine t).Holds a ↔ ScopeAffineSamples.AffineReads t a := by
  rw [affine,EvenExport.exportEven_exact]
  change (∃ b : Nat → Bool,(ScopeAffineSamples.board [t]).Holds b ∧
    ∀ v,b (ScopeAffineSamples.visible v) = a v) ↔ _
  rw [ScopeAffineSamples.board_exact]
  simp

private theorem board_labels (t : Table) {x : Nat} (h : x ∈ XORSAT.labels (ScopeAffineSamples.board [t])) :
    (∃ v ∈ t.1,x = ScopeAffineSamples.visible v) ∨ x % 2 = 1 := by
  obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp h
  simp [ScopeAffineSamples.board] at he
  change e ∈ (⟨(ScopeAffineSamples.positions t (fun _ => true)).map (ScopeAffineSamples.coefficient 0),true⟩ ::
    t.1.map (ScopeAffineSamples.equationAt t 0) : XORSAT.System) at he
  rcases List.mem_cons.mp he with rfl | rest
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    right
    unfold ScopeAffineSamples.coefficient
    omega
  · obtain ⟨v,vs,rfl⟩ := List.mem_map.mp rest
    change x ∈ ScopeAffineSamples.visible v :: _ at hx
    rcases List.mem_cons.mp hx with code | local_
    · exact .inl ⟨v,vs,code⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp local_
      right
      unfold ScopeAffineSamples.coefficient
      omega

theorem affine_shape (t : Table) : ∀ e ∈ affine t,e.vars ⊆ t.1 := by
  intro e he v hv
  let src := ScopeAffineSamples.board [t]
  change e ∈ (AffineRows.project src (EvenExport.privateNames src)).map EvenExport.undouble at he
  obtain ⟨old,prior,rfl⟩ := List.mem_map.mp he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  have fromBoard := (AffineRows.project_board src (EvenExport.privateNames src) old prior).subset hx
  rcases board_labels t fromBoard with ⟨w,hw,rfl⟩ | odd
  · simpa [ScopeAffineSamples.visible] using hw
  · have hidden : x ∈ EvenExport.privateNames src :=
      List.mem_filter.mpr ⟨fromBoard,by simp [odd]⟩
    exact (AffineRows.project_omits src _ hidden old prior hx).elim

theorem affine_length (t : Table) : (affine t).length ≤ 1 + t.1.length := by
  exact (EvenExport.exportEven_length _).trans (by
    simp [ScopeAffineSamples.board,ScopeAffineSamples.block,Nat.add_comm])

theorem candidate_scoped (t : Table) : Scoped t.1 (candidate t) :=
  ⟨affine_shape t,binary_shape t⟩

theorem candidate_positive (t : Table) {w : Word} (used : w ∈ t.2) :
    check (candidate t) t.1 w = true := by
  apply (check_exact ..).mpr
  refine ⟨(affine_exact ..).mpr (ScopeAffineSamples.row_affine used),?_⟩
  exact (CNF.eval_eq_true_iff ..).mpr fun c h =>
    ((binary_clause (binary_shape t c h)).mp h) w used

theorem candidate_implies {t : Table} {s : State} (shape : Scoped t.1 s)
    (positive : ∀ w ∈ t.2,check s t.1 w = true) (a : Nat → Bool)
    (member : (candidate t).1.Holds a ∧ (candidate t).2.eval a = true) :
    s.1.Holds a ∧ s.2.eval a = true := by
  have yes (w : Word) (used : w ∈ t.2) := (check_exact ..).mp (positive w used)
  refine ⟨?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  · intro e h
    exact ScopeAffineSamples.equation_transfer ((affine_exact ..).mp member.1) e
      (shape.1 e h) (fun w hw => (yes w hw).1 e h)
  · intro c h
    have kept := (binary_clause (shape.2 c h)).mpr fun w hw =>
      (CNF.eval_eq_true_iff ..).mp (yes w hw).2 c h
    exact (CNF.eval_eq_true_iff ..).mp member.2 c kept

theorem compile_fits {q : Request} {s : State} (found : compile q = some s) :
    s = candidate q.1 ∧ Scoped q.1.1 s ∧ Fits q s := by
  by_cases check : (q.2.all fun w => !(WideRelativeCompletion.check (candidate q.1) q.1.1 w)) = true
  · have eq : candidate q.1 = s := Option.some.inj (by simpa only [compile,check,ite_true] using found)
    subst s
    refine ⟨rfl,candidate_scoped _,fun w hw => candidate_positive _ hw,?_⟩
    intro w hw
    simpa using (List.all_eq_true.mp check w hw)
  · have failed : compile q = none := by simp only [compile,ite_eq_right check]
    rw [failed] at found
    contradiction

theorem compile_domain (q : Request) : (compile q).isSome = true ↔
    ∃ s,Scoped q.1.1 s ∧ Fits q s := by
  constructor
  · intro hit
    obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨s,(compile_fits found).2⟩
  · rintro ⟨s,supported,pos,neg⟩
    have all : (q.2.all fun w => !(check (candidate q.1) q.1.1 w)) = true := by
      refine List.all_eq_true.mpr fun w hw => ?_
      cases cs : check (candidate q.1) q.1.1 w
      · rfl
      · have stronger := candidate_implies supported pos _ ((check_exact ..).mp cs)
        exact (Bool.false_ne_true ((neg w hw).symm.trans ((check_exact s q.1.1 w).mpr stronger))).elim
    simp only [compile,all,ite_true,Option.isSome_some]

theorem no_completion_iff (q : Request) : compile q = none ↔
    ∃ w ∈ q.2,ScopeAffineSamples.AffineReads q.1 (value q.1.1 w) ∧ (binary q.1).eval (value q.1.1 w) = true := by
  unfold compile
  by_cases ready : (q.2.all fun w => !(check (candidate q.1) q.1.1 w)) = true
  · rw [ite_eq_left ready]
    constructor
    · intro h
      contradiction
    · rintro ⟨w,hw,left,right⟩
      have accepted := (check_exact (candidate q.1) q.1.1 w).mpr ⟨(affine_exact ..).mpr left,right⟩
      have denied := List.all_eq_true.mp ready w hw
      simp [accepted] at denied
  · rw [ite_eq_right ready]
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    by_contra no
    apply ready
    apply List.all_eq_true.mpr
    intro w hw
    cases accepted : check (candidate q.1) q.1.1 w
    · rfl
    · have got := (check_exact ..).mp accepted
      exact (no ⟨w,hw,(affine_exact ..).mp got.1,got.2⟩).elim

end CanonicalResidual.WideRelativeCompletion

