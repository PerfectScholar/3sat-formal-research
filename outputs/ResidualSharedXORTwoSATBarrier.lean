import ResidualSharedXORTwoSATNative
import ResidualAffinePropagationBarrierNative

/-! A two-option limit alone retains the hard selector encoding when the affine boundary is unrestricted. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Binary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineDenialFusion (Query encQuery)
open AffineRows (encSystem)
open PrivateXORProjection (Loads encLoads)

def clauseFactor (c : Clause Nat) : Loads :=
  ([c.headD (0,false)],[c.getD 1 (0,false)],[c.getD 1 (0,false)])

def factorsOnly (q : Query) : State := ((q.1,[]),q.2.map clauseFactor)

private theorem two_literals {c : Clause Nat} (size : c.length = 2) : ∃ a b, c = [a,b] := by
  rcases c with _ | ⟨a,_ | ⟨b,rest⟩⟩
  · simp at size
  · simp at size
  · have nil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using size)
    exact ⟨a,b,by rw [nil]⟩

private theorem factor_eval (a b : Literal Nat) (assignment : Assignment) :
    PrivateXORProjection.factor (clauseFactor [a,b]) assignment = Clause.eval assignment [a,b] := by
  simp [clauseFactor,PrivateXORProjection.factor,Clause.eval_cons]

theorem factorsOnly_exact (q : Query) (width : ∀ c ∈ q.2, c.length = 2) (a : Assignment) :
    Holds (factorsOnly q) a ↔ AffineUnitPropagation.Holds q a := by
  constructor
  · rintro ⟨⟨board,_⟩,all⟩
    refine ⟨board,(CNF.eval_eq_true_iff ..).mpr fun c hc => ?_⟩
    have hit := all (clauseFactor c) (List.mem_map_of_mem hc)
    obtain ⟨l,r,rfl⟩ := two_literals (width c hc)
    simpa only [factor_eval] using hit
  · rintro ⟨board,clauses⟩
    refine ⟨⟨board,rfl⟩,?_⟩
    intro f hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
    have yes := (CNF.eval_eq_true_iff ..).mp clauses c hc
    obtain ⟨l,r,rfl⟩ := two_literals (width c hc)
    simpa only [factor_eval] using yes

private theorem factor_live_small (F : AffineRows.Equations) (l r : Literal Nat) :
    (live (F,clauseFactor [l,r])).length ≤ 2 := by
  have distinct : (live (F,clauseFactor [l,r])).Nodup := List.nodup_dedup _
  have sub : live (F,clauseFactor [l,r]) ⊆ [[l],[r]] := by
    intro t ht
    have listed : t ∈ terms (clauseFactor [l,r]) := (List.mem_filter.mp (List.mem_dedup.mp ht)).1
    simpa [terms,clauseFactor,or_assoc] using listed
  exact distinct.length_le_of_subset sub

def TwoChoices (s : State) : Prop := s.1.2 = [] ∧ choicesOK (prepare s) = true

theorem factorsOnly_two (q : Query) (width : ∀ c ∈ q.2, c.length = 2) : TwoChoices (factorsOnly q) := by
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro ts ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
  obtain ⟨l,r,rfl⟩ := two_literals (width c hc)
  exact decide_eq_true_eq.mpr (factor_live_small q.1 l r)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private theorem clauseFactor_poly : ComputableInPolyTime clauseFactor encRow encLoads := by
  let first := headD (encA := encLit) (encL := encRow) (0,false)
  let second := listGetDWithInput (id' (encIn := encRow)) (const 1) (0,false)
  let nil := const (encIn := encRow) (encOut := encRow) ([] : Clause Nat)
  exact (cons' first nil).prod ((cons' second nil).prod (cons' second nil))

theorem factorsOnly_poly : ComputableInPolyTime factorsOnly encQuery encState :=
  ((fst encSystem encCNF).prod (const ([] : CNF Nat))).prod
    ((map clauseFactor_poly).comp (snd encSystem encCNF))

open AffinePropagationBarrier (prepare_fixed prepare_exact prepare_poly)

def reduction (f : CNF Nat) : State := factorsOnly (AffinePropagationBarrier.prepare f)

theorem reduction_two (f : CNF Nat) : TwoChoices (reduction f) := factorsOnly_two _ (prepare_fixed f).binary

theorem reduction_exact (f : CNF Nat) : Satisfiable (reduction f) ↔ f ∈ ThreeSAT :=
  (exists_congr (factorsOnly_exact _ (prepare_fixed f).binary)).trans (prepare_exact f)

theorem reduction_poly : ComputableInPolyTime reduction encCNF encState := factorsOnly_poly.comp prepare_poly

def TwoChoiceSAT : Set State := {s | TwoChoices s ∧ Satisfiable s}

theorem twoChoice_hard : NPHard encState TwoChoiceSAT := ThreeSAT_npComplete.2.trans
  ⟨reduction,reduction_poly,fun f => ⟨fun sat => ⟨reduction_two f,(reduction_exact f).mpr sat⟩,
    fun accepted => (reduction_exact f).mp accepted.2⟩⟩

theorem P_eq_NP_of_unrestricted_affine_two_choice_solver (ask : State → Bool)
    (native : ComputableInPolyTime ask encState encBool)
    (correct : ∀ s, TwoChoices s → (ask s = true ↔ Satisfiable s))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduction)
    (native.comp reduction_poly) (fun f => (correct _ (reduction_two f)).trans (reduction_exact f)) enc

end CanonicalResidual.PhaseJoin.SharedXORFactors.Binary

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.twoChoice_hard
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.P_eq_NP_of_unrestricted_affine_two_choice_solver
