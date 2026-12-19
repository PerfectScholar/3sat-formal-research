import ResidualPairEntailmentShape
import ResidualPairEntailmentNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! Entailment is coNP-complete even with this entire common pair signature promised. -/
namespace CanonicalResidual.PairEntailment

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryPairEvidence (witnesses edge_iff)

private theorem flatMap_count {A B : Type} (xs : List A) (part : A → List B)
    (k : Nat) (count : ∀ x, (part x).length = k) :
    (xs.flatMap part).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,count,ih,Nat.mul_succ,Nat.add_comm]

theorem image_length (n : Nat) (f : CNF Nat) : (image n f).length = 19 + 3*n + 2*f.length := by
  have fixed : frame.length = 19 := by decide
  have visible : (tails n).length = 3*n := by
    unfold tails
    rw [flatMap_count _ _ 3 (fun _ => rfl),List.length_range]
  have hidden : (gated f).length = 2*f.length := by
    unfold gated
    rw [flatMap_count _ _ 2 (fun _ => rfl),List.length_zipIdx]
  simp only [image,List.length_append,fixed,visible,hidden]

def ExactEvidence (n : Nat) (f : CNF Nat) : Prop :=
  ∀ b t, ((0,1,b),t) ∈ witnesses f ↔ b = false ∧ ∃ i < n, t = tailName i

def CounterTailsLow (n : Nat) (f : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, f.eval a = true → a 0 ≠ a 1 → ∀ i < n, a (tailName i) = false

theorem counter_tails_low (n : Nat) (f : CNF Nat) : CounterTailsLow n (image n f) := by
  intro a sat diff i hi
  have parts : (frame.eval a = true ∧ (tails n).eval a = true) ∧ (gated f).eval a = true := by
    simpa only [image,CNF.eval_append,Bool.and_eq_true] using sat
  rw [forced_tail sat hi,mismatched_activates parts.1.1 diff]
  rfl

abbrev Promised (n : Nat) :=
  {g : CNF Nat // DistinctSupports.DistinctThree g ∧
    Extends g false false ∧ Extends g true true ∧ ExactEvidence n g ∧ CounterTailsLow n g}

def encPromised (n : Nat) : Promised n ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

def make (n : Nat) (f : CNF Nat) : Promised n :=
  ⟨reduce n f,image_distinct n (SupportBlindReduction.reduceThreeSAT_shape f),
    (reduce_phase n f false false).mpr (Or.inl rfl),
    (reduce_phase n f true true).mpr (Or.inl rfl),pair_witness_iff n _,counter_tails_low n _⟩

theorem agrees_at_pair {n : Nat} (many : 2 ≤ n) (g : Promised n) :
    (0,1,false) ∈ TernaryPairEvidence.evidence g.1 := by
  apply (edge_iff ..).mpr
  have exactEvidence := g.property.2.2.2.1
  refine ⟨⟨tailName 0,tailName 1,by decide,(exactEvidence _ _).mpr ⟨rfl,0,by omega,rfl⟩,
    (exactEvidence _ _).mpr ⟨rfl,1,by omega,rfl⟩⟩,?_⟩
  intro t bad
  have eq := ((exactEvidence _ _).mp bad).1
  contradiction

theorem make_poly (n : Nat) : ComputableInPolyTime (make n) encCNF (encPromised n) :=
  (reduce_poly n).of_enc_eq (fun _ => rfl)

def Counter (n : Nat) : Set (Promised n) := {g | ¬ Entails g.1}
def Equality (n : Nat) : Set (Promised n) := {g | Entails g.1}

theorem counter_complete (n : Nat) : NPComplete (encPromised n) (Counter n) := by
  classical
  have front : PolyTimeReducible encCNF (encPromised n) ThreeSAT (Counter n) :=
    ⟨make n,make_poly n,fun f =>
      (show ¬ Entails (reduce n f) ↔ f ∈ ThreeSAT from
        (not_congr (reduce_entails n f)).trans not_not).symm⟩
  have query : ComputableInPolyTime (fun g : Promised n => counterQuery g.1) (encPromised n) encCNF := by
    obtain ⟨d,e,code⟩ := counterQuery_poly.exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible (encPromised n) encCNF (Counter n) SAT :=
    ⟨fun g => counterQuery g.1,query,fun g => (counterQuery_iff g.1).symm⟩
  exact ⟨PolyTimeReducible.mem_NP back CookLevin.SAT_npComplete.1,ThreeSAT_npComplete.2.trans front⟩

theorem equality_complete (n : Nat) : coNPComplete (encPromised n) (Equality n) := by
  classical
  have same : (Counter n)ᶜ = Equality n := by ext g; simp [Counter,Equality]
  rw [← same]
  exact (counter_complete n).compl

theorem P_eq_NP_of_equality_solver {n : Nat} (ask : Promised n → Bool)
    (native : ComputableInPolyTime ask (encPromised n) encBool)
    (correct : ∀ g, ask g = true ↔ Entails g.1)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  classical
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider
    (fun f => !(ask (make n f))) (bool_not.comp (native.comp (make_poly n))) _ enc
  intro f
  have rejects (b : Bool) : (!b) = true ↔ ¬(b = true) := by cases b <;> decide
  calc
    (!(ask (make n f))) = true ↔ ¬(ask (make n f) = true) := rejects _
    _ ↔ ¬ Entails (reduce n f) := not_congr (correct (make n f))
    _ ↔ f ∈ ThreeSAT := (not_congr (reduce_entails n f)).trans not_not

end CanonicalResidual.PairEntailment

#print axioms CanonicalResidual.PairEntailment.counter_complete
#print axioms CanonicalResidual.PairEntailment.equality_complete
#print axioms CanonicalResidual.PairEntailment.P_eq_NP_of_equality_solver
