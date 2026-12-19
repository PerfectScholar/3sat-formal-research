import ResidualSemanticJointPivotNative
import ResidualTwoTerminalEquality

/-! Search the full active name set with the strengthened joint test. -/
namespace CanonicalResidual.SemanticJointPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def pairTest (p : PairProjection.Input) : Bool := (p.2.1 != p.2.2) && eligible p

def pickPair (f : CNF Nat) : Option (Nat × Nat) :=
  (TwoTerminal.endpointPairs f.distinctVars).find? fun pair => pairTest (f,pair)

def scan (f : CNF Nat) : Option (CNF Nat) := (pickPair f).map (fun pair => output (f,pair))

private abbrev encEnds := encPair encNat encNat

theorem pickPair_poly : ComputableInPolyTime pickPair encCNF (encOption encEnds) := by
  let ends := snd encCNF encEnds
  have check : ComputableInPolyTime pairTest PairProjection.encInput encBool :=
    bool_and' (bool_not.comp (beq ends.fst' ends.snd')) eligible_poly
  exact findWithInput (test := fun f pair => pairTest (f,pair))
    (TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) check

theorem scan_poly : ComputableInPolyTime scan encCNF (encOption encCNF) :=
  optionMapWithInput (f := fun f pair => output (f,pair)) pickPair_poly output_poly

theorem scan_exists {f : CNF Nat} {x y : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) (apart : x ≠ y)
    (hit : eligible (f,(x,y)) = true) : ∃ g, scan f = some g := by
  have listed : (x,y) ∈ TwoTerminal.endpointPairs f.distinctVars := by
    simp [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars,hx,hy]
  have tested : pairTest (f,(x,y)) = true := by simp [pairTest,apart,hit]
  have found : (pickPair f).isSome = true := (List.find?_isSome (p := fun pair => pairTest (f,pair))).mpr
    ⟨(x,y),listed,tested⟩
  cases chosen : pickPair f with
  | none => simp [chosen] at found
  | some pair => exact ⟨output (f,pair),by simp [scan,chosen]⟩

theorem scan_correct {f g : CNF Nat} (hit : scan f = some g) :
    g.length ≤ f.length ∧ ∃ x ∈ f.vars, ∃ y ∈ f.vars, x ≠ y ∧ x ∉ g.vars ∧ y ∉ g.vars ∧
      ∀ a, g.eval a = true ↔ ∃ b : Nat → Bool, (∀ v, v ≠ x → v ≠ y → b v = a v) ∧ f.eval b = true := by
  cases h : pickPair f with
  | none => simp [scan,h] at hit
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have same : output (f,(x,y)) = g := by simpa [scan,h] using hit
    subst g
    have candidate := List.find?_some (p := fun pair => pairTest (f,pair)) h
    have listed := List.mem_of_find?_eq_some h
    have active : x ∈ f.vars ∧ y ∈ f.vars := by
      simpa [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars] using listed
    have good : x ≠ y ∧ eligible (f,(x,y)) = true := by simpa [pairTest,Bool.and_eq_true] using candidate
    have absent {v : Nat} (hv : v ∈ (output (f,(x,y))).vars) : v ≠ x ∧ v ≠ y := by
      obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
      exact (output_literals (f,(x,y)) (l := (v,b)) (List.mem_flatten.mpr ⟨r,hr,lit⟩)).2
    exact ⟨output_rows good.2,x,active.1,y,active.2,good.1,fun h => (absent h).1 rfl,
      fun h => (absent h).2 rfl,output_exact (f,(x,y))⟩

end CanonicalResidual.SemanticJointPivot

#print axioms CanonicalResidual.SemanticJointPivot.scan_poly
#print axioms CanonicalResidual.SemanticJointPivot.scan_correct
