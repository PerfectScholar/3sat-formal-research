import ResidualDenseRecovery

/-! Infer a polarity correction from link clauses before running dense recovery. -/
namespace CanonicalResidual.DenseSwitchRecovery

open Cslib.Logic.PL
open DenseRecovery (hasName locate recover)

def linkPhase (f : CNF Nat) (h : Nat) (s : Bool) (u v : Nat) : Bool :=
  (u != h) && (v != h) && (u != v) &&
    f.any (fun r => r.contains (h,s) && hasName u r && hasName v r)

theorem linkPhase_iff (f : CNF Nat) (h : Nat) (s : Bool) (u v : Nat) :
    linkPhase f h s u v = true ↔ u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
      ∃ r ∈ f, (h,s) ∈ r ∧ hasName u r = true ∧ hasName v r = true := by
  simp [linkPhase,Bool.and_eq_true,List.any_eq_true,and_assoc]

def triangle (f : CNF Nat) (h : Nat) (s : Bool) : Bool :=
  let ns := f.distinctVars
  ns.any fun u => ns.any fun v => linkPhase f h s u v &&
    ns.any fun w => linkPhase f h s u w && linkPhase f h s v w

theorem triangle_iff (f : CNF Nat) (h : Nat) (s : Bool) : triangle f h s = true ↔
    ∃ u ∈ f.vars, ∃ v ∈ f.vars, linkPhase f h s u v = true ∧
      ∃ w ∈ f.vars, linkPhase f h s u w = true ∧ linkPhase f h s v w = true := by
  simp [triangle,List.any_eq_true,CNF.mem_distinctVars,Bool.and_eq_true]

def mismatch (f : CNF Nat) (h v : Nat) : Bool :=
  f.any fun r => (r.contains (h,true) && r.contains (v,false)) ||
    (r.contains (h,false) && r.contains (v,true))

theorem mismatch_iff (f : CNF Nat) (h v : Nat) : mismatch f h v = true ↔
    ∃ r ∈ f, ((h,true) ∈ r ∧ (v,false) ∈ r) ∨ ((h,false) ∈ r ∧ (v,true) ∈ r) := by
  simp [mismatch,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true]

def correctionWith (p : CNF Nat × Nat × Bool) (v : Nat) : Bool :=
  if v == p.2.1 then p.2.2 else p.2.2 ^^ mismatch p.1 p.2.1 v

def correction (f : CNF Nat) (h v : Nat) : Bool :=
  correctionWith (f,h,!triangle f h true) v

def normalize (f : CNF Nat) (h : Nat) : CNF Nat :=
  let context := (f,h,!triangle f h true)
  PolarityChange.formula (correctionWith context) f

def runAt (f : CNF Nat) (h : Nat) : Option (CNF Nat) := recover (normalize f h)

def run (f : CNF Nat) : Option (CNF Nat) := (locate f).bind (runAt f)

theorem run_sound {f out : CNF Nat} (hit : run f = some out) : out.Satisfiable ↔ f.Satisfiable := by
  cases hub : locate f with
  | none => simp [run,hub] at hit
  | some h =>
    rw [run,hub] at hit
    exact (DenseRecovery.recover_sound (show recover (normalize f h) = some out from hit)).trans
      (PolarityChange.formula_sat (correction f h) f)

theorem hasName_polarity (mask : Nat → Bool) (r : Clause Nat) (v : Nat) :
    hasName v (PolarityChange.row mask r) = hasName v r := by
  simp [hasName,PolarityChange.row,PolarityChange.lit,List.any_map,Function.comp_def]
  rfl

theorem locate_polarity (mask : Nat → Bool) (f : CNF Nat) :
    locate (PolarityChange.formula mask f) = locate f := by
  have names : (PolarityChange.formula mask f).distinctVars = f.distinctVars := by
    simp [CNF.distinctVars,PolarityChange.vars_formula]
  have test (h : Nat) : DenseRecovery.hubTest (PolarityChange.formula mask f) h = DenseRecovery.hubTest f h := by
    unfold DenseRecovery.hubTest
    simp only [names]
    simp [PolarityChange.formula,List.any_map,Function.comp_def,
      DenseRecovery.triple,hasName_polarity]
    rfl
  unfold locate
  rw [names,show DenseRecovery.hubTest (PolarityChange.formula mask f) = DenseRecovery.hubTest f
    from funext test]

end CanonicalResidual.DenseSwitchRecovery

#print axioms CanonicalResidual.DenseSwitchRecovery.run_sound
