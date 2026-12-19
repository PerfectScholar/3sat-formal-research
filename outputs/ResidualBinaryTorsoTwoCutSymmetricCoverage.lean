import ResidualBinaryTorsoTwoCutSymmetric
import ResidualBinaryTorsoTwoCutCoverage

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Symmetric

open Cslib.Logic.PL

def charge (x : Option Bool) : Nat := if x = some false then 0 else 1

def runPair (use : Bool) (a b : Option Bool) (askA askB : Unit → Option Bool) :
    (Option Bool × Option Bool) × Nat :=
  if shared use a b then
    match askA () with
    | some v => ((Early.both a (some v),Early.both b (some v)),1)
    | none =>
      let z := askB ()
      ((Early.both a z,Early.both b z),2)
  else ((Early.lane a askA,Early.lane b askB),charge a + charge b)

theorem runPair_eq (use : Bool) (a b : Option Bool) (askA askB : Unit → Option Bool) :
    (runPair use a b askA askB).1 = updatePair use a b askA askB := by
  unfold runPair updatePair
  split
  · rw [reuse_eq]
    cases askA () <;> rfl
  · rfl

theorem runPair_bound (use : Bool) (a b : Option Bool) (askA askB : Unit → Option Bool) :
    (runPair use a b askA askB).2 ≤ charge a + charge b := by
  unfold runPair
  split
  · rename_i yes
    have enabled : (use = true ∧ a ≠ some false) ∧ b ≠ some false := by
      simpa [shared,Bool.and_eq_true] using yes
    cases askA () <;> simp [charge,enabled.1.2,enabled.2]
  · rfl

def runStep (pins : Pins) (p : Profile) (f : CNF Nat) : Profile × Nat :=
  let use := closed f
  let ask := Early.phase pins f
  let d := runPair use p.1.1 p.2.2 (fun _ => ask diag) (fun _ => ask (opposite diag))
  let c := runPair use p.1.2 p.2.1 (fun _ => ask cross) (fun _ => ask (opposite cross))
  (((d.1.1,c.1.1),(c.1.2,d.1.2)),d.2+c.2)

theorem runStep_eq (pins : Pins) (p : Profile) (f : CNF Nat) : (runStep pins p f).1 = step pins p f := by
  simp [runStep,step,update,runPair_eq]

theorem active_eq (p : Profile) : Early.active p =
    charge p.1.1 + charge p.1.2 + charge p.2.1 + charge p.2.2 := by
  rw [Early.active_sum]
  simp [TwoTerminal.bits,valueAt,charge,Nat.add_assoc]

theorem runStep_bound (pins : Pins) (p : Profile) (f : CNF Nat) : (runStep pins p f).2 ≤ Early.active p := by
  rw [active_eq]
  have d := runPair_bound (closed f) p.1.1 p.2.2 (fun _ => Early.phase pins f diag)
    (fun _ => Early.phase pins f (opposite diag))
  have c := runPair_bound (closed f) p.1.2 p.2.1 (fun _ => Early.phase pins f cross)
    (fun _ => Early.phase pins f (opposite cross))
  unfold runStep
  dsimp only
  omega

theorem active_le_of_refines {p q : Profile} (h : ∀ b, Refines (valueAt b p) (valueAt b q)) :
    Early.active p ≤ Early.active q := by
  have one (b : Bits) : charge (valueAt b p) ≤ charge (valueAt b q) := by
    by_cases eq : valueAt b q = some false
    · simp [charge,eq,h b false eq]
    · have right : charge (valueAt b q) = 1 := by simp [charge,eq]
      rw [right]
      unfold charge
      split <;> decide
  rw [active_eq,active_eq]
  have a : charge p.1.1 ≤ charge q.1.1 := one (false,false)
  have b : charge p.1.2 ≤ charge q.1.2 := one (false,true)
  have c : charge p.2.1 ≤ charge q.2.1 := one (true,false)
  have d : charge p.2.2 ≤ charge q.2.2 := one (true,true)
  omega

def tick (pins : Pins) (p : Profile × Nat) (f : CNF Nat) : Profile × Nat :=
  let r := runStep pins p.1 f
  (r.1,p.2 + r.2)

def inspectCount (q : Query) : Profile × Nat :=
  let prepared := Early.prepare q
  prepared.2.foldl (tick q.2) (Early.start (fun b => prepared.1.eval (assignment q.2 b)),0)

theorem inspectCount_exact (q : Query) : (inspectCount q).1 = inspect q := by
  have project (fs : List (CNF Nat)) (s : Profile × Nat) :
      (fs.foldl (tick q.2) s).1 = fs.foldl (step q.2) s.1 := by
    induction fs generalizing s with
    | nil => rfl
    | cons f fs ih => rw [List.foldl_cons,List.foldl_cons,ih,tick,runStep_eq]
  exact project ..

theorem inspectCount_le_early (q : Query) : (inspectCount q).2 ≤ (Early.inspectCount q).2 := by
  let p := q.2
  let test (b : Bits) := (guard q).eval (assignment p b)
  let next := fun (s : Profile × Nat) f => (Early.advance (Early.phase p) s.1 f,s.2 + Early.active s.1)
  have bound (fs : List (CNF Nat)) (s t : Profile × Nat) (before : Bits → Prop)
      (ok : ∀ b, Reply (before b) (valueAt b s.1))
      (refines : ∀ b, Refines (valueAt b s.1) (valueAt b t.1)) (money : s.2 ≤ t.2) :
      (fs.foldl (tick p) s).2 ≤ (fs.foldl next t).2 := by
    induction fs generalizing s t before with
    | nil => exact money
    | cons f fs ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih _ _ (fun b => before b ∧ admits (f,p) b)
      · intro b
        simpa only [tick,runStep_eq] using (step_spec p f s.1 before ok b).1
      · intro b
        have hs := (step_spec p f s.1 before ok b).2
        simp only [tick,runStep_eq,next]
        apply refines_trans hs
        simp only [Early.advance_at]
        exact both_refines (refines b) (refines_refl _)
      · exact Nat.add_le_add money ((runStep_bound p s.1 f).trans (active_le_of_refines refines))
  apply bound (arms q) (Early.start test,0) (Early.start test,0) (fun b => test b = true)
  · intro b a h
    have h' : some (test b) = some a := by simpa [Early.start] using h
    rw [Option.some.inj h']
  · intro b
    exact refines_refl _
  · rfl

def pairedArm : CNF Nat := [[(0,true),(2,true)],[(0,false),(2,false)],
  [(1,true),(2,true)],[(1,false),(2,false)]]

def unpairedArm : CNF Nat := [[(0,false),(2,true)],[(0,false),(2,false)],
  [(1,true),(2,true)],[(1,false),(2,false)]]

theorem arm_same_support : pairedArm.map (List.map Prod.fst) = unpairedArm.map (List.map Prod.fst) := rfl

theorem arm_closure : closed pairedArm = true ∧ closed unpairedArm = false := ⟨rfl,rfl⟩

set_option maxHeartbeats 5000000 in
theorem arm_counts :
    inspectCount (pairedArm,(0,1)) = (((some true,some false),(some false,some true)),2) ∧
    Early.inspectCount (pairedArm,(0,1)) = (((some true,some false),(some false,some true)),4) ∧
    inspectCount (unpairedArm,(0,1)) = (((some true,some true),(some false,some false)),4) := by
  exact ⟨rfl,rfl,rfl⟩

theorem complementary_fallback : runPair true (some true) (some true) (fun _ => none) (fun _ => some false) =
    ((some false,some false),2) := rfl

set_option maxHeartbeats 5000000 in
theorem theta_counts :
    inspectCount (signedTheta false,(0,1)) = (((some true,some false),(some false,some true)),5) ∧
    inspectCount (signedTheta true,(0,1)) = (((some false,some false),(some false,some false)),5) := by
  exact ⟨rfl,rfl⟩

end CanonicalResidual.BinaryTorsoPath.TwoCut.Symmetric
