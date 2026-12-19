import ResidualChainResourceLiveDemand
import ResidualChainResourceBinaryDemandNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 680000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev Ds := encList Ns
private abbrev E := encPair Ns U
private abbrev Es := encList E
private abbrev B := encBool
private abbrev O := encOption B

theorem others_poly : ComputableInPolyTime (fun p : Entries × Entry => others p.1 p.2) (encPair Es E) Es := by
  let before := fst (encPair Es E) E
  let row := snd (encPair Es E) E
  let apart := bool_not.comp (beq row.snd' before.snd'.snd')
  exact filterWithInput (test := fun (p : Entries × Entry) (r : Entry) => r.2 != p.2.2) (fst Es E) apart

theorem witnesses_poly : ComputableInPolyTime (fun p : Entries × Entry => witnesses p.1 p.2)
    (encPair Es E) Ds := (map (fst Ns U)).comp others_poly

attribute [local irreducible] BinaryDemand.discharge in
theorem cut_poly : ComputableInPolyTime (fun p : (CNF Nat × Entries) × Entry => cut p.1.1 p.1.2 p.2)
    (encPair (encPair C Es) E) Es := by
  let p := fst (encPair C Es) E
  let z := snd (encPair C Es) E
  let query := p.snd'.prod z
  let context := witnesses_poly.comp query
  let test := BinaryDemand.discharge_poly.comp ((p.fst'.prod context).prod z.fst')
  exact (test.ite (others_poly.comp query) p.snd').of_enc_eq (fun _ => rfl)

attribute [local irreducible] cut in
private theorem run_all_poly : ComputableInPolyTime (fun p : CNF Nat × Entries => run p.1 p.2 p.2)
    (encPair C Es) Es := by
  let Q := encPair C Es
  let state := encPair Q Es
  let context := fst state E
  have step := cut_poly.comp ((context.fst'.fst'.prod context.snd').prod (snd state E))
  change ComputableInPolyTime (fun p : CNF Nat × Entries => p.2.foldl (cut p.1) p.2) Q Es
  refine foldlWithInput_of_bounded_growth (encA := E) (encL := Es) (encB := Es)
    (list := Prod.snd) (step := fun (p : CNF Nat × Entries) => cut p.1)
    (growth := fun _ => 0) (snd C Es) ⟨snd C Es,step,inferInstance,inferInstance⟩ ⟨.const 0,?_⟩
  intro p rows entry _
  simpa using length_encList_sublist E (cut_sublist p.1 rows entry)

attribute [local irreducible] run in
theorem final_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => final p.1 p.2) (encPair C Ds) Es :=
  run_all_poly.comp ((fst C Ds).prod ((zipIdx Ns).comp (snd C Ds)))

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => trim p.1 p.2) (encPair C Ds) Ds :=
  (map (fst Ns U)).comp final_poly

theorem trim_enc_length (table : CNF Nat) (rows : Demands) : (Ds (trim table rows)).length ≤ (Ds rows).length :=
  length_encList_sublist Ns (trim_sublist table rows)

def trimmed (f : CNF Nat) : Demands := trim (collisionTable f) (demands f)

attribute [local irreducible] trim in
theorem trimmed_poly : ComputableInPolyTime trimmed C Ds := trim_poly.comp (collisionTable_poly.prod demands_poly)

def inspect (f : CNF Nat) : Option Bool := (attempt f (trimmed f)).elim none (DemandTrim.accept f)

attribute [local irreducible] attempt checked trim in
theorem inspect_exact {f : CNF Nat} {answer : Bool} (found : inspect f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases result : attempt f (trimmed f) with
  | none => simp [inspect,result] at found
  | some b =>
    have exactOn := (attempt_exact result).trans (project_trim_sat f (demands f))
    cases b
    · have no : ¬ f.Satisfiable := fun ⟨a,yes⟩ => Bool.false_ne_true (exactOn.mpr ⟨a,project_model yes⟩)
      have same : answer = false := by simpa [inspect,result,DemandTrim.accept] using found.symm
      simp [same,no]
    · by_cases ready : checked f = true
      · have same : answer = true := by simpa [inspect,result,DemandTrim.accept,ready] using found.symm
        rw [same]
        exact exactOn.trans (checked_sat ready)
      · simp [inspect,result,DemandTrim.accept,ready] at found

attribute [local irreducible] attempt checked trimmed in
theorem inspect_poly : ComputableInPolyTime inspect C O := by
  let entered := attempt_poly.comp (id'.prod trimmed_poly)
  let ok := checked_poly.comp (fst C B)
  let yes := ok.ite (const (encOut := O) (some true)) (const none)
  let no := const (encIn := encPair C B) (encOut := O) (some false)
  exact optionElimWithInput (body := fun f b => DemandTrim.accept f b) entered (const none) ((snd C B).ite yes no)

def solve (f : CNF Nat) : Option Bool := (inspect f).orElse (fun _ => BinaryDemand.solve f)

attribute [local irreducible] inspect BinaryDemand.solve in
theorem solve_exact {f : CNF Nat} {answer : Bool} (found : solve f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases h : inspect f with
  | none => exact BinaryDemand.solve_exact (by simpa [solve,h] using found)
  | some b =>
    have same : b = answer := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect BinaryDemand.solve in
theorem solve_extends {f : CNF Nat} {answer : Bool} (old : BinaryDemand.solve f = some answer) :
    solve f = some answer := by
  cases h : inspect f with
  | none => simp [solve,h,old]
  | some b =>
    have same : b = answer := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (BinaryDemand.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly : ComputableInPolyTime solve C O :=
  BinaryTorsoPath.Mixed.orElse_poly inspect_poly BinaryDemand.solve_poly

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand
