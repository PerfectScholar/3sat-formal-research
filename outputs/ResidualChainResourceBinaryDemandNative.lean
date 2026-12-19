import ResidualChainResourceBinaryDemand
import ResidualChainResourceDemandTrimNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 740000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ds := encList Ns
private abbrev C := encCNF
private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Q := encPair (encPair C Ds) Ns
private abbrev I := encPair Ns U

theorem outside_poly : ComputableInPolyTime (fun p : List Nat × List Nat => outside p.1 p.2)
    (encPair Ns Ns) Ns :=
  filterWithInput (test := fun (p : List Nat × List Nat) x => !p.1.contains x) (snd Ns Ns)
    (bool_not.comp (contains (fst (encPair Ns Ns) N).fst' (snd (encPair Ns Ns) N)))

theorem binaryRows_poly : ComputableInPolyTime (fun p : List Nat × Demands => binaryRows p.1 p.2)
    (encPair Ns Ds) Ds := by
  let target := (fst (encPair Ns Ds) Ns).fst'
  let r := snd (encPair Ns Ds) Ns
  let cut := mapWithInput (f := fun (p : List Nat × Demands) r => outside p.1 r)
    (snd Ns Ds) (outside_poly.comp (target.prod r))
  exact (filter (unary_le' (length_list N) (const 2))).comp cut

theorem query_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Demands) × List Nat => query p.1.1 p.1.2 p.2) Q C := by
  let context := fst (encPair C Ds) Ns
  let localRows := binaryRows_poly.comp ((snd (encPair C Ds) Ns).prod context.snd')
  exact listAppend' context.fst' (positiveRows_poly.comp localRows)

theorem discharge_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Demands) × List Nat => discharge p.1.1 p.1.2 p.2) Q B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp query_poly)

attribute [local irreducible] discharge TwoSAT.solve query

private theorem keep_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Demands) × (List Nat × Nat) => keep p.1.1 p.1.2 p.2) (encPair (encPair C Ds) I) B := by
  let input := fst (encPair C Ds) I
  let position := snd (encPair C Ds) I
  let earlier := listTakeWithInput input.snd' position.snd'
  have test := discharge_poly.comp ((input.fst'.prod earlier).prod position.fst')
  exact (bool_not.comp test).of_enc_eq (fun _ => rfl)

attribute [local irreducible] keep

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => trim p.1 p.2) (encPair C Ds) Ds := by
  let selected := filterWithInput (test := fun (p : CNF Nat × Demands) z => keep p.1 p.2 z)
    ((zipIdx Ns).comp (snd C Ds)) keep_poly
  exact (map (fst Ns U)).comp selected

theorem trim_enc_length (table : CNF Nat) (rows : Demands) : (Ds (trim table rows)).length ≤ (Ds rows).length :=
  length_encList_sublist Ns (trim_sublist table rows)

attribute [local irreducible] trim

def trimmed (f : CNF Nat) : Demands := trim (collisionTable f) (demands f)

theorem trimmed_poly : ComputableInPolyTime trimmed C Ds :=
  (trim_poly.comp (collisionTable_poly.prod demands_poly)).of_enc_eq (fun _ => rfl)

def inspect (f : CNF Nat) : Option Bool := (attempt f (trimmed f)).elim none (DemandTrim.accept f)

attribute [local irreducible] attempt checked in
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

def solve (f : CNF Nat) : Option Bool := (inspect f).orElse (fun _ => DemandTrim.solve f)

attribute [local irreducible] inspect DemandTrim.solve in
theorem solve_exact {f : CNF Nat} {answer : Bool} (found : solve f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases h : inspect f with
  | none => exact DemandTrim.solve_exact (by simpa [solve,h] using found)
  | some b =>
    have same : b = answer := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect DemandTrim.solve in
theorem solve_extends {f : CNF Nat} {answer : Bool} (old : DemandTrim.solve f = some answer) :
    solve f = some answer := by
  cases h : inspect f with
  | none => simp [solve,h,old]
  | some b =>
    have same : b = answer := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (DemandTrim.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly : ComputableInPolyTime solve C O :=
  BinaryTorsoPath.Mixed.orElse_poly inspect_poly DemandTrim.solve_poly

end CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand
