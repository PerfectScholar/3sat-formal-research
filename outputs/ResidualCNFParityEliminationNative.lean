import ResidualCNFParityElimination
import ResidualGuardedParityDelayedSyndromeCNFFrontierNative

/-! Bound the binary execution of independent parity substitution at a fixed input width. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encBinding := encPair encNat (encPair encNat encNat)
abbrev encDefinitions := encList encBinding
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
abbrev encProject := encPair encDefinitions encCNF

def projectBounded (width : Nat) (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  (strip defs f).flatMap fun r => expand defs (r.take width)

theorem projectBounded_eq (width : Nat) (defs : List Binding) (f : CNF Nat)
    (bounded : ∀ r ∈ f, r.length ≤ width) : projectBounded width defs f = project defs f := by
  apply List.flatMap_congr
  intro row used
  rw [List.take_of_length_le (bounded _ (List.mem_filter.mp used).1)]

theorem lookup_poly : ComputableInPolyTime (fun p : List Binding × Nat => lookup p.1 p.2)
    (encPair encDefinitions encNat) (encOption encBinding) := by
  let ctx := encPair encDefinitions encNat
  let q := fst ctx encBinding
  let b := snd ctx encBinding
  have test := decide_eq' b.fst' q.snd'
  exact findWithInput (test := fun (p : List Binding × Nat) (d : Binding) => d.1 == p.2)
    (fst encDefinitions encNat) (test.of_enc_eq (fun _ => by
      apply congrArg (fun b => encBool b)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]))

private theorem bindingRows_poly : ComputableInPolyTime
    (fun d : Binding => PolarityProjection.xorRows d.2.1 d.2.2 d.1) encBinding encCNF := by
  let d := id' (encIn := encBinding)
  have row (b₁ b₂ b₃ : Bool) :
      ComputableInPolyTime (fun p : Binding => [(p.2.1,b₁),(p.2.2,b₂),(p.1,b₃)]) encBinding encRow :=
    cons' (d.snd'.fst'.prod (const b₁))
      (cons' (d.snd'.snd'.prod (const b₂)) (cons' (d.fst'.prod (const b₃)) (const [])))
  exact cons' (row true true false)
    (cons' (row true false true) (cons' (row false true true) (cons' (row false false false) (const []))))

theorem header_poly : ComputableInPolyTime header encDefinitions encCNF := by
  exact flatMapWith (encP := encBool) (encA := encBinding) (encB := encRow)
    (bindingRows_poly.comp (snd encBool encBinding)) (const true) id'

private theorem hasRow_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.contains p.2)
    (encPair (encList encRow) encRow) encBool :=
  contains (fst (encList encRow) encRow) (snd (encList encRow) encRow)

set_option maxHeartbeats 650000 in
theorem strip_poly : ComputableInPolyTime (fun p : List Binding × CNF Nat => strip p.1 p.2) encProject encCNF := by
  have headers := header_poly.comp (fst encDefinitions encCNF)
  have test := bool_not.comp hasRow_poly
  exact filterWith test headers (snd encDefinitions encCNF)

set_option maxHeartbeats 650000 in
private theorem literalRows_poly :
    ComputableInPolyTime (fun p : List Binding × Literal Nat => literalRows p.1 p.2)
      (encPair encDefinitions encLit) encCNF := by
  let input := encPair encDefinitions encLit
  let q := fst input encBinding
  let d := snd input encBinding
  let sign := q.snd'.snd'
  have code := lookup_poly.comp ((fst encDefinitions encLit).prod (snd encDefinitions encLit).fst')
  have no := cons' (cons' (snd encDefinitions encLit) (const [])) (const [])
  have row (b : Bool) {f : (List Binding × Literal Nat) × Binding → Bool}
      (pol : ComputableInPolyTime f (encPair input encBinding) encBool) :=
    cons' (d.snd'.fst'.prod (const b)) (cons' (d.snd'.snd'.prod pol) (const []))
  exact optionElimWithInput code no
    (cons' (row true sign) (cons' (row false (bool_not.comp sign)) (const [])))

private theorem orForms_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => orForms p.1 p.2)
    (encPair encCNF encCNF) encCNF := by
  have appendRow := listAppend' (fst encRow encRow) (snd encRow encRow)
  have fill : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.map (p.2 ++ ·))
      (encPair encCNF encRow) encCNF :=
    mapWith (encP := encRow) (encA := encRow) (encB := encRow) appendRow
      (snd encCNF encRow) (fst encCNF encRow)
  exact flatMapWith (encP := encCNF) (encA := encRow) (encB := encRow) fill
    (snd encCNF encCNF) (fst encCNF encCNF)

set_option maxHeartbeats 650000 in
private theorem expandPrefix_poly (width : Nat) :
    ComputableInPolyTime (fun p : List Binding × Clause Nat => expand p.1 (p.2.take width))
      (encPair encDefinitions encRow) encCNF := by
  induction width with
  | zero => exact const [[]]
  | succ width ih =>
    let input := encPair encDefinitions encRow
    let q := fst input encLit
    let l := snd input encLit
    have first := (ComputableInPolyTime.head? encLit (encL := encRow)).comp (snd encDefinitions encRow)
    have expanded := literalRows_poly.comp (q.fst'.prod l)
    have rest := ih.comp (q.fst'.prod ((listTail encLit).comp q.snd'))
    have run := optionElimWithInput (body := fun (p : List Binding × Clause Nat) (l : Literal Nat) =>
      orForms (literalRows p.1 l) (expand p.1 (p.2.tail.take width)))
      first (const [[]]) (orForms_poly.comp (expanded.prod rest))
    exact run.of_enc_eq (by rintro ⟨defs,r⟩; cases r <;> rfl)

set_option maxHeartbeats 650000 in
theorem projectBounded_poly (width : Nat) :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => projectBounded width p.1 p.2) encProject encCNF := by
  exact flatMapWith (encP := encDefinitions) (encA := encRow) (encB := encRow)
    (expandPrefix_poly width) (fst encDefinitions encCNF) strip_poly

def projectThree (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  if f.all (fun r => decide (r.length ≤ 3)) then projectBounded 3 defs f else f

theorem projectThree_eq (defs : List Binding) (f : CNF Nat)
    (width : ∀ row ∈ f, row.length ≤ 3) : projectThree defs f = project defs f := by
  have check : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  simp [projectThree,check,projectBounded_eq 3 defs f width]

theorem projectThree_sat {defs : List Binding} (valid : Independent defs) {f : CNF Nat}
    (discovered : header defs ⊆ f) : (projectThree defs f).Satisfiable ↔ f.Satisfiable := by
  by_cases yes : f.all (fun r => decide (r.length ≤ 3)) = true
  · rw [projectThree_eq defs f (fun r hr => of_decide_eq_true (List.all_eq_true.mp yes r hr))]
    exact project_sat valid discovered
  · simp [projectThree,yes]

theorem projectThree_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => projectThree p.1 p.2) encProject encCNF := by
  have row : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) encRow encBool :=
    unary_le' (length_list encLit) (const 3)
  have test := allWithInput (encA := encRow) (test := fun (_ : List Binding × CNF Nat) (r : Clause Nat) =>
    decide (r.length ≤ 3)) (snd encDefinitions encCNF) (row.comp (snd encProject encRow))
  exact test.ite (projectBounded_poly 3) (snd encDefinitions encCNF)

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.projectThree_poly
#print axioms CanonicalResidual.ParityElimination.projectThree_sat
