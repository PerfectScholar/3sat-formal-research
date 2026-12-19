import ResidualChainResourceDemandTrim
import ResidualChainResourceLiftingNative

namespace CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 730000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ds := encList Ns
private abbrev B := encBool
private abbrev O := encOption B
private abbrev W := encPair C (encPair Ns (encPair Ns Ns))
private abbrev Q := encPair (encPair C Ds) Ns
private abbrev G := encPair C (encPair Ns Ds)

private theorem clash_check_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => clash p.1 p.2.1 p.2.2)
      (encPair C (encPair N N)) B := by
  let frame := fst C (encPair N N)
  let q := snd C (encPair N N)
  let x := (q.fst').prod (const (encOut := B) false)
  let y := (q.snd').prod (const (encOut := B) false)
  let xy := cons' x (cons' y (const (encOut := R) []))
  let yx := cons' y (cons' x (const (encOut := R) []))
  exact bool_or' (contains frame xy) (contains frame yx)

theorem twoCheck_poly : ComputableInPolyTime
    (fun p : CNF Nat × List Nat × List Nat × List Nat => twoCheck p.1 p.2.1 p.2.2.1 p.2.2.2) W B := by
  let q := fst W N
  let x := snd W N
  let K := encPair W N
  let h := fst K N
  let y := snd K N
  let inTarget := contains h.fst'.snd'.fst' y
  let conflict := clash_check_poly.comp (h.fst'.fst'.prod (h.snd'.prod y))
  let against := allWithInput
    (test := fun (p : (CNF Nat × List Nat × List Nat × List Nat) × Nat) y =>
      p.1.2.1.contains y || clash p.1.1 p.2 y)
    q.snd'.snd'.snd' (bool_or' inTarget conflict)
  exact allWithInput
    (test := fun (p : CNF Nat × List Nat × List Nat × List Nat) x =>
      p.2.1.contains x || p.2.2.2.all fun y => p.2.1.contains y || clash p.1 x y)
    (snd C (encPair Ns (encPair Ns Ns))).snd'.fst' (bool_or' (contains q.snd'.fst' x) against)

private theorem shorter_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Demands) × List Nat => shorter p.1.2 p.2) Q Ds := by
  let p := fst Q Ns
  let len := length_list N
  let rows := (fst (encPair C Ds) Ns).snd'
  exact filterWithInput (test := fun (q : (CNF Nat × Demands) × List Nat) r => decide (r.length < q.2.length))
    rows (unary_lt' (len.comp (snd Q Ns)) (len.comp p.snd'))

private theorem discharge_candidates_poly : ComputableInPolyTime
    (fun p : CNF Nat × List Nat × Demands => p.2.2.any fun a => p.2.2.any fun b => twoCheck p.1 p.2.1 a b) G B := by
  let K := encPair G Ns
  let q := fst G Ns
  let h := fst K Ns
  let frame := h.fst'.fst'
  let target := h.fst'.snd'.fst'
  let rows := q.snd'.snd'
  let a := h.snd'
  let b := snd K Ns
  let test := twoCheck_poly.comp (frame.prod (target.prod (a.prod b)))
  let someB := anyWithInput (test := fun (p : (CNF Nat × List Nat × Demands) × List Nat) b =>
    twoCheck p.1.1 p.1.2.1 p.2 b) rows test
  exact anyWithInput (test := fun (p : CNF Nat × List Nat × Demands) a =>
    p.2.2.any fun b => twoCheck p.1 p.2.1 a b) (snd C (encPair Ns Ds)).snd' someB

theorem discharge_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Demands) × List Nat => discharge p.1.1 p.1.2 p.2) Q B :=
  discharge_candidates_poly.comp
    ((fst (encPair C Ds) Ns).fst'.prod ((snd (encPair C Ds) Ns).prod shorter_poly))

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => trim p.1 p.2) (encPair C Ds) Ds :=
  filterWithInput (test := fun (p : CNF Nat × Demands) r => !discharge p.1 p.2 r)
    (snd C Ds) (bool_not.comp discharge_poly)

theorem trim_enc_length (table : CNF Nat) (rows : Demands) :
    (Ds (trim table rows)).length ≤ (Ds rows).length :=
  length_encList_sublist Ns (trim_sublist table rows)

def trimmed (f : CNF Nat) : Demands := trim (collisionTable f) (demands f)

theorem trimmed_poly : ComputableInPolyTime trimmed C Ds := trim_poly.comp (collisionTable_poly.prod demands_poly)

def accept (f : CNF Nat) (b : Bool) : Option Bool :=
  if b then if checked f then some true else none else some false

def inspect (f : CNF Nat) : Option Bool := (attempt f (trimmed f)).elim none (accept f)

attribute [local irreducible] attempt checked in
theorem inspect_exact {f : CNF Nat} {answer : Bool} (found : inspect f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases result : attempt f (trimmed f) with
  | none => simp [inspect,result] at found
  | some b =>
    have exactOn := (attempt_exact result).trans (project_trim_sat f (demands f))
    cases b
    · have no : ¬ f.Satisfiable := fun ⟨a,yes⟩ => Bool.false_ne_true (exactOn.mpr ⟨a,project_model yes⟩)
      have same : answer = false := by simpa [inspect,result,accept] using found.symm
      simp [same,no]
    · by_cases ready : checked f = true
      · have same : answer = true := by simpa [inspect,result,accept,ready] using found.symm
        rw [same]
        exact exactOn.trans (checked_sat ready)
      · simp [inspect,result,accept,ready] at found

attribute [local irreducible] attempt checked trimmed in
theorem inspect_poly : ComputableInPolyTime inspect C O := by
  let entered := attempt_poly.comp (id'.prod trimmed_poly)
  let ok := checked_poly.comp (fst C B)
  let yes := ok.ite (const (encOut := O) (some true)) (const none)
  let no := const (encIn := encPair C B) (encOut := O) (some false)
  exact optionElimWithInput (body := fun f b => accept f b) entered (const none) ((snd C B).ite yes no)

def solve (f : CNF Nat) : Option Bool := (inspect f).orElse (fun _ => Lifting.solve f)

attribute [local irreducible] inspect Lifting.solve in
theorem solve_exact {f : CNF Nat} {answer : Bool} (found : solve f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases h : inspect f with
  | none => exact Lifting.solve_exact (by simpa [solve,h] using found)
  | some b =>
    have same : b = answer := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect Lifting.solve in
theorem solve_extends {f : CNF Nat} {answer : Bool} (old : Lifting.solve f = some answer) :
    solve f = some answer := by
  cases h : inspect f with
  | none => simp [solve,h,old]
  | some b =>
    have same : b = answer := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (Lifting.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly : ComputableInPolyTime solve C O :=
  BinaryTorsoPath.Mixed.orElse_poly inspect_poly Lifting.solve_poly

end CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim
