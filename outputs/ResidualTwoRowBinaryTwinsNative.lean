import ResidualTwoRowBinaryTwinsScan
import ResidualBinaryClauseMinimumEntry

namespace CanonicalResidual.Twin.BinaryConsequences

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

set_option maxRecDepth 7600
set_option maxHeartbeats 650000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Q := encPair C R
private abbrev D := encPair Q L
private abbrev S := encPair R R

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem without_poly : ComputableInPolyTime without (encPair R L) R := by
  exact filterWithInput (test := fun (p : ClauseList × Lit) l => l != p.2) (fst R L)
    (bool_not.comp (beq (snd (encPair R L) L) (fst (encPair R L) L).snd'))

private theorem included_poly : ComputableInPolyTime included S B := by
  exact allWithInput (test := fun (p : ClauseList × ClauseList) l => p.2.contains l) (fst R R)
    (contains (fst S L).snd' (snd S L))

private theorem target_poly : ComputableInPolyTime
    (fun p : (CNF Nat × ClauseList) × Lit => (p.1.1,(opposite p.2,without (p.1.2,p.2))))
    D (encPair C (encPair L R)) := by
  let chosen := snd Q L
  exact (fst Q L).fst'.prod ((opposite_poly.comp chosen).prod (without_poly.comp ((fst Q L).snd'.prod chosen)))

private abbrev T := encPair C (encPair L R)

private theorem present_poly : ComputableInPolyTime (fun p : CNF Nat × (Lit × ClauseList) =>
    p.1.any fun s => included (s,p.2.1 :: p.2.2)) T B := by
  let p := fst T R
  let body := cons' p.snd'.fst' p.snd'.snd'
  exact anyWithInput (test := fun (p : CNF Nat × (Lit × ClauseList)) s => included (s,p.2.1 :: p.2.2))
    (fst C (encPair L R)) (included_poly.comp ((snd T R).prod body))

private theorem choose_poly : ComputableInPolyTime (fun p : CNF Nat × (Lit × ClauseList) =>
    if p.2.2.length == 2 && p.1.any (fun s => included (s,p.2.1 :: p.2.2)) then [p.2.2] else []) T C := by
  let tail := (snd C (encPair L R)).snd'
  exact (bool_and' (beq ((length_list L).comp tail) (const (encOut := encUnary) 2)) present_poly).ite
    (cons' tail (const [])) (const [])

theorem candidate_poly : ComputableInPolyTime candidate D C :=
  (choose_poly.comp target_poly).of_enc_eq (fun _ => rfl)

private theorem row_proposals_poly : ComputableInPolyTime (fun p : CNF Nat × ClauseList =>
    p.2.flatMap fun l => candidate (p,l)) Q C :=
  flatMapWithInput (f := fun (p : CNF Nat × ClauseList) l => candidate (p,l)) (snd C R) candidate_poly

theorem proposals_poly : ComputableInPolyTime proposals C C := by
  unfold proposals
  exact flatMapWithInput (encIn := C) (encA := R) (encB := R)
    (f := fun (f : CNF Nat) (r : ClauseList) => r.flatMap fun l => candidate ((f,r),l)) id' row_proposals_poly

theorem learn_poly : ComputableInPolyTime learn C C :=
  (AutarkyProfile.dedup_poly R).comp proposals_poly

private abbrev F := encPair C C
private abbrev FR := encPair F R

private theorem covered_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × ClauseList =>
    p.1.1.any fun d => included (d,p.2)) FR B :=
  anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × ClauseList) d => included (d,p.2))
    (fst F R).fst' (included_poly.comp ((snd FR R).prod (fst FR R).snd'))

private theorem retained_poly : ComputableInPolyTime retained F C :=
  filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !p.1.any fun d => included (d,r))
    (snd C C) (bool_not.comp covered_poly)

private theorem foldWith_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.1 ++ retained p) F C :=
  listAppend' (fst C C) retained_poly

theorem foldRows_poly : ComputableInPolyTime foldRows C C :=
  (foldWith_poly.comp (learn_poly.prod id')).of_enc_eq (fun _ => rfl)

def prepare (f : CNF Nat) : Option (CNF Nat) :=
  let small := learn f
  if small.isEmpty then none else some (small ++ retained (small,f))

theorem prepare_poly : ComputableInPolyTime prepare C (encOption C) := by
  have step : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      if p.1.isEmpty then none else some (p.1 ++ retained p)) F (encOption C) :=
    ((listIsEmpty' R).comp (fst C C)).ite (const none) ((optionSome C).comp foldWith_poly)
  exact (step.comp (learn_poly.prod id')).of_enc_eq (fun _ => rfl)

def run (f : CNF Nat) : Option Bool := (prepare f).bind Core.BinaryMinimum.finish

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  have result : (if (learn f).isEmpty then none else some (foldRows f)).bind Core.BinaryMinimum.finish = some b := answer
  split at result
  · contradiction
  · exact (Core.BinaryMinimum.finish_exact (by simpa only [Option.bind_some] using result)).trans (foldRows_sat f)

theorem run_poly : ComputableInPolyTime run C (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => Core.BinaryMinimum.finish g) prepare_poly (const none)
    (Core.BinaryMinimum.finish_poly.comp (snd C C))).of_enc_eq (fun f => by cases h : prepare f <;> simp [run,h])

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (run f).orElse fun _ => Core.BinaryMinimum.solveCNF cap f

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases branch : run f with
  | none => exact Core.BinaryMinimum.solveCNF_exact (by simpa [solveCNF,branch] using answer)
  | some c =>
    have same : c = b := by simpa [solveCNF,branch] using answer
    exact same ▸ run_exact branch

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool}
    (prior : Core.BinaryMinimum.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases branch : run f with
  | none => simp [solveCNF,branch,prior]
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((run_exact branch).trans (Core.BinaryMinimum.solveCNF_exact prior).symm)
    simp [solveCNF,branch,same]

theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (Core.BinaryMinimum.solveCNF_poly cap)

end CanonicalResidual.Twin.BinaryConsequences
