import ResidualAffineSignalExteriorSupportCliqueCorePolarQuotient

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

set_option maxRecDepth 8200
set_option maxHeartbeats 5500000

def solve (q : Source) : Option Bool :=
  (compile q).bind fun f => if fits f then some (TwoSAT.solve f) else none

def run (f : CNF Nat) : Option Bool := (Entry.recognize f).bind solve

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := (run f).orElse fun _ => Core.solveCNF cap f

theorem solve_exact {q : Source} {b : Bool} (answer : solve q = some b) : b = true ↔ realizes q := by
  obtain ⟨f,ready,result⟩ := Option.bind_eq_some_iff.mp answer
  split at result
  · rename_i thin
    have width : ∀ r ∈ f,r.length ≤ 2 := fun r used => of_decide_eq_true (List.all_eq_true.mp thin r used)
    cases Option.some.inj result
    exact ((TwoSAT.solve_eq_true_iff f).trans (and_iff_right width)).trans (compile_sat ready)
  · contradiction

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨q,ready,result⟩ := Option.bind_eq_some_iff.mp answer
  exact (solve_exact result).trans (exists_congr (fun a => (Entry.recognize_exact ready a).symm))

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  cases ready : run f with
  | none => exact Core.solveCNF_exact (by simpa [solveCNF,ready] using answer)
  | some c =>
    have eq : c = b := Option.some.inj (by simpa [solveCNF,ready] using answer)
    exact eq ▸ run_exact ready

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : Core.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases ready : run f with
  | none => simpa [solveCNF,ready] using prior
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((run_exact ready).trans (Core.solveCNF_exact prior).symm)
    simp [solveCNF,ready,eq]

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev S := encPair C D
private abbrev O := encOption B
private abbrev W := encPair V D

theorem keyOf_poly : ComputableInPolyTime keyOf R N := by
  let head := listHeadDWithInput (id' (encIn := R)) (const (encOut := L) (0,false))
  exact binary_div' head.fst' (const 2)

theorem paired_poly : ComputableInPolyTime paired R B := by
  let want := Encoding.denial_poly.comp keyOf_poly
  have backwards : ComputableInPolyTime (List.reverse : Clause Nat → Clause Nat) R R := by fun_prop
  exact bool_or' (beq id' want) (beq backwards want)

theorem signed_poly : ComputableInPolyTime signed N L :=
  (binary_div' id' (const 2)).prod (beq (binary_mod' id' (const 2)) (const 1))

theorem signedRow_poly : ComputableInPolyTime signedRow V R :=
  (AutarkyProfile.dedup_poly L).comp (ComputableInPolyTime.map signed_poly)

theorem tautology_poly : ComputableInPolyTime tautology R B := by
  let l := snd R L
  let opposite := l.fst'.prod (bool_not.comp l.snd')
  exact anyWithInput (test := fun (r : Clause Nat) l => r.contains (l.1,!l.2)) id'
    (contains (fst R L) opposite)

theorem discharged_poly : ComputableInPolyTime discharged (encPair V R) B := by
  let q := fst (encPair V R) L
  let l := snd (encPair V R) L
  let free := anyWithInput (test := fun (p : Names × Clause Nat) l => !p.1.contains l.1) (snd V R)
    (bool_not.comp (contains q.fst' l.fst'))
  exact bool_or' free (tautology_poly.comp (snd V R))

theorem quotient_poly : ComputableInPolyTime quotient W C := by
  let q := fst W R
  let filterRow := bool_not.comp (discharged_poly.comp (q.fst'.prod (snd W R)))
  let listed := (ComputableInPolyTime.map signedRow_poly).comp (snd V D)
  exact filterWithInput (test := fun (p : Names × Demands) row => !discharged (p.1,row)) listed filterRow

theorem compile_poly : ComputableInPolyTime compile S (encOption C) := by
  let board := fst C D
  let ready := allWithInput (test := fun (_ : Source) row => paired row) board (paired_poly.comp (snd S R))
  let names := (ComputableInPolyTime.map keyOf_poly).comp board
  let convert := quotient_poly.comp (names.prod (snd C D))
  exact ready.ite ((optionSome C).comp convert) (const none)

theorem solve_poly : ComputableInPolyTime solve S O := by
  let f := snd S C
  let solver := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp f)
  let answer := (ExteriorPeel.fits_poly.comp f).ite solver (const none)
  exact (optionElimWithInput (body := fun (_ : Source) g => if fits g then some (TwoSAT.solve g) else none)
    compile_poly (const none) answer).of_enc_eq (fun q => by cases h : compile q <;> simp [solve,h])

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) q => solve q) Entry.recognize_poly (const none)
    (solve_poly.comp (snd C S))).of_enc_eq (fun f => by cases prepared : Entry.recognize f <;> simp [run,prepared])

theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (Core.solveCNF_poly cap)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient
