import ResidualAffineSignalExteriorSupportCliqueCore
import ResidualAffineSignalExteriorSupportCliquePeelEntry

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Triangle (Edges)

set_option maxRecDepth 8100
set_option maxHeartbeats 5400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev D := encList V
private abbrev Es := encList (encPair N N)
private abbrev C := encCNF
private abbrev S := encPair C D
private abbrev R := encPair V B
private abbrev G := encPair Es D
private abbrev O := encOption B
private abbrev Q := encPair G V
private abbrev X := encPair Es V

theorem tuples_poly (k : Nat) : ComputableInPolyTime (tuples k) V D := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let H := encPair V D
    let start := (id' (encIn := V)).prod ih
    let ctx := fst (encPair H N) V
    let build := cons' ctx.snd' (snd (encPair H N) V)
    let copy := mapWithInput (f := fun (p : (Names × List Names) × Nat) xs => p.2 :: xs)
      (fst H N).snd' build
    exact (flatMapWithInput (f := fun (p : Names × List Names) x => p.2.map (x :: ·))
      (fst V D) copy).comp start

theorem bounded_poly (k : Nat) : ComputableInPolyTime (bounded k) V D := by
  induction k with
  | zero => exact const []
  | succ k ih => exact listAppend' ih (tuples_poly (k+1))

theorem good_poly : ComputableInPolyTime good X B := by
  let xs := snd Es V
  exact bool_and' (beq ((AutarkyProfile.dedup_poly N).comp xs) xs) allClique_poly

theorem hit_poly (k : Nat) : ComputableInPolyTime (hit k) Q B := by
  let in_ := fst Q V
  let xs := snd Q V
  let test := bool_and' (good_poly.comp (in_.fst'.fst'.prod xs)) (hitsCheck_poly.comp (in_.fst'.snd'.prod xs))
  exact anyWithInput (test := fun (q : Graph × Names) xs => good (q.1.1,xs) && hitsCheck (q.1.2,xs))
    ((bounded_poly k).comp (snd G V)) test

theorem large_poly (k : Nat) : ComputableInPolyTime (large k) X B :=
  anyWithInput (test := fun (q : Edges × Names) xs => good (q.1,xs)) ((tuples_poly (k+1)).comp (snd Es V))
    (good_poly.comp ((fst X V).fst'.prod (snd X V)))

theorem small_poly (k : Nat) : ComputableInPolyTime (small k) Q O := by
  let isLarge := (large_poly k).comp ((fst G V).fst'.prod (snd G V))
  exact (hit_poly k).ite (const (some true)) (isLarge.ite (const none) (const (some false)))

theorem finishCore_poly (k : Nat) : ComputableInPolyTime (fun p : Graph × Scan => finishCore k p.1 p.2) (encPair G R) O := by
  let old := snd G R
  let bare := (small_poly k).comp ((fst G R).prod old.fst')
  let empty := (listIsEmpty' N).comp old.fst'
  exact (old.snd'.ite (const (some true)) (empty.ite (const (some false)) bare)).of_enc_eq (fun p => by
    cases seen : p.2.2 <;> cases blank : p.2.1.isEmpty <;> simp [finishCore,CliquePeel.finish,seen,blank])

theorem decideGraph_poly (k : Nat) : ComputableInPolyTime (decideGraph k) Q O :=
  (finishCore_poly k).comp ((fst G V).prod CliquePeel.close_poly)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S O := by
  let q := fst S V
  let pool := snd S V
  let es := edges_poly.comp (q.fst'.prod pool)
  let reuse := ((es.prod q.snd').prod pool)
  let live := ((decideGraph_poly k).comp reuse).comp ((id' (encIn := S)).prod CliquePeel.viable_poly)
  let empty := (listIsEmpty' V).comp (snd C D)
  let classify := (TwoSAT.computableInPolyTime_solve.comp (fst C D)).ite (empty.ite (const (some true)) live) (const (some false))
  exact (ExteriorPeel.fits_poly.comp (fst C D)).ite classify (const none)

def solveCNF (k : Nat) (f : CNF Nat) : Option Bool := (Entry.recognize f).bind (solve k)

theorem solveCNF_exact {k : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF k f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨q,ready,result⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_exact result).trans (exists_congr (fun a => (Entry.recognize_exact ready a).symm))

theorem solveCNF_retains {k : Nat} {f : CNF Nat} {b : Bool} (prior : Entry.solveCNF f = some b) : solveCNF k f = some b := by
  obtain ⟨q,ready,result⟩ := Option.bind_eq_some_iff.mp prior
  exact Option.bind_eq_some_iff.mpr ⟨q,ready,solve_retains result⟩

theorem solveCNF_poly (k : Nat) : ComputableInPolyTime (solveCNF k) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) q => solve k q) Entry.recognize_poly (const none)
    ((solve_poly k).comp (snd C S))).of_enc_eq (fun f => by cases prepared : Entry.recognize f <;> simp [solveCNF,prepared])

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core
