import ResidualAffineCoverTwoCutsIteration
import ResidualAffineCoverTwoCutsLearningNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials)
open AffineCoverTwoCuts (Answer)
open DistinctSupports (support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good encode_sat shift_poly)

set_option maxRecDepth 14400
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev E := encEqn
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev QK := encPair Q G
private abbrev C := encPair QK D
private abbrev W := encPair C D
private abbrev O := encOption encBool

theorem pool_poly : ComputableInPolyTime pool G D := by
  let input := encPair G E
  let e := (fst input E).snd'
  let f := snd input E
  let each : ComputableInPolyTime (fun p : Equations × Eqn => p.1.map fun f => [f,p.2]) input D :=
    mapWithInput (f := fun (p : Equations × Eqn) f => [f,p.2]) (fst G E)
      (cons' f (cons' e (const [])))
  let product := flatMapWithInput (f := fun (ks : Equations) e => ks.map fun f => [f,e]) id' each
  exact (AutarkyProfile.dedup_poly G).comp product

theorem seed_poly : ComputableInPolyTime seed Q W := by
  let frame := (id'.prod keys_poly).prod (pool_poly.comp keys_poly)
  exact frame.prod (const [])

theorem premise_poly : ComputableInPolyTime premise W Q := by
  let root := (fst C D).fst'.fst'
  exact root.fst'.prod (listAppend' root.snd' (snd C D))

theorem sweep_poly : ComputableInPolyTime (fun p : Query × Equations => sweep p.1 p.2) QK D :=
  flatMapWithInput (f := withFirst) (snd Q G) withFirst_poly

attribute [local irreducible] keep sweep in
theorem tick_poly : ComputableInPolyTime tick W W := by
  let entry := encPair W D
  let left := fst entry G
  let d := snd entry G
  let discover := sweep_poly.comp (premise_poly.prod (fst C D).fst'.snd')
  let test : ComputableInPolyTime (fun p : (Stage × Denials) × Equations => keep p.1.1 p.1.2 p.2)
      (encPair entry G) encBool := by
    unfold keep
    exact bool_or' (contains left.fst'.snd' d) (contains left.snd' d)
  let select := filterWithInput (test := fun (p : Stage × Denials) d => keep p.1 p.2 d)
    (fst W D).fst'.snd' test
  exact (fst C D).prod (select.comp (id'.prod discover))

private def capacity (q : Query) : Nat := 3*(W (seed q)).length+1

theorem rounds_bits (q : Query) (n : Nat) :
    (W (tick^[n] (seed q))).length ≤ capacity q := by
  let s := seed q
  let next := tick^[n] s
  have shape : next.1 = s.1 ∧ next.2.Sublist s.1.2 := rounds_shape s n (List.nil_sublist _)
  have frame : (C s.1).length ≤ (W s).length := length_le_encPair_left C D s
  have bank : (D next.2).length ≤ (W s).length :=
    (length_encList_sublist G shape.2).trans ((length_le_encPair_right QK D s.1).trans frame)
  change (W next).length ≤ 3*(W s).length+1
  rw [length_encPair,shape.1]
  omega

theorem finish_poly : ComputableInPolyTime finish Q W := by
  let count := (length_list G).comp ((fst C D).snd'.comp seed_poly)
  have bound : PolyBounded (fun q : Query => (Q q).length) capacity :=
    ((PolyBounded.const 3).mul seed_poly.polyBounded_length).add (.const 1)
  exact iterate count seed_poly tick_poly bound (fun q n _ => rounds_bits q n)

theorem runFrom_poly : ComputableInPolyTime runFrom Q O := by
  let remainder := AffineCoverGrouped.Saturation.run_poly.comp (premise_poly.comp finish_poly)
  let code := optionElimWithInput (body := fun (_ : Query) b => some b)
    AffineCoverTwoCuts.fallback_poly remainder ((optionSome encBool).comp (snd Q encBool))
  exact code.of_enc_eq (fun q => by cases verdict : AffineCoverTwoCuts.fallback q <;> simp [runFrom,verdict])

theorem run_poly : ComputableInPolyTime run Q O :=
  runFrom_poly.comp AffineCoverGrouped.Saturation.close_poly

def runCNF (f : CNF Nat) : Answer :=
  if EUThreeSAT.syntaxCheck f then
    run (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f))
  else none

theorem runCNF_exact {f : CNF Nat} {bit : Bool} (hit : runCNF f = some bit) :
    bit = true ↔ f.Satisfiable := by
  unfold runCNF at hit
  split at hit
  · rename_i checked
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp checked
    have good := shift_good shape
    have nz : AffineCoverGuard.Linear.Nonzero (shift f) := by
      intro c hc zero
      obtain ⟨lit,used,eq⟩ := support_mem.mp zero
      have marked := List.all_eq_true.mp (good.2 c hc) lit used
      simp [eq] at marked
    have faithful := exists_congr (AffineCoverGuard.Restriction.ScopePair.Shared.compile_exact good.1 nz)
    have orig : AffineCoverLeaf.SAT (AffineCoverGuard.Linear.query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [AffineCoverGuard.Linear.query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (run_correct _ _ hit).trans (faithful.trans orig)
  · contradiction

theorem runCNF_poly : ComputableInPolyTime runCNF encCNF O :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    (run_poly.comp (AffineCoverGuard.Restriction.ScopePair.Shared.compile_poly.comp shift_poly)) (const none)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration

