import ResidualCNFParityEliminationMatching

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.PhaseJoin.AffineRows (encEqn)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 3000000
set_option maxRecDepth 9500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev P := encParityCNF
private abbrev O := encOption B

theorem oneParity_poly : ComputableInPolyTime oneParity Ns B := by
  exact beq (binary_mod' (length_list_binary N) (const 2)) (const 1)

private theorem variables_poly : ComputableInPolyTime AffineEquation.vars E Ns :=
  encAffineEquation_vars_polyTime N (id' (encIn := E))

private theorem needsZero_poly : ComputableInPolyTime needsZero E B :=
  bool_not.comp (beq (oneParity_poly.comp variables_poly)
    (encAffineEquation_rhs_polyTime N (id' (encIn := E))))

private theorem demand_poly : ComputableInPolyTime demand E R := by
  have lit : ComputableInPolyTime (fun v : Nat => (v,false)) N L := id'.prod (const false)
  exact (map lit).comp variables_poly

theorem demands_poly : ComputableInPolyTime demands G C := (map demand_poly).comp (filter needsZero_poly)

theorem positiveCheck_poly : ComputableInPolyTime positiveCheck C B := by
  let row := snd C R
  let size := (length_list L).comp row
  let short := unary_le' size (const (encOut := encUnary) 2)
  let occupied := bool_not.comp (decide_eq' size (const 0))
  have signs : ComputableInPolyTime (fun r : Clause Nat => r.all Prod.snd) R B :=
    allWithInput (test := fun (_ : Clause Nat) l => l.2) id' (snd R L).snd'
  have test := bool_and' (bool_and' occupied short) (signs.comp row)
  have rowTest : ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
    (!p.2.isEmpty && decide (p.2.length ≤ 2)) && p.2.all Prod.snd) (encPair C R) B := by
    exact test.of_enc_eq (fun ⟨_,r⟩ => by cases r <;> simp [Function.comp_apply])
  exact allWithInput id' rowTest

theorem separate_poly : ComputableInPolyTime separate S B := by
  let names := (CanonicalResidual.NAE.listFlatMap_poly variables_poly).comp (fst G C)
  let length := length_list N
  let distinct := (AutarkyProfile.dedup_poly N).comp names
  have compute := beq (length.comp distinct) (length.comp names)
  exact compute.of_enc_eq (fun s => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,beq_iff_eq,separate,decide_eq_true_eq,List.nodup_iff_length_dedup_eq])

theorem ready_poly : ComputableInPolyTime ready S B :=
  bool_and' separate_poly (positiveCheck_poly.comp (snd G C))

theorem choices_poly : ComputableInPolyTime choices S C := by
  have compute := ChoiceLeaf.trim_poly.comp ((snd G C).prod (demands_poly.comp (fst G C)))
  exact compute.of_enc_eq (fun _ => by unfold choices; rfl)

theorem solve_poly : ComputableInPolyTime solve S O := by
  let attempt := ChoiceMatching.attempt_poly.comp ((snd G C).prod choices_poly)
  have compute := ready_poly.ite attempt (const (encOut := O) none)
  exact compute.of_enc_eq (fun _ => by unfold solve; rfl)

theorem specialize_poly : ComputableInPolyTime specialize P O := by
  have compute := shapeCheck_poly.ite (solve_poly.comp Fundamental.prepare_poly)
    (const (encOut := O) none)
  exact compute.of_enc_eq (fun _ => by unfold specialize; rfl)

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  (specialize f).orElse (fun _ => ConditionalHull.Pair.run k f)

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (hit : run k f = some b) :
    b = true ↔ ∃ a,parityEval f a = true := by
  cases head : specialize f with
  | none => exact ConditionalHull.Pair.run_exact (by simpa [run,head] using hit)
  | some value =>
    have same : value = b := by simpa [run,head] using hit
    subst b
    exact specialize_exact head

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) P O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly specialize_poly (ConditionalHull.Pair.run_poly k)

def runRaw (k : Nat) (f : CNF Nat) : Option Bool := (compileVisible f).bind (run k)

theorem runRaw_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : runRaw k f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,parsed,decided⟩ := Option.bind_eq_some_iff.mp hit
  rw [run_exact decided]
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨model,sat,_⟩ := (compileVisible_exact f parsed a).mp fit
    exact ⟨model,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(compileVisible_exact f parsed a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem runRaw_poly (k : Nat) : ComputableInPolyTime (runRaw k) C O := by
  have compute := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C P))
  exact compute.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching
