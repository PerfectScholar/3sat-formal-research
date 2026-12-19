
import ResidualPrivateLinkWidthSafe
import ResidualQuarticReturnIndexedNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.WidthSafe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (tautology)
open ChainMatching.Resource.PrivateTickets
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat
private abbrev O := encOption B
private abbrev J := encPair N (encPair N N)
private abbrev Js := encList J
private abbrev Q := encPair C N

set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime

private theorem localSummary_poly : ComputableInPolyTime localSummary Q C := by
  let f := fst C N
  let ns := region_poly
  let es := localLinks_poly.comp ((links_poly.comp f).prod ns)
  exact summary_poly.comp (f.prod (ns.prod es))

private theorem ready_poly : ComputableInPolyTime ready Q B := by
  let narrow := unary_le' (length_list L) (const 3)
  let safe := bool_or' narrow HornPair.tautology_poly
  have allRows := allWithInput (test := fun (_ : Input) (r : Clause Nat) =>
    decide (r.length ≤ 3) || tautology r) localSummary_poly (safe.comp (snd Q R))
  exact allRows

theorem choose_poly : ComputableInPolyTime choose C (encOption J) := by
  let input := (fst C J).prod (snd C J).snd'.fst'
  exact findWithInput (test := fun (f : CNF Nat) (e : Link) => ready (f,e.2.1))
    links_poly (ready_poly.comp input)

private theorem strip_poly : ComputableInPolyTime strip C C :=
  filter (bool_not.comp HornPair.tautology_poly)

theorem step_poly : ComputableInPolyTime step C C := by
  let input := (fst C J).prod (snd C J).snd'.fst'
  exact optionElimWithInput (body := fun (f : CNF Nat) (e : Link) => strip (reduceAt (f,e.2.1)))
    choose_poly id' (strip_poly.comp (reduceAt_poly.comp input))

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  exact (iterate_spec (length_list R) id' step_poly
    (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl)
    (fun _ _ g _ h => (step_bits g).trans h)
    PolyBounded.self
    (fun _ _ _ _ h => h)).1

open PrivateWireContraction.CopyFold (fold fold_poly fold_sat)

def afterGuard (f : CNF Nat) : Option Bool :=
  let g := fold f
  if (choose g).isSome then
    ShortResolution.attemptCNF (FourLiteralReturn.Indexed.enrich (fold (prepare g)))
  else none

private theorem afterGuard_exact {f : CNF Nat} {b : Bool} (h : afterGuard f = some b) :
    b = true ↔ f.Satisfiable := by
  dsimp only [afterGuard] at h
  split at h
  · exact (ShortResolution.attemptCNF_sound h).trans
      ((exists_congr (FourLiteralReturn.Indexed.enrich_exact _)).trans
        ((fold_sat _).trans ((prepare_sat _).trans (fold_sat _))))
  · contradiction

attribute [local irreducible] fold choose prepare ShortResolution.attemptCNF FourLiteralReturn.Indexed.enrich in
private theorem afterGuard_poly : ComputableInPolyTime afterGuard C O := by
  let picked := optionIsSome choose_poly
  let checked := ShortResolution.attemptCNF_poly.comp
    (FourLiteralReturn.Indexed.enrich_poly.comp (fold_poly.comp prepare_poly))
  exact ((picked.ite checked (const none)).comp fold_poly).of_enc_eq (fun _ => rfl)

def attempt (f : CNF Nat) : Option Bool :=
  (MixedOrientation.readCNF f).elim none (fun g => afterGuard
    (PrivateWireContraction.prepare (MixedOrientation.compressed g)))

private theorem attempt_exact {f : CNF Nat} {b : Bool} (h : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases read : MixedOrientation.readCNF f with
  | none => simp [attempt,read] at h
  | some g =>
    have yes : afterGuard (PrivateWireContraction.prepare (MixedOrientation.normalized f)) = some b := by
      simpa [attempt,read,MixedOrientation.normalized] using h
    exact (afterGuard_exact yes).trans ((PrivateWireContraction.prepare_sat _).trans
      (MixedOrientation.normalized_exact read))

attribute [local irreducible] MixedOrientation.readCNF MixedOrientation.compressed
    PrivateWireContraction.prepare afterGuard in
private theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let allSteps := afterGuard_poly.comp (PrivateWireContraction.prepare_poly.comp MixedOrientation.compressed_poly)
  exact optionElimWithInput (body := fun (_ : CNF Nat) g =>
    afterGuard (PrivateWireContraction.prepare (MixedOrientation.compressed g)))
    MixedOrientation.readCNF_poly (const none) (allSteps.comp (snd C C))

def solve (f : CNF Nat) : Option Bool :=
  (FourLiteralReturn.Indexed.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (h : FourLiteralReturn.Indexed.solve f = some b) :
    solve f = some b := by simp [solve,h]

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases old : FourLiteralReturn.Indexed.solve f with
  | none => exact attempt_exact (by simpa [solve,old] using h)
  | some a => exact FourLiteralReturn.Indexed.solve_exact (by simpa [solve,old] using h)

theorem solve_poly : ComputableInPolyTime solve C O := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    FourLiteralReturn.Indexed.solve_poly attempt_poly ((optionSome B).comp (snd C B))
  exact run.of_enc_eq (fun f => by cases old : FourLiteralReturn.Indexed.solve f <;> simp [solve,old])

#print axioms choose_poly
#print axioms prepare_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.PrivateLinkComponents.Projection.WidthSafe
