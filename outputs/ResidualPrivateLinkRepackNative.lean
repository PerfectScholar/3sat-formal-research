import ResidualPrivateLinkRepack
import ResidualPrivateLinkWidthSafeNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.Repack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChainMatching.Resource.PrivateTickets
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback
open PrivateWireContraction.CopyFold (fold fold_poly fold_sat)

set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev O := encOption B
private abbrev J := encPair N (encPair N N)
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev Q := encPair C N
private abbrev F := encPair Ns Js
private abbrev V := encPair F R

private theorem collect_poly : ComputableInPolyTime collect Q F := by
  let es := localLinks_poly.comp ((links_poly.comp (fst C N)).prod region_poly)
  exact region_poly.prod es

private theorem keys_poly :
    ComputableInPolyTime (fun s : Frame => s.2.map Prod.fst) F Ns :=
  (map (fst N (encPair N N))).comp (snd Ns Js)

private theorem read_poly : ComputableInPolyTime read Q V := by
  let fields := collect_poly.fst'.prod (keys_poly.comp collect_poly)
  exact collect_poly.prod (border_poly.comp ((fst C N).prod fields))

private theorem void_poly : ComputableInPolyTime void V B := by
  let view := fst F R
  let covered := unary_le' ((length_list N).comp view.fst') ((length_list J).comp view.snd')
  exact bool_or' covered (HornPair.tautology_poly.comp (snd F R))

theorem ready_poly : ComputableInPolyTime ready Q B := by
  let total := (length_list N).comp (fst F R).fst'
  let edge := unary_lt' ((length_list L).comp (snd F R)) (unary_add' total (const 2))
  exact (bool_or' void_poly edge).comp read_poly

private theorem body_poly : ComputableInPolyTime body V C := by
  let split := CanonicalResidual.ProjectionWidth.RelayChain.split_poly.comp
    ((keys_poly.comp (fst F R)).prod (snd F R))
  exact void_poly.ite (const []) split

theorem replace_poly : ComputableInPolyTime replace Q C :=
  listAppend' (outside_poly.comp ((fst C N).prod collect_poly.fst')) (body_poly.comp read_poly)

theorem choose_poly : ComputableInPolyTime choose C (encOption J) := by
  let args := (fst C J).prod (snd C J).snd'.fst'
  exact findWithInput (test := fun (f : CNF Nat) (e : Link) => ready (f,e.2.1))
    links_poly (ready_poly.comp args)

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun (f : CNF Nat) (e : Link) => replace (f,e.2.1))
    choose_poly id' (replace_poly.comp ((fst C J).prod (snd C J).snd'.fst'))

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  exact (iterate_spec (length_list R) id' step_poly
    (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl)
    (fun _ _ g _ h => (step_bits g).trans h)
    PolyBounded.self
    (fun _ _ _ _ h => h)).1

def checkPrepared (f : CNF Nat) : Option Bool :=
  if (choose f).isSome then
    ShortResolution.attemptCNF (FourLiteralReturn.Indexed.enrich (fold (prepare f)))
  else none

theorem checkPrepared_exact {f : CNF Nat} {b : Bool} (out : checkPrepared f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold checkPrepared at out
  split at out
  · exact (ShortResolution.attemptCNF_sound out).trans
      ((exists_congr (FourLiteralReturn.Indexed.enrich_exact _)).trans
        ((fold_sat _).trans (prepare_sat _)))
  · contradiction

attribute [local irreducible] fold choose prepare ShortResolution.attemptCNF FourLiteralReturn.Indexed.enrich in
theorem checkPrepared_poly : ComputableInPolyTime checkPrepared C O := by
  let prepared := FourLiteralReturn.Indexed.enrich_poly.comp (fold_poly.comp prepare_poly)
  exact (optionIsSome choose_poly).ite (ShortResolution.attemptCNF_poly.comp prepared) (const none)

def attempt (f : CNF Nat) : Option Bool :=
  (MixedOrientation.readCNF f).elim none (fun g =>
    checkPrepared (fold (PrivateWireContraction.prepare (MixedOrientation.compressed g))))

private theorem attempt_exact {f : CNF Nat} {b : Bool} (out : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases read : MixedOrientation.readCNF f with
  | none => simp [attempt,read] at out
  | some g =>
    have checked : checkPrepared (fold (PrivateWireContraction.prepare (MixedOrientation.normalized f))) = some b := by
      simpa [attempt,read,MixedOrientation.normalized] using out
    exact (checkPrepared_exact checked).trans
      ((fold_sat _).trans ((PrivateWireContraction.prepare_sat _).trans (MixedOrientation.normalized_exact read)))

attribute [local irreducible] MixedOrientation.readCNF MixedOrientation.compressed
    PrivateWireContraction.prepare fold checkPrepared in
private theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let run := checkPrepared_poly.comp (fold_poly.comp (PrivateWireContraction.prepare_poly.comp MixedOrientation.compressed_poly))
  exact optionElimWithInput (body := fun (_ : CNF Nat) g =>
    checkPrepared (fold (PrivateWireContraction.prepare (MixedOrientation.compressed g))))
    MixedOrientation.readCNF_poly (const none) (run.comp (snd C C))

def solve (f : CNF Nat) : Option Bool := (WidthSafe.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (out : WidthSafe.solve f = some b) :
    solve f = some b := by simp [solve,out]

theorem solve_exact {f : CNF Nat} {b : Bool} (out : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : WidthSafe.solve f with
  | none => exact attempt_exact (by simpa [solve,old] using out)
  | some a => exact WidthSafe.solve_exact (by simpa [solve,old] using out)

theorem solve_poly : ComputableInPolyTime solve C O := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    WidthSafe.solve_poly attempt_poly ((optionSome B).comp (snd C B))
  exact run.of_enc_eq (fun f => by cases old : WidthSafe.solve f <;> simp [solve,old])

def Image (g : CNF Nat) : Prop :=
  ∃ f : CNF Nat, PrivateWireContraction.CopyFold.FoldedImage f ∧ g = prepare f

theorem image_fixed {g : CNF Nat} (h : Image g) : choose g = none := by
  obtain ⟨f,_,rfl⟩ := h
  exact prepare_fixed f

attribute [local irreducible] prepare fold PrivateWireContraction.Image.projectedHard in
theorem image_hard : NPHard C {g : CNF Nat | Image g ∧ g.Satisfiable} := by
  let reduced (f : CNF Nat) := prepare (fold (PrivateWireContraction.Image.projectedHard f))
  have source : ComputableInPolyTime PrivateWireContraction.Image.projectedHard C C :=
    PrivateWireContraction.Image.projectedHard_poly
  have folded : ComputableInPolyTime (fold ∘ PrivateWireContraction.Image.projectedHard) C C :=
    fold_poly.comp source
  have machine : ComputableInPolyTime reduced C C := prepare_poly.comp folded
  apply ThreeSAT_npHard.trans
  refine ⟨reduced,machine,fun f => ?_⟩
  change f ∈ ThreeSAT ↔ Image (reduced f) ∧ (reduced f).Satisfiable
  have arrives : Image (reduced f) := ⟨_,⟨f,rfl⟩,rfl⟩
  rw [and_iff_right arrives]
  exact ((prepare_sat _).trans ((fold_sat _).trans (PrivateWireContraction.Image.projectedHard_exact f))).symm

theorem P_eq_NP_of_image_decider (decideCore : CNF Nat → Bool)
    (time : ComputableInPolyTime decideCore C B)
    (correct : ∀ g, Image g → (decideCore g = true ↔ g.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PrivateWireContraction.CopyFold.P_eq_NP_of_folded_decider (decideCore ∘ prepare) (time.comp prepare_poly)
    (fun f folded => (correct _ ⟨f,folded,rfl⟩).trans (prepare_sat f)) enc

#print axioms ready_poly
#print axioms replace_poly
#print axioms prepare_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly
#print axioms image_hard
#print axioms P_eq_NP_of_image_decider

end CanonicalResidual.PrivateLinkComponents.Projection.Repack
