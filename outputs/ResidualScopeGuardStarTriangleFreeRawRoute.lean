import ResidualScopeGuardStarTriangleFreeRawImage
import ResidualScopeGuardStarTriangleFreeRawNative
import ResidualPrivateLinkSaturation
import ResidualWidePairFeedbackFrameBoundary

/-! Insert checked attachment removal before the certified private-link
solver. The old portfolio remains available after an abstention. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WidePairSupport
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open CanonicalResidual.PrivateLinkComponents.Projection
open Padding (Gadget)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def input (f : CNF Nat) : CNF Nat :=
  if FeedbackPadding.recognizes f then FeedbackPadding.decode f else f

theorem input_exact (f : CNF Nat) : (input f).Satisfiable ↔ f.Satisfiable := by
  unfold input
  split
  · rename_i trusted
    obtain ⟨_,eq⟩ := (FeedbackPadding.recognizes_exact f).mp trusted
    exact (FeedbackPadding.pad_sat (FeedbackPadding.decode f)).symm.trans
      (by rw [← eq])
  · rfl

theorem input_poly : ComputableInPolyTime input C C :=
  FeedbackPadding.recognizes_poly.ite FeedbackPadding.decode_poly id'

def tryPrivate (g : Gadget) (f : CNF Nat) : Option Bool :=
  (extract g (input f)).elim none Saturation.run

theorem tryPrivate_exact {g : Gadget} {f : CNF Nat} {b : Bool} (hit : tryPrivate g f = some b) :
    b = true ↔ f.Satisfiable := by
  cases check : extract g (input f) with
  | none => simp [tryPrivate,check] at hit
  | some out =>
    have answer : Saturation.run out = some b := by simpa [tryPrivate,check] using hit
    exact (Saturation.run_exact answer).trans ((extract_exact check).trans (input_exact f))

theorem tryPrivate_poly (g : Gadget) : ComputableInPolyTime (tryPrivate g) C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) out => Saturation.run out)
    ((extract_poly g).comp input_poly) (const none)
    (Saturation.run_poly.comp (snd C C))

def decide (g : Gadget) (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryPrivate g f).orElse (fun _ => IndexedProbing.Closure.decideCNF k cap f)

theorem decide_exact {g : Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decide g k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases new : tryPrivate g f with
  | none => exact IndexedProbing.Closure.decideCNF_exact (by simpa [decide,new] using hit)
  | some answer =>
    have eq : answer = b := by simpa [decide,new] using hit
    subst b
    exact tryPrivate_exact new

theorem decide_retains {g : Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : IndexedProbing.Closure.decideCNF k cap f = some b) : decide g k cap f = some b := by
  cases new : tryPrivate g f with
  | none => simpa [decide,new] using old
  | some answer =>
    have same := Bool.eq_iff_iff.mpr ((tryPrivate_exact new).trans
      (IndexedProbing.Closure.decideCNF_exact old).symm)
    simp [decide,new,same]

theorem decide_poly (g : Gadget) (k cap : Nat) : ComputableInPolyTime (decide g k cap) C O := by
  have route := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (tryPrivate_poly g)
    (IndexedProbing.Closure.decideCNF_poly k cap) ((optionSome B).comp (snd C B))
  exact route.of_enc_eq (fun f => by cases result : tryPrivate g f <;> simp [decide,result])

theorem tryPrivate_on_padded_encode (g : Gadget) (paint : Site → Nat) {f : CNF Nat}
    (shape : Padding.Shape (SharedPads.encode g paint f)) :
    tryPrivate g (FeedbackPadding.pad (SharedPads.encode g paint f)) = Saturation.run (bare f) := by
  simp [tryPrivate,input,FeedbackPadding.recognizes_pad shape,FeedbackPadding.decode_pad,extract_encode]

theorem decide_on_images (g : Gadget) (k cap : Nat) (f : CNF Nat) :
    decide g k cap (FeedbackPadding.pad (compactThreeSAT g f)) =
      Saturation.run (bare (boundedSource f)) := by
  have fresh : tryPrivate g (FeedbackPadding.pad (compactThreeSAT g f)) =
      Saturation.run (bare (boundedSource f)) := tryPrivate_on_padded_encode g _ (compactThreeSAT_shape g f)
  rw [decide,fresh,FeedbackPadding.FrameBoundary.recognized_declines
      (FeedbackPadding.recognizes_pad (compactThreeSAT_shape g f)) k cap]
  cases Saturation.run (bare (boundedSource f)) <;> rfl

theorem bare_rows (f : CNF Nat) : (bare f).length = 4*f.length := by
  have count : (sites f).length = 3*f.length := by
    simp [sites,slots,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  simp [bare,count]
  omega

theorem bare_reduction_poly (g : Gadget) :
    ComputableInPolyTime (fun f => bare (boundedSource f)) C C := by
  let computed := (extract_poly g).comp (compactThreeSAT_poly g)
  let output := optionElimWithInput (body := fun (_ : CNF Nat) out => out) computed
    (const (encOut := C) ([] : CNF Nat)) (snd C C)
  refine output.of_enc_eq (fun f => ?_)
  change C (bare (boundedSource f)) =
    C ((extract g (compactThreeSAT g f)).elim [] id)
  rw [extract_compactThreeSAT]
  rfl

theorem bare_reduction_exact (g : Gadget) (f : CNF Nat) :
    (bare (boundedSource f)).Satisfiable ↔ f ∈ ThreeSAT :=
  (extract_exact (extract_compactThreeSAT g f)).trans (compactThreeSAT_exact g f)

attribute [local irreducible] Saturation.run bare boundedSource

theorem P_eq_NP_if_private_covers (g : Gadget)
    (covers_yes : ∀ f ∈ ThreeSAT, Saturation.run (bare (boundedSource f)) = some true)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let reply (f : CNF Nat) : Option Bool := Saturation.run (bare (boundedSource f))
  let recognizesSAT (f : CNF Nat) := reply f == some true
  have time : ComputableInPolyTime reply C O := Saturation.run_poly.comp (bare_reduction_poly g)
  have polynomial : ComputableInPolyTime recognizesSAT C B := beq time (const (some true))
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider recognizesSAT polynomial _ enc
  intro f
  change (reply f == some true) = true ↔ f ∈ ThreeSAT
  rw [beq_iff_eq]
  exact ⟨fun h => (bare_reduction_exact g f).mp ((Saturation.run_exact h).mp rfl), covers_yes f⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

