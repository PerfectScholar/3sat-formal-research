import ModThreeMixedDemandSharedSign
import ModThreeMixedDemandFixedImageNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSharedSign

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Vertex encVertex)
open DemandFixedImage (label_poly encJob)

set_option maxHeartbeats 3150000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev Cl := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair encVertex encVertex
private abbrev BlockCode := encList encVertex
private abbrev S := encPair encVertex L
private abbrev D := encList (encList N)

theorem selectedName_poly : ComputableInPolyTime selectedName N N := binary_mul' (const 2) id'

theorem signName_poly : ComputableInPolyTime signName N N := binary_add' selectedName_poly (const 1)

theorem link_poly : ComputableInPolyTime link S Cl := by
  let pick := (selectedName_poly.comp (label_poly.comp (fst encVertex L))).prod (const (encOut := B) false)
  let lit := snd encVertex L
  let sign := (signName_poly.comp lit.fst').prod lit.snd'
  exact cons' pick (cons' sign (const []))

theorem frame_poly : ComputableInPolyTime frame C C := by
  let binary := (map link_poly).comp ConflictTransversal.computableInPolyTime_sites
  let localEdges := flatMapWithInput (f := fun (_ : CNF Nat) b => DemandFixedImage.within b)
    ConflictTransversal.computableInPolyTime_blocks (DemandFixedImage.within_poly.comp (snd C BlockCode))
  let left := (selectedName_poly.comp (label_poly.comp (fst encVertex encVertex))).prod (const (encOut := B) false)
  let right := (selectedName_poly.comp (label_poly.comp (snd encVertex encVertex))).prod (const (encOut := B) false)
  have localClause : ComputableInPolyTime
      (fun e : Vertex × Vertex => (DemandFixedImage.forbids e).relabel selectedName) E Cl :=
    cons' left (cons' right (const []))
  have localFrame : ComputableInPolyTime (fun f => (blockFrame f).relabel selectedName) C C := by
    change ComputableInPolyTime _ C (encList Cl)
    exact ((map localClause).comp localEdges).of_enc_eq (fun _ =>
      by simp only [blockFrame,CNF.relabel,List.map_map,Function.comp_def])
  exact listAppend' binary localFrame

theorem demands_poly : ComputableInPolyTime demands C D :=
  (map (map selectedName_poly)).comp DemandFixedImage.demands_poly

theorem job_poly : ComputableInPolyTime job C encJob := frame_poly.prod demands_poly

theorem reduce_poly : ComputableInPolyTime reduce C encJob := job_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem P_eq_NP_of_shared_sign_solver (ask : DemandFixedImage.Job → Bool)
    (time : ComputableInPolyTime ask encJob B)
    (correct : ∀ f,ask (reduce f) = true ↔ DemandFixedImage.Satisfiable (reduce f))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduce) (time.comp reduce_poly)
    (fun f => (correct f).trans (reduce_exact f)) enc

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSharedSign
