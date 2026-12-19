import ResidualSignedChoiceHallCoverageAnchorBinaryTriangleTransport
import ResidualScopeGuardStarTriangleFreeRecognition

/-! A fixed satisfiable balanced component keeps the actual covering image wide. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.TriangleBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support support_mem)
open OccurrenceComponentCount (image)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Shape)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck_exact P_eq_NP_if_triangle_free_decided)

set_option maxHeartbeats 2300000

/-- Take the edges of the complete bipartite graph with three vertices on each side
    as names. Each edge is positive on its row and negative on its column. -/
def balancedAnchor : CNF Nat :=
  [[(1,true),(3,true),(5,true)],[(7,true),(9,true),(11,true)],[(13,true),(15,true),(17,true)],
   [(1,false),(7,false),(13,false)],[(3,false),(9,false),(15,false)],[(5,false),(11,false),(17,false)]]

private def anchorModel (v : Nat) : Bool := ([1,9,17] : List Nat).contains v

theorem anchor_shape : Shape balancedAnchor ∧ balancedAnchor ≠ [] :=
  (shapeCheck_exact _).mp (by decide)

theorem anchor_both : PureSweep.BothSigns balancedAnchor :=
  PureSweep.both_of_sweep_eq (by decide)

theorem anchor_model : balancedAnchor.eval anchorModel = true := by decide

private theorem anchor_odd {v : Nat} (used : v ∈ balancedAnchor.vars) : v % 2 = 1 := by
  have checked : balancedAnchor.vars.all (fun w => decide (w % 2 = 1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked v used)

private def evenName (v : Nat) : Nat := 2*v

private theorem even_injective : Function.Injective evenName := by
  intro x y same
  unfold evenName at same
  omega

def addBalancedAnchor (f : CNF Nat) : CNF Nat := (f.relabel evenName ++ balancedAnchor).dedup

private theorem anchor_in (f : CNF Nat) : balancedAnchor ⊆ addBalancedAnchor f :=
  fun _ used => List.mem_dedup.mpr (List.mem_append_right _ used)

theorem anchor_padded_shape {f : CNF Nat} (shape : Shape f) :
    Shape (addBalancedAnchor f) := by
  refine ((shape.relabel even_injective).append anchor_shape.1 0 ?_).subset
    (fun _ used => List.mem_dedup.mp used)
  intro r hr s hs v both
  obtain ⟨inR,inS⟩ := Finset.mem_inter.mp both
  have first : v ∈ (f.relabel evenName).vars := by
    obtain ⟨l,hit,rfl⟩ := support_mem.mp inR
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,hit⟩
  have second : v ∈ balancedAnchor.vars := by
    obtain ⟨l,hit,rfl⟩ := support_mem.mp inS
    exact CNF.mem_vars.mpr ⟨s,hs,l.2,hit⟩
  rw [CNF.vars_relabel] at first
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp first
  have odd := anchor_odd second
  unfold evenName at odd
  omega

theorem anchor_padded_exact (f : CNF Nat) : (addBalancedAnchor f).Satisfiable ↔ f.Satisfiable := by
  have same : (addBalancedAnchor f).Satisfiable ↔ (f.relabel evenName ++ balancedAnchor).Satisfiable :=
    exists_congr (fun _ => by rw [addBalancedAnchor,WidthThreeProjection.dedup_eval])
  rw [same]
  constructor
  · rintro ⟨a,model⟩
    exact (CNF.satisfiable_relabel even_injective _).mp ⟨a,
      (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using model)).1⟩
  · rintro ⟨a,model⟩
    let extended (v : Nat) := if v % 2 = 0 then a (v / 2) else anchorModel v
    have original : extended ∘ evenName = a := by
      funext u
      change (if evenName u % 2 = 0 then a (evenName u / 2) else anchorModel (evenName u)) = a u
      have bit : evenName u % 2 = 0 := by unfold evenName; omega
      have name : evenName u / 2 = u := by unfold evenName; omega
      simp [bit,name]
    have fixed : balancedAnchor.eval extended = true := by
      rw [CNF.eval_congr (τ := anchorModel) (fun v used => by simp [extended,anchor_odd used])]
      exact anchor_model
    exact ⟨extended,by rw [CNF.eval_append,CNF.eval_relabel,original,model,fixed]; rfl⟩

theorem anchor_padded_poly : ComputableInPolyTime addBalancedAnchor encCNF encCNF := by
  let literal := BatchBinary.encLit
  let row := BatchBinary.encRow
  have name : ComputableInPolyTime evenName encNat encNat := binary_mul' (const 2) id'
  have relabel : ComputableInPolyTime (fun f : CNF Nat => f.relabel evenName) encCNF encCNF :=
    map (map ((name.comp (fst encNat encBool)).prod (snd encNat encBool)))
  exact (AutarkyProfile.dedup_poly row).comp (listAppend' relabel (const balancedAnchor))

theorem triangle_hard_image_stalls {f : CNF Nat} (shape : Shape f) :
    run (image (addBalancedAnchor f)) = none :=
  balanced_triangle_covering_stalled (anchor_padded_shape shape) (List.nodup_dedup _) (anchor_in f)
    anchor_both anchor_shape.2

theorem P_eq_NP_of_triangle_covering_remaining (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask encSignQuery encBool)
    (correct : ∀ q, run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_if_triangle_free_decided (fun f => ask (image (addBalancedAnchor f)))
    (runtime.comp (OccurrenceComponentCount.image_poly.comp anchor_padded_poly)) _ enc
  intro f shape _
  exact (correct _ (triangle_hard_image_stalls shape)).trans
    ((OccurrenceComponentCount.image_exact _).trans (anchor_padded_exact f))

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.TriangleBarrier
