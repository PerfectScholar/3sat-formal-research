import ResidualColourNeighbourhoodBoundaryNAEPhaseGroups

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups

open Cslib.Logic.PL
open ColourApexFold (Edge)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut
open WedgeContraction (Wedge)
open WedgeContraction.PairFusion (Code newPin)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def shift (c d : Code) : Code := (c.1 ^^ d.1,c.2 ^^ d.2)

def Translates (cs : List Code) (d : Code) : Prop :=
  ∀ x : Code, shift x d ∈ cs ↔ x ∈ cs

def relativeLinks (w : Wedge) (cs : List Code) : List Edge :=
  match cs with
  | [_] | [_,_,_] => [(w.1,w.2.1),(w.1,w.2.2)]
  | [u,v] => [(newPin w u v).1]
  | _ => []

private theorem one_translation : ∀ b c d e : Bool,
    (∀ x y : Bool, (x ^^ d,y ^^ e) ∈ [(b,c)] ↔ (x,y) ∈ [(b,c)]) ↔ d = false ∧ e = false := by
  decide

private theorem two_translation : ∀ b c d e x y z : Bool, (b,c) ≠ (d,e) →
    ((∀ s t : Bool, (s ^^ (x ^^ y),t ^^ (x ^^ z)) ∈ [(b,c),(d,e)] ↔ (s,t) ∈ [(b,c),(d,e)]) ↔
      (if b == d then x = y else if c == e then x = z else y = z)) := by
  decide

private theorem three_translation : ∀ b c d e u v x y : Bool,
    (b,c) ≠ (d,e) → (b,c) ≠ (u,v) → (d,e) ≠ (u,v) →
    ((∀ s t : Bool, (s ^^ x,t ^^ y) ∈ [(b,c),(d,e),(u,v)] ↔ (s,t) ∈ [(b,c),(d,e),(u,v)]) ↔
      x = false ∧ y = false) := by
  decide

theorem local_flip_exact (w : Wedge) {cs : List Code} (unique : cs.Nodup) (m : Nat → Bool) :
    Translates cs (readCode w m) ↔ ∀ e ∈ relativeLinks w cs, m e.1 = m e.2 := by
  have xor_eq (u v : Bool) : (u ^^ v) = false ↔ u = v := by cases u <;> cases v <;> decide
  rcases cs with _ | ⟨u,_ | ⟨v,_ | ⟨e,_ | ⟨four,rest⟩⟩⟩⟩
  · simp [Translates,relativeLinks]
  · rcases u with ⟨b,c⟩
    simp only [Translates,Prod.forall,shift,readCode,one_translation,relativeLinks,xor_eq,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  · have uv : u ≠ v := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ List.mem_cons_self)
    rcases u with ⟨b,c⟩
    rcases v with ⟨d,e⟩
    simp only [Translates,Prod.forall,shift,readCode,two_translation _ _ _ _ _ _ _ uv,
      relativeLinks,List.forall_mem_singleton,newPin]
    by_cases fst : b == d
    · simp [fst]
    · by_cases snd : c == e <;> simp [fst,snd]
  · have uv : u ≠ v := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ List.mem_cons_self)
    have ue : u ≠ e := fun eq => (List.nodup_cons.mp unique).1
      (eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have ve : v ≠ e := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1
      (eq.symm ▸ List.mem_cons_self)
    rcases u with ⟨b,c⟩
    rcases v with ⟨d,q⟩
    rcases e with ⟨j,k⟩
    simp only [Translates,Prod.forall,shift,readCode,three_translation _ _ _ _ _ _ _ _ uv ue ve,
      relativeLinks,xor_eq,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  · have len : 4 ≤ (u::v::e::four::rest).length := by simp
    have all (x : Code) : x ∈ u::v::e::four::rest := four_codes_exhaust unique len x
    simp [Translates,relativeLinks,all]

def phaseLinks (f : CNF Nat) : List Edge :=
  let ts := tags f
  (scopes ts).flatMap (fun w => relativeLinks w (codes ts w))

private theorem models_in_codes {f : CNF Nat} (width : f.IsExactThreeDistinct) (a : Nat → Bool) :
    f.evalNAE a = true ↔ ∀ w ∈ scopes (tags f), readCode w a ∉ codes (tags f) w := by
  rw [← compile_exact width]
  unfold compile
  rw [CNF.eval_flatMap_eq_true_iff]
  exact forall_congr' (fun w => forall_congr' fun (_ : w ∈ scopes (tags f)) =>
    emit_exact w (List.nodup_dedup _) a)

private theorem read_shift (w : Wedge) (a m : Nat → Bool) :
    readCode w (fun x => a x ^^ m x) = shift (readCode w a) (readCode w m) := by
  have distribute : ∀ x y u v : Bool, ((x ^^ y) ^^ (u ^^ v)) = ((x ^^ u) ^^ (y ^^ v)) := by decide
  exact Prod.ext (distribute ..) (distribute ..)

theorem phase_links_characterize_scope_flips (f : CNF Nat) (m : Nat → Bool) :
    (∀ w ∈ scopes (tags f), Translates (codes (tags f) w) (readCode w m)) ↔
      ∀ e ∈ phaseLinks f, m e.1 = m e.2 := by
  constructor
  · intro each e used
    obtain ⟨w,listed,inside⟩ := List.mem_flatMap.mp used
    exact (local_flip_exact w (List.nodup_dedup _) m).mp (each w listed) e inside
  · intro together w listed
    exact (local_flip_exact w (List.nodup_dedup _) m).mpr
      (fun e inside => together e (List.mem_flatMap.mpr ⟨w,listed,inside⟩))

theorem phase_flips_preserve_model {f : CNF Nat} (width : f.IsExactThreeDistinct) {m : Nat → Bool}
    (compatible : ∀ e ∈ phaseLinks f, m e.1 = m e.2) (a : Nat → Bool) :
    f.evalNAE (fun x => a x ^^ m x) = true ↔ f.evalNAE a = true := by
  simp only [models_in_codes width,read_shift]
  have stable := (phase_links_characterize_scope_flips f m).mpr compatible
  exact forall_congr' (fun w => forall_congr' fun (used : w ∈ scopes (tags f)) =>
    not_congr (stable w used (readCode w a)))

/-- One fixed value per component can be imposed simultaneously on any model. -/
theorem can_fix_representatives {f : CNF Nat} (width : f.IsExactThreeDistinct)
    (root : Nat → Nat) (target : Nat → Bool)
    (agreement : ∀ e ∈ phaseLinks f, root e.1 = root e.2)
    {a : Nat → Bool} (model : f.evalNAE a = true) :
    ∃ b : Nat → Bool, f.evalNAE b = true ∧ ∀ x, root x = x → b x = target x := by
  let mask (x : Nat) := a (root x) ^^ target (root x)
  have preserves e (used : e ∈ phaseLinks f) : mask e.1 = mask e.2 := by
    simp only [mask,agreement e used]
  refine ⟨fun x => a x ^^ mask x,(phase_flips_preserve_model width preserves a).mpr model,?_⟩
  intro x atRoot
  have cancel : ∀ u v : Bool, (u ^^ (u ^^ v)) = v := by decide
  simpa only [mask,atRoot] using cancel (a x) (target x)

#print axioms local_flip_exact
#print axioms phase_links_characterize_scope_flips
#print axioms phase_flips_preserve_model
#print axioms can_fix_representatives

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups
