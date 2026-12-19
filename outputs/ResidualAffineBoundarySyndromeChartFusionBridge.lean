import ResidualAffineBoundarySyndromeChartFusionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (encEqn encSystem Equations)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1400000

def family (ps : List State) : Equations := ps.flatMap directions

theorem family_extends {ps : List State} {d : Assignment} (old : (Normalize.family ps).Holds d) :
    (family ps).Holds d := by
  intro e he
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp he
  have localOld : (Normalize.directions p).Holds d := fun r hr => old r (List.mem_flatMap.mpr ⟨p,hp,hr⟩)
  exact directions_extend localOld e ht

theorem family_zero (ps : List State) : (family ps).Holds (fun _ => false) :=
  family_extends (Normalize.family_zero ps)

theorem family_preserve {ps : List State} {a d : Assignment} (fit : JointFit ps a)
    (period : (family ps).Holds d) : JointFit ps (translate a d) := by
  intro p hp
  exact directions_preserve (fit p hp) fun e he => period e (List.mem_flatMap.mpr ⟨p,hp,he⟩)

def reduce (p : Plan) : Plan := reduceWith p (family p.2)

theorem reduce_exact (p : Plan) : Fits (reduce p) ↔ Fits p :=
  reduceWith_exact p (family p.2) (family_zero _) family_preserve

theorem reduce_width_le_prior {p : Plan} (live : XORSAT.Satisfiable (p.1 ++ mergeBoards p.2)) :
    (reduce p).1.length ≤ (Normalize.reduce p).1.length :=
  reduceWith_width_mono live (Normalize.family_zero p.2) fun _ => family_extends

theorem reduce_empty (p : Plan) (live : XORSAT.Satisfiable (mergeBoards p.2))
    (repairable : ∀ a : Assignment, (mergeBoards p.2).Holds a →
      ∃ d : Assignment, (family p.2).Holds d ∧ p.1.Holds (translate a d)) :
    (reduce p).1 = [] := by
  let base := mergeBoards p.2
  let relaxed := relax p.1 (family p.2)
  change AffineRelativeBasis.select base relaxed = []
  have implied (a : Assignment) (ha : base.Holds a) : relaxed.Holds a :=
    (relax_exact ..).mpr (repairable a ha)
  obtain ⟨a,ha⟩ := live
  have consistent : XORSAT.Satisfiable (relaxed ++ base) :=
    ⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨implied a ha,ha⟩⟩
  have same : AffineRelativeBasis.Presents base relaxed [] := by
    intro w hw
    exact ⟨fun _ => implied w hw,fun _ => by simp [AffineSystem.Holds]⟩
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
    (AffineRelativeBasis.select_minimal base relaxed [] consistent same))

theorem reduce_support {p : Plan} (within : Support.Local (scope (p.2.map Prod.snd)) p.1) :
    Support.Local (scope ((reduce p).2.map Prod.snd)) (reduce p).1 := by
  intro e he v hv
  have sub := AffineRelativeBasis.select_sublist (mergeBoards p.2) (relax p.1 (family p.2))
  exact relax_support within e (List.mem_reverse.mp (sub.subset he)) hv

attribute [local irreducible] makePlan trim Reach relax family AffineRelativeBasis.select in
theorem reduced_reach (q : State) :
    let r := reduce (makePlan (trim q))
    Reach r.1 (Local r.1) r.2 (target r.1) ↔ Satisfiable q := by
  let p : Plan := makePlan (trim q)
  change Reach (reduce p).1 (Local (reduce p).1) (reduce p).2 (target (reduce p).1) ↔ Satisfiable q
  have h : StateScope p.2 ∧ Apart (p.2.map Prod.snd) ∧ Support.Local (scope (p.2.map Prod.snd)) p.1 :=
    prepare_shape q
  have within : Support.Local (scope ((reduce p).2.map Prod.snd)) (reduce p).1 :=
    reduce_support (p := p) h.2.2
  exact (reach_fits (p := reduce p) h.1 h.2.1 within).trans
    ((reduce_exact p).trans (prepare_fits q))

def tryPlan (cap : Nat) (p : Plan) : Option Bool :=
  let r := reduce p
  if r.1.length < p.1.length then inspect cap r else none

def tryDirect (cap : Nat) (q : State) : Option Bool := tryPlan cap (makePlan (trim q))

attribute [local irreducible] makePlan trim inspect Reach reduce in
theorem tryDirect_exact {cap : Nat} {q : State} {b : Bool} (ok : tryDirect cap q = some b) :
    b = true ↔ Satisfiable q := by
  simp only [tryDirect,tryPlan] at ok
  split at ok
  · exact (inspect_exact (p := reduce (makePlan (trim q))) ok).trans (reduced_reach q)
  · contradiction

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev Qs := encList Q
private abbrev P := encPair G Qs
private abbrev O := encOption encBool

theorem family_poly : ComputableInPolyTime family Qs G :=
  flatMapWithInput (f := fun (_ : List State) p => directions p) id' (directions_poly.comp (snd Qs Q))

attribute [local irreducible] family relax AffineRelativeBasis.select mergeBoards in
theorem reduce_poly : ComputableInPolyTime reduce P P := by
  let localStates := snd G Qs
  let relaxed := Repair.relax_poly.comp ((fst G Qs).prod (family_poly.comp localStates))
  exact (AffineRelativeBasis.select_poly.comp ((mergeBoards_poly.comp localStates).prod relaxed)).prod localStates

attribute [local irreducible] reduce inspect in
theorem tryPlan_poly (cap : Nat) : ComputableInPolyTime (tryPlan cap) P O := by
  let len := (length_list encEqn).comp (fst G Qs)
  let compare := unary_lt' (len.comp reduce_poly) len
  exact (compare.ite ((inspect_poly cap).comp reduce_poly) (const none)).of_enc_eq
    (fun _ => by simp only [tryPlan,Function.comp_apply,decide_eq_true_eq])

theorem tryDirect_poly (cap : Nat) : ComputableInPolyTime (tryDirect cap) Q O :=
  (tryPlan_poly cap).comp (makePlan_poly.comp trim_poly)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryDirect cap (closure f)).orElse fun _ => Normalize.solveCNF cap f

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (got : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF at got
  cases h : tryDirect cap (closure f) with
  | none => exact Normalize.solveCNF_exact (by simpa only [h,Option.orElse_none] using got)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using got
    exact same ▸ ((tryDirect_exact h).trans (closure_sat f))

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (old : Normalize.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  unfold solveCNF
  cases h : tryDirect cap (closure f) with
  | none => simpa only [h,Option.orElse_none] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr
      (((tryDirect_exact h).trans (closure_sat f)).trans (Normalize.solveCNF_exact old).symm)
    simp [same]

attribute [local irreducible] tryDirect closure Normalize.solveCNF in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  orElse_poly ((tryDirect_poly cap).comp closure_poly) (Normalize.solveCNF_poly cap)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion
