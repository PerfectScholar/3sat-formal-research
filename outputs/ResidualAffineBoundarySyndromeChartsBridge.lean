import ResidualAffineBoundarySyndromeCharts

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open AffineTriangularPivots (Homogeneous zero_model)

local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1400000

def family (ps : List State) : Equations := ps.flatMap directions

theorem family_extends {ps : List State} {d : Assignment} (old : (Repair.family ps).Holds d) :
    (family ps).Holds d := by
  intro e he
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp he
  have localOld : (Repair.directions p).Holds d := fun r hr => old r (List.mem_flatMap.mpr ⟨p,hp,hr⟩)
  exact directions_extend localOld e ht

theorem family_zero (ps : List State) : (family ps).Holds (fun _ => false) :=
  family_extends (zero_model (Repair.family_zero ps))

theorem family_preserve {ps : List State} {a d : Assignment} (fit : JointFit ps a)
    (period : (family ps).Holds d) : JointFit ps (translate a d) := by
  intro p hp
  exact directions_preserve (fit p hp) fun e he => period e (List.mem_flatMap.mpr ⟨p,hp,he⟩)

def reduce (p : Plan) : Plan :=
  (AffineRelativeBasis.select (mergeBoards p.2) (relax p.1 (family p.2)),p.2)

theorem reduce_exact (p : Plan) : Fits (reduce p) ↔ Fits p := by
  have basis (a : Assignment) (h : JointFit p.2 a) := AffineRelativeBasis.select_exact
    (mergeBoards p.2) (relax p.1 (family p.2)) a
      (fun e mem => let ⟨q,hq,he⟩ := List.mem_flatMap.mp mem; (h q hq).1 e he)
  change (∃ a, JointFit p.2 a ∧ (reduce p).1.Holds a) ↔ _
  constructor
  · rintro ⟨a,ha,board⟩
    obtain ⟨d,hd,fit⟩ := (relax_exact ..).mp ((basis a ha).mp board)
    exact ⟨translate a d,family_preserve ha hd,fit⟩
  · rintro ⟨a,ha,fit⟩
    have same : translate a (fun _ => false) = a := by funext v; simp [FlipNormalization.xor]
    exact ⟨a,ha,(basis a ha).mpr ((relax_exact ..).mpr ⟨_,family_zero _,same.symm ▸ fit⟩)⟩

private theorem select_prefix (h e f : Equations) :
    (AffineRelativeBasis.select h e).length ≤ (AffineRelativeBasis.select h (e++f)).length := by
  have loop (todo kept : Equations) : kept.length ≤ (todo.foldl (AffineRelativeBasis.step h) kept).length := by
    induction todo generalizing kept with
    | nil => exact Nat.le_refl _
    | cons row rest ih =>
      rw [List.foldl_cons]
      apply Nat.le_trans _ (ih (AffineRelativeBasis.step h kept row))
      unfold AffineRelativeBasis.step
      split <;> simp
  simpa only [AffineRelativeBasis.select,List.foldl_append] using loop f (AffineRelativeBasis.select h e)

theorem select_monotone {h weak strong : Equations} (live : XORSAT.Satisfiable (strong ++ h))
    (weaken : ∀ a : Assignment, h.Holds a → strong.Holds a → weak.Holds a) :
    (AffineRelativeBasis.select h weak).length ≤ (AffineRelativeBasis.select h strong).length := by
  obtain ⟨a,ha⟩ := live
  have ⟨old,base⟩ := (holds_append ..).mp ha
  have bothLive : XORSAT.Satisfiable ((weak ++ strong) ++ h) :=
    ⟨a,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨weaken a base old,old⟩,base⟩⟩
  have presents : AffineRelativeBasis.Presents h (weak ++ strong) (AffineRelativeBasis.select h strong) := by
    intro b hb
    rw [holds_append,AffineRelativeBasis.select_exact h strong b hb]
    exact ⟨fun hs => ⟨weaken _ hb hs,hs⟩,And.right⟩
  exact (select_prefix h weak strong).trans (AffineRelativeBasis.select_minimal _ _ _ bothLive presents)

theorem reduce_width_le_prior {p : Plan} (live : XORSAT.Satisfiable (p.1 ++ mergeBoards p.2)) :
    (reduce p).1.length ≤ (Repair.reduce p).1.length := by
  let old := relax p.1 (Repair.family p.2)
  let new := relax p.1 (family p.2)
  change (AffineRelativeBasis.select (mergeBoards p.2) new).length ≤
    (AffineRelativeBasis.select (mergeBoards p.2) old).length
  apply select_monotone
  · obtain ⟨a,model⟩ := live
    have ⟨h,base⟩ := (holds_append ..).mp model
    have same : translate a (fun _ => false) = a := by funext v; simp [FlipNormalization.xor]
    exact ⟨a,(holds_append ..).mpr ⟨(relax_exact ..).mpr ⟨_,zero_model (Repair.family_zero _),same.symm ▸ h⟩,base⟩⟩
  · intro a _ h
    obtain ⟨d,hd,fit⟩ := (relax_exact ..).mp h
    exact (relax_exact ..).mpr ⟨d,family_extends hd,fit⟩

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

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts
