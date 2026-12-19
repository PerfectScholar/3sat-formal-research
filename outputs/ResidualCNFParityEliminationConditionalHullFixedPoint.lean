import ResidualCNFParityEliminationConditionalHullControls

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineFrameConsequences (hull hull_holds hull_narrow hull_scope)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.AffineRelativeBasis (holds_append)

set_option maxHeartbeats 15000000
set_option maxRecDepth 21000

def fiveEdges : List (List Nat) := fourEdges ++ [[0,4],[1,4],[2,4],[3,4]]

def five : ParityCNF :=
  ((pairs fiveEdges).filter (fun (x,y) => x.any (fun v => y.contains v))).map
    fun (x,y) => [(x,true),(y,true)]

theorem five_unsatisfiable : ¬ ∃ a, parityEval five a = true := by
  rintro ⟨a,model⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [five,fiveEdges,fourEdges,pairs,parityEval,evalSupport,Bool.add_eq_xor,h0,h1,h2,h3,h4] at model

def replace (center target : Potential) (v w : Nat) : Bool :=
  if w = v then target w else center w

private theorem pair_holds (a : Potential) (u v : Nat) (b : Bool) :
    (⟨[u,v],b⟩ : Eqn).Holds a ↔ (a u ^^ a v) = b := by
  simp [AffineEquation.Holds,Bool.add_eq_xor]

theorem single_flip_certificate {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {center target : Potential} (baseline : f.eval center = true)
    (flips : ∀ v ∈ f.vars, target v ≠ center v → f.eval (replace center target v) = true) :
    (hull f).Holds target := by
  rintro ⟨vs,b⟩ used
  have short := hull_narrow f _ used
  have visible := hull_scope f used
  have base := hull_holds width baseline _ used
  have varies (v : Nat) (appears : v ∈ vs) (diff : target v ≠ center v) :
      (⟨vs,b⟩ : Eqn).Holds (replace center target v) :=
    hull_holds width (flips v (visible appears) diff) _ used
  rcases vs with _ | ⟨u,_ | ⟨v,tail⟩⟩
  · exact base
  · by_cases equal : target u = center u
    · simpa [AffineEquation.Holds,equal] using base
    · simpa [AffineEquation.Holds,replace] using varies u (by simp) equal
  · have empty : tail = [] := by simpa using short
    subst tail
    apply (pair_holds _ _ _ _).mpr
    have before := (pair_holds _ _ _ _).mp base
    by_cases same : u = v
    · subst v
      simpa using before
    · have cancels (x y z : Bool) : (x ^^ z) = (y ^^ z) → x = y := by
        cases x <;> cases y <;> cases z <;> simp
      have left : target u = center u := by
        by_contra differs
        have hit := (pair_holds _ _ _ _).mp (varies u (by simp) differs)
        have after : (target u ^^ center v) = b := by
          simpa [replace,same,Ne.symm same] using hit
        exact differs (cancels _ _ _ (after.trans before.symm))
      have right : target v = center v := by
        by_contra differs
        have hit := (pair_holds _ _ _ _).mp (varies v (by simp) differs)
        have after : (target v ^^ center u) = b := by
          simpa [replace,same,Bool.xor_comm] using hit
        have old : (center v ^^ center u) = b := by simpa [Bool.xor_comm] using before
        exact differs (cancels _ _ _ (after.trans old.symm))
      simpa [left,right] using before

private def cutModel (u : Literal Nat) (v : Nat) : Bool :=
  let e := (u.1 / 2).unpair
  (v == e.1) || (!u.2 && (v == e.2))

private def cut (u : Literal Nat) (v : Nat) : Bool :=
  edgeBit (cutModel u) (v / 2).unpair

private def center (u : Literal Nat) (v : Nat) : Bool := if v = u.1 then u.2 else true

private def certifies (f : CNF Nat) (u : Literal Nat) : Bool :=
  let narrowed := withUnit f u
  (narrowed.eval (center u)) && narrowed.distinctVars.all fun v =>
    ((cut u v == center u v) || narrowed.eval (replace (center u) (cut u) v))

private theorem five_certificates :
    (phases (Fundamental.prepare five)).all (certifies (labelFrame five)) = true := by
  decide +kernel

theorem five_live_slice (u : Literal Nat) (used : u ∈ phases (Fundamental.prepare five)) :
    XORSAT.Satisfiable (slice (Fundamental.prepare five) u) := by
  let s := Fundamental.prepare five
  have shape : Shape five := (shapeCheck_exact _).mp (by decide +kernel)
  have hcert := List.all_eq_true.mp five_certificates u used
  have hbase := (Bool.and_eq_true_iff.mp hcert).1
  have hchecks := (Bool.and_eq_true_iff.mp hcert).2
  have hcycle : s.1.Holds (cut u) := by
    apply (Fundamental.build_exact (supportEdges_nodup five) (cut u)).mpr
    refine ⟨cutModel u,fun e _ => ?_⟩
    have half (v : Nat) : port v / 2 = v := by unfold port; omega
    change edgeBit (cutModel u) e = cut u (port (edgeId e))
    simp [cut,half,edgeId]
  have hcond : (hull (withUnit s.2 u)).Holds (cut u) := by
    apply single_flip_certificate (withUnit_width (frame_width shape) u) hbase
    intro v belongs differs
    have checks := List.all_eq_true.mp hchecks v (CNF.mem_distinctVars.mpr belongs)
    simpa [beq_eq_false_iff_ne.mpr differs] using checks
  exact ⟨cut u,(holds_append _ _ _).mpr ⟨hcycle,hcond⟩⟩

theorem five_no_learning : learn (Fundamental.prepare five) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨u,visible,rejected,_⟩ := learn_mem.mp used
  exact (rejects_exact _ _).mp rejected (five_live_slice u (phases_mem.mpr visible))

theorem five_fixed : enrich (Fundamental.prepare five) = Fundamental.prepare five := by
  simp [enrich,five_no_learning]

theorem five_feedback_open : specialize 0 five = none := by
  simp only [specialize,settle,five_fixed]
  change (if shapeCheck five then earlier five else none) = none
  decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Controls
