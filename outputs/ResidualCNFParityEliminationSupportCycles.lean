import ResidualCNFParityEliminationSupportForestNative
import ResidualAffineRelativeBasisNative
import ResidualAffineFrameHullExact

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open CanonicalResidual.AffineRelativeBasis (Presents select solveGiven)
open CanonicalResidual.AffineFrameConsequences (hull)

set_option maxHeartbeats 2700000
set_option maxRecDepth 7900

def node (v : Nat) : Nat := 2*v

def port (v : Nat) : Nat := 2*v+1

def labelFrame (f : ParityCNF) : CNF Nat := (toTwoCNF f).relabel port

def wire (e : Edge) : Eqn := ⟨[node e.1,node e.2,port (edgeId e)],false⟩

def wireBoard (edges : List Edge) : Equations := edges.map wire

def hidden (edges : List Edge) : List Nat := edges.flatMap (fun e => [node e.1,node e.2])

def cycleBoard (edges : List Edge) : Equations :=
  PhaseJoin.AffineRows.project (wireBoard edges) (hidden edges)

def realized (edges : List Edge) (b : Nat → Bool) : Prop :=
  ∃ p : Potential, ∀ e ∈ edges, edgeBit p e = b (port (edgeId e))

theorem port_ne_node (x y : Nat) : port x ≠ node y := by
  unfold port node
  omega

private theorem port_visible (edges : List Edge) (i : Nat) : port i ∉ hidden edges := by
  intro seen
  obtain ⟨e,_,here⟩ := List.mem_flatMap.mp seen
  simp [port_ne_node] at here

theorem wire_holds (a : Nat → Bool) (e : Edge) :
    (wire e).Holds a ↔ edgeBit (a ∘ node) e = a (port (edgeId e)) := by
  simp only [wire,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    edgeBit,Function.comp_apply]
  cases a (node e.1) <;> cases a (node e.2) <;> cases a (port (edgeId e)) <;> decide

theorem cycleBoard_exact (edges : List Edge) (b : Nat → Bool) :
    (cycleBoard edges).Holds b ↔ realized edges b := by
  rw [cycleBoard,PhaseJoin.AffineRows.project_exact]
  constructor
  · rintro ⟨a,same,model⟩
    refine ⟨a ∘ node,fun e he => ?_⟩
    have eq := (wire_holds a e).mp (model _ (List.mem_map_of_mem he))
    exact eq.trans (same _ (port_visible edges _))
  · rintro ⟨p,labels⟩
    let a (v : Nat) : Bool := if v ∈ hidden edges then p (v/2) else b v
    have atNode (v : Nat) (hv : node v ∈ hidden edges) : a (node v) = p v := by
      have half : (node v) / 2 = v := by unfold node; omega
      simp [a,hv,half]
    have atPort (v : Nat) : a (port v) = b (port v) := by
      simp [a,port_visible]
    refine ⟨a,?_,?_⟩
    · intro v missing
      simp [a,missing]
    · intro row used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
      apply (wire_holds a e).mpr
      have h₁ : node e.1 ∈ hidden edges := List.mem_flatMap.mpr ⟨e,he,by simp⟩
      have h₂ : node e.2 ∈ hidden edges := List.mem_flatMap.mpr ⟨e,he,by simp⟩
      simpa only [edgeBit,Function.comp_apply,atNode _ h₁,atNode _ h₂,atPort] using labels e he

theorem frame_width {f : ParityCNF} (shape : Shape f) : ∀ r ∈ labelFrame f, r.length ≤ 2 := by
  intro r used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  simpa [Clause.relabel] using toTwoCNF_width shape c hc

theorem frame_eval {f : ParityCNF} (shape : Shape f) (b : Nat → Bool) (a : Potential)
    (agree : ∀ e ∈ supportEdges f, b (port (edgeId e)) = edgeBit (ground a) e) :
    (labelFrame f).eval b = parityEval f a := by
  rw [labelFrame,CNF.eval_relabel]
  exact toTwoCNF_eval shape agree

theorem frame_port (f : ParityCNF) {e : Edge} (he : e ∈ supportEdges f) :
    port (edgeId e) ∈ (labelFrame f).vars := by
  obtain ⟨l,hl,hle⟩ := List.mem_flatMap.mp (List.mem_dedup.mp he)
  obtain ⟨r,hr,member⟩ := List.mem_flatten.mp hl
  cases someEdge : edgeOf l.1 with
  | none => simp [someEdge] at hle
  | some d =>
    have equal : e = d := by simpa [someEdge] using hle
    subst d
    apply CNF.mem_vars.mpr
    refine ⟨Clause.relabel port (r.flatMap emitLiteral),List.mem_map_of_mem (List.mem_map_of_mem hr),l.2,?_⟩
    refine List.mem_map.mpr ⟨(edgeId e,l.2),List.mem_flatMap.mpr ⟨l,member,?_⟩,rfl⟩
    simp [emitLiteral,someEdge]

theorem cycleBoard_scope (f : ParityCNF) {r : Eqn} (hr : r ∈ cycleBoard (supportEdges f)) :
    r.vars ⊆ (labelFrame f).vars := by
  intro v hv
  let edges := supportEdges f
  have original := (PhaseJoin.AffineRows.project_board (wireBoard edges) (hidden edges) r hr).subset hv
  obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp original
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  have notHidden : v ∉ hidden edges :=
    fun gone => PhaseJoin.AffineRows.project_omits (wireBoard edges) (hidden edges) gone r hr hv
  simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact (notHidden (List.mem_flatMap.mpr ⟨d,hd,by simp⟩)).elim
  · exact (notHidden (List.mem_flatMap.mpr ⟨d,hd,by simp⟩)).elim
  · exact frame_port f hd

def prepare (f : ParityCNF) : AffineAbsorption.State :=
  (cycleBoard (supportEdges f),labelFrame f)

theorem prepare_sat {f : ParityCNF} (shape : Shape f) :
    AffineClauseVolume.Satisfiable (prepare f) ↔ ∃ a, parityEval f a = true := by
  constructor
  · rintro ⟨b,cycle,check⟩
    obtain ⟨p,known⟩ := (cycleBoard_exact _ _).mp cycle
    have labels e he := (known e he).symm.trans (edgeBit_ground_readGround p e).symm
    exact ⟨readGround p,(frame_eval shape b (readGround p) labels).symm.trans check⟩
  · rintro ⟨a,model⟩
    let b : Nat → Bool := fun v => project a (v/2)
    have labels (e : Edge) : b (port (edgeId e)) = edgeBit (ground a) e := by
      have half (x : Nat) : port x / 2 = x := by unfold port; omega
      simp [b,half,project,edgeId]
    exact ⟨b,(cycleBoard_exact _ _).mpr ⟨ground a,fun e _ => (labels e).symm⟩,
      (frame_eval shape b a (fun e _ => labels e)).trans model⟩

def residual (f : ParityCNF) : Equations :=
  select (hull (labelFrame f)) (cycleBoard (supportEdges f))

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  if shapeCheck f then
    if TwoSAT.solve (labelFrame f) then solveGiven k (prepare f) (hull (labelFrame f))
    else some false
  else none

theorem frame_sat {f : ParityCNF} (shape : Shape f) :
    TwoSAT.solve (labelFrame f) = true ↔ (labelFrame f).Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (frame_width shape)]

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (found : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  unfold run at found
  split at found
  · rename_i checked
    have shape := (shapeCheck_exact f).mp checked
    split at found
    · exact (AffineRelativeBasis.solveGiven_exact
        (fun _ => AffineFrameConsequences.hull_holds (frame_width shape)) found).trans (prepare_sat shape)
    · rename_i rejected
      have eq := Option.some.inj found
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      intro sat
      obtain ⟨b,_,model⟩ := (prepare_sat shape).mpr sat
      exact rejected ((frame_sat shape).mpr ⟨b,model⟩)
  · cases found

theorem run_domain {f : ParityCNF} (shape : Shape f) (k : Nat) :
    (run k f).isSome = true ↔ ¬ (labelFrame f).Satisfiable ∨
      ¬ XORSAT.Satisfiable ((cycleBoard (supportEdges f)) ++ hull (labelFrame f)) ∨
      (residual f).length ≤ k := by
  rw [run,ite_eq_left ((shapeCheck_exact f).mpr shape)]
  by_cases live : TwoSAT.solve (labelFrame f) = true
  · have satisfiable := (frame_sat shape).mp live
    rw [ite_eq_left live,AffineRelativeBasis.solveGiven_domain (frame_width shape)]
    simp only [prepare]
    by_cases consistent : XORSAT.Satisfiable (cycleBoard (supportEdges f) ++ hull (labelFrame f))
    · rw [← AffineRelativeBasis.select_cap_iff _ _ _ consistent]
      simp [residual,satisfiable,consistent]
    · change ((¬ XORSAT.Satisfiable (cycleBoard (supportEdges f) ++ hull (labelFrame f))) ∨ _) ↔ _
      simp [consistent]
  · have unsat : ¬ (labelFrame f).Satisfiable := fun h => live ((frame_sat shape).mpr h)
    simp [live,unsat]

theorem no_residual_of_realized {f : ParityCNF} (shape : Shape f)
    (all : ∀ b, (labelFrame f).eval b = true → realized (supportEdges f) b) :
    residual f = [] := by
  have allHolds : ∀ b, (hull (labelFrame f)).Holds b → (cycleBoard (supportEdges f)).Holds b := by
    intro b learned row used
    apply (AffineFrameConsequences.hull_entails_exact (frame_width shape) row (cycleBoard_scope f used)).mpr
      (fun a model => ((cycleBoard_exact _ _).mpr (all a model)) row used) b learned
  have allEntailed : ∀ xs : Equations, (∀ r ∈ xs, ∀ b, (hull (labelFrame f)).Holds b → r.Holds b) →
      AffineRelativeBasis.select (hull (labelFrame f)) xs = [] := by
    intro xs
    induction xs with
    | nil => simp [AffineRelativeBasis.select]
    | cons r xs ih =>
      intro entails
      have provable := (AffineWidthTwo.implies_exact (hull (labelFrame f)) r).mpr (entails r List.mem_cons_self)
      have skips : AffineRelativeBasis.step (hull (labelFrame f)) [] r = [] := by
        simp [AffineRelativeBasis.step,provable]
      simpa only [AffineRelativeBasis.select,List.foldl_cons,skips] using
        ih (fun e he => entails e (List.mem_cons_of_mem _ he))
  exact allEntailed _ (fun row used b haveHull => allHolds b haveHull row used)

theorem zero_residual_iff {f : ParityCNF} (shape : Shape f) : residual f = [] ↔
    ∀ b, (labelFrame f).eval b = true → realized (supportEdges f) b := by
  refine ⟨?_,no_residual_of_realized shape⟩
  intro empty b model
  have background := AffineFrameConsequences.hull_holds (frame_width shape) model
  apply (cycleBoard_exact _ _).mp
  apply (AffineRelativeBasis.select_exact _ _ b background).mp
  change (residual f).Holds b
  simp [empty,AffineSystem.Holds]

theorem forest_zero_residual {f : ParityCNF} (shape : Shape f) (forest : Forest (supportEdges f)) :
    residual f = [] :=
  no_residual_of_realized shape (fun b _ => forest_realizes forest (fun e => b (port (edgeId e))))

theorem run_retains {f : ParityCNF} {b : Bool} (k : Nat) (old : solveForest f = some b) :
    run k f = some b := by
  have checks : shapeCheck f = true ∧ forestCheck (supportEdges f) = true := by
    unfold solveForest at old
    split at old
    · rename_i passed
      exact Bool.and_eq_true_iff.mp passed
    · cases old
  have shape := (shapeCheck_exact f).mp checks.1
  have forest := (forestCheck_exact (supportEdges_nodup f)).mp checks.2
  have domain := (run_domain shape k).mpr (Or.inr (Or.inr (by simp [forest_zero_residual shape forest])))
  obtain ⟨answer,hit⟩ := Option.isSome_iff_exists.mp domain
  have equal := Bool.eq_iff_iff.mpr ((run_exact hit).trans (solveForest_exact old).symm)
  simpa [equal] using hit

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles
