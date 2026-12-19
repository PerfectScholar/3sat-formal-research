import ResidualCNFParityEliminationConditionalHullPairNative
import ResidualCNFParityEliminationConditionalHullFixedPoint

/-! Short triangle certificates for the pair-denial pass on a complete five-vertex support. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineFrameConsequences (hull hull_iff)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.AffineRelativeBasis (holds_append)
open ConditionalHull.Controls (five five_feedback_open)

set_option maxHeartbeats 3700000
set_option maxRecDepth 11800

private abbrev Triangle := Nat × Nat × Nat
private abbrev Signs := Bool × Bool × Bool

private def sides (t : Triangle) : Edge × Edge × Edge :=
  ((t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2))

private def present (f : ParityCNF) (t : Triangle) : Prop :=
  (sides t).1 ∈ supportEdges f ∧ (sides t).2.1 ∈ supportEdges f ∧ (sides t).2.2 ∈ supportEdges f

private instance (f : ParityCNF) (t : Triangle) : Decidable (present f t) := by
  unfold present
  infer_instance

private theorem triangle_clash {f : ParityCNF} {a : Potential}
    (real : realized (supportEdges f) a) (t : Triangle) (used : present f t) (bits : Signs)
    (wrong : (bits.1 ^^ bits.2.1) ≠ bits.2.2)
    (read : a (Fundamental.key (sides t).1) = bits.1 ∧
      a (Fundamental.key (sides t).2.1) = bits.2.1 ∧ a (Fundamental.key (sides t).2.2) = bits.2.2) :
    False := by
  obtain ⟨p,labels⟩ := real
  have first := (labels _ used.1).trans read.1
  have middle := (labels _ used.2.1).trans read.2.1
  have last := (labels _ used.2.2).trans read.2.2
  apply wrong
  rw [← first,← middle,← last]
  change ((p t.1 ^^ p t.2.1) ^^ (p t.1 ^^ p t.2.2)) = (p t.2.1 ^^ p t.2.2)
  cases p t.1 <;> cases p t.2.1 <;> cases p t.2.2 <;> rfl

private theorem vars_mono {f g : CNF Nat} (sub : ∀ r ∈ f,r ∈ g) {v : Nat} (used : v ∈ f.vars) :
    v ∈ g.vars := by
  obtain ⟨r,hr,b,bit⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨r,sub r hr,b,bit⟩

private theorem hull_fixes {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {v : Nat} {b : Bool} (seen : v ∈ f.vars) (force : ∀ a, f.eval a = true → a v = b)
    {a : Potential} (fit : (hull f).Holds a) : a v = b := by
  let row : Eqn := ⟨[v],b⟩
  have used : row ∈ hull f :=
    (hull_iff width row).mpr ⟨by simp [row],by simpa [row] using seen,
      fun a model => by simpa [row,AffineEquation.Holds] using force a model⟩
  simpa [row,AffineEquation.Holds] using fit _ used

private def immediate (f : CNF Nat) (p : Literal Nat) (v : Nat) (bit : Bool) : Bool :=
  ((p.1 == v) && (p.2 == bit)) ||
    ((p.2 == !bit) && (f.contains [(p.1,bit),(v,bit)] || f.contains [(v,bit),(p.1,bit)]))

private theorem immediate_sound {f : CNF Nat} {p : Literal Nat} {v : Nat} {b : Bool}
    (cert : immediate f p v b = true) {a : Potential} (model : f.eval a = true) (pin : a p.1 = p.2) :
    a v = b := by
  simp only [immediate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at cert
  rcases cert with ⟨same,sign⟩ | ⟨sign,row | row⟩
  · simpa [same,sign] using pin
  · have value := (CNF.eval_eq_true_iff ..).mp model _ row
    have no : a p.1 ≠ b := by cases b <;> simp_all
    simpa [Clause.eval_cons,Literal.eval,no] using value
  · have value := (CNF.eval_eq_true_iff ..).mp model _ row
    have no : a p.1 ≠ b := by cases b <;> simp_all
    simpa [Clause.eval_cons,Literal.eval,no] using value

private def confirms (f : ParityCNF) (q : Query) (t : Triangle) (bits : Signs) : Bool :=
  let found (e : Edge) (b : Bool) := immediate (labelFrame f) q.1 (Fundamental.key e) b ||
    immediate (labelFrame f) q.2 (Fundamental.key e) b
  found (sides t).1 bits.1 && found (sides t).2.1 bits.2.1 && found (sides t).2.2 bits.2.2

private theorem rejects_with_triangle {f : ParityCNF} (shape : Shape f)
    (q : Query) (t : Triangle) (bits : Signs) (used : present f t) (proof : confirms f q t bits = true)
    (wrong : (bits.1 ^^ bits.2.1) ≠ bits.2.2) : rejects (Fundamental.prepare f) q = true := by
  apply (rejects_exact _ _).mpr
  rintro ⟨a,full⟩
  obtain ⟨cyc,aff⟩ := (holds_append _ _ _).mp full
  have real := (Fundamental.build_exact (supportEdges_nodup _) a).mp cyc
  have solve (e : Edge) (inGraph : e ∈ supportEdges f) (b : Bool)
      (pass : (immediate (labelFrame f) q.1 (Fundamental.key e) b ||
        immediate (labelFrame f) q.2 (Fundamental.key e) b) = true) :
      a (Fundamental.key e) = b := by
    have scope : Fundamental.key e ∈ (withPair (labelFrame f) q).vars :=
      vars_mono (fun _ old => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)) (frame_port f inGraph)
    apply hull_fixes (withPair_width (frame_width shape) q) scope _ aff
    intro w model
    obtain ⟨one,two,valid⟩ := (withPair_exact _ _ _).mp model
    rcases Bool.or_eq_true_iff.mp pass with oneCert | twoCert
    · exact immediate_sound oneCert valid one
    · exact immediate_sound twoCert valid two
  obtain ⟨andLeft,right⟩ := Bool.and_eq_true_iff.mp proof
  obtain ⟨left,middle⟩ := Bool.and_eq_true_iff.mp andLeft
  exact triangle_clash real t used bits wrong
    ⟨solve _ used.1 _ left,solve _ used.2.1 _ middle,solve _ used.2.2 _ right⟩

private def pairFor (e : Edge) (b : Bool) : Query :=
  ((Fundamental.key e,false),(Fundamental.key (4,5),b))

private def target : List (Edge × Nat) := [((1,2),3),((1,3),2),((2,3),1)]

private theorem five_shape : Shape five := (shapeCheck_exact _).mp (by decide +kernel)

private def witnessTriangle (p : Edge × Nat) (b : Bool) : Triangle :=
  if b then (p.1.1,4,5) else (min p.1.1 p.2,max p.1.1 p.2,4)

theorem five_pair_denials {p : Edge × Nat} (used : p ∈ target) (b : Bool) :
    rejects (Fundamental.prepare five) (pairFor p.1 b) = true := by
  apply rejects_with_triangle five_shape _ (witnessTriangle p b) (true,true,true)
  all_goals
    simp only [target,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> cases b <;> decide +kernel

private theorem five_edges_and_order {p : Edge × Nat} (used : p ∈ target) :
    p.1 ∈ supportEdges five ∧ (4,5) ∈ supportEdges five ∧
      Fundamental.key p.1 < Fundamental.key (4,5) := by
  simp only [target,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide +kernel

theorem five_target_forced {p : Edge × Nat} (used : p ∈ target) {a : Potential}
    (model : (enrich (Fundamental.prepare five)).2.eval a = true) : a (Fundamental.key p.1) = true := by
  obtain ⟨one,two,order⟩ := five_edges_and_order used
  exact learned_two_denials_force model (u := (Fundamental.key p.1,false)) (v := Fundamental.key (4,5))
    (frame_port five one) (frame_port five two) order (five_pair_denials used false) (five_pair_denials used true)

theorem five_pair_refutes (k : Nat) : specialize k five = some false := by
  rw [specialize,ite_eq_left ((shapeCheck_exact _).mpr five_shape)]
  apply settle_false_of_conflict
  rintro ⟨a,whole⟩
  obtain ⟨cyc,aff⟩ := (holds_append _ _ _).mp whole
  have real := (Fundamental.build_exact (supportEdges_nodup _) a).mp cyc
  have each {p : Edge × Nat} (used : p ∈ target) : a (Fundamental.key p.1) = true := by
    have visible : Fundamental.key p.1 ∈ (enrich (Fundamental.prepare five)).2.vars :=
      vars_mono (fun _ h => List.mem_append_right _ h)
      (frame_port five (five_edges_and_order used).1)
    exact hull_fixes (enrich_width (frame_width five_shape)) visible (fun _ => five_target_forced used) aff
  exact triangle_clash real (1,2,3) (by decide +kernel) (true,true,true) (by decide)
    ⟨each (p := ((1,2),3)) (by decide +kernel),each (p := ((1,3),2)) (by decide +kernel),
      each (p := ((2,3),1)) (by decide +kernel)⟩

theorem five_strict_at_zero : ConditionalHull.specialize 0 five = none ∧ specialize 0 five = some false :=
  ⟨five_feedback_open,five_pair_refutes 0⟩

def fiveGood : ParityCNF := five.map (List.map fun l => (l.1,false))

theorem same_support : supportEdges fiveGood = supportEdges five := by decide +kernel

private theorem good_base :
    (Fundamental.prepare fiveGood).1.Holds (fun _ => false) ∧ (labelFrame fiveGood).eval (fun _ => false) = true := by
  refine ⟨(Fundamental.build_exact (supportEdges_nodup _) _).mpr ⟨fun _ => false,fun _ _ => rfl⟩,?_⟩
  decide +kernel

theorem good_witness_survives : Satisfiable (enrich (Fundamental.prepare fiveGood)) := by
  have shape : Shape fiveGood := (shapeCheck_exact _).mp (by decide +kernel)
  exact ⟨fun _ => false,(enrich_exact (frame_width shape) _).mpr good_base⟩

theorem good_matched_pair_live : rejects (Fundamental.prepare fiveGood) (pairFor (1,2) false) = false := by
  have shape : Shape fiveGood := (shapeCheck_exact _).mp (by decide +kernel)
  have live : XORSAT.Satisfiable (slice (Fundamental.prepare fiveGood) (pairFor (1,2) false)) :=
    ⟨fun _ => false,slice_model (frame_width shape) good_base.1 good_base.2 ⟨rfl,rfl⟩⟩
  cases result : rejects (Fundamental.prepare fiveGood) (pairFor (1,2) false)
  · rfl
  · exact ((rejects_exact _ _).mp result live).elim

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Controls
