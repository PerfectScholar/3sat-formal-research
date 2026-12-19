import ResidualColourPaletteBoundaryCompactEntry
import BinaryCoreBarrier

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.RailSemantics

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open SAT (paletteVertex literalVertex gadgetVertex)
open CompactGeometry (raw_cases clause_cases clause_insert stage_insert compact_endpoints compact_edge compact_adjacency
  literal_unpinned literal_outer outer_free_literal compact_triangle compact_capacity)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open CrownSideRepair (boundary)
open PalettePaths (slots AdjacencyImage)
open BoundaryStates (MajorityClosed majority)
open GuardedCoreProjection (Projects)

set_option maxRecDepth 6000
set_option maxHeartbeats 950000

def railConsistent (f : CNF Nat) (a : Nat → Bool) : Prop :=
  ∀ x ∈ f.vars,a (literalVertex f (x,true)) ≠ a (literalVertex f (x,false))

def sourceAssignment (f : CNF Nat) (a : Nat → Bool) (x : Nat) : Bool :=
  !a (literalVertex f (x,true))

private def clauseAccepted (f : CNF Nat) (a : Nat → Bool) (c : Clause Nat) : Bool :=
  c.any fun l => !a (literalVertex f l)

private theorem clause_reads {f : CNF Nat} {a : Nat → Bool} (consistent : railConsistent f a)
    {c : Clause Nat} (hc : c ∈ f) :
    clauseAccepted f a c = c.eval (sourceAssignment f a) := by
  unfold clauseAccepted Clause.eval
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  refine exists_congr fun ⟨v,b⟩ => and_congr_right fun atRow => ?_
  have used : v ∈ f.vars := CNF.mem_vars.mpr ⟨c,hc,b,atRow⟩
  have opp := consistent v used
  cases hp : a (literalVertex f (v,true)) <;> cases hn : a (literalVertex f (v,false)) <;>
    cases b <;> simp_all [sourceAssignment,Literal.eval]

private def bit (b : Bool) : Colour := if b then 1 else 0

private theorem bit_ne {p q : Bool} : bit p ≠ bit q ↔ p ≠ q := by
  cases p <;> cases q <;> decide

private theorem read_free {p : Input} {a : Nat → Bool} {x : Nat} (pin : pinned p x = none) :
    readPaint p a x = bit (a x) := by
  cases flag : a x <;> simp [readPaint,colourNumber,pin,tint,bit,flag]

private theorem stage_forced {u v w : Colour} :
    u ≠ 1 → v ≠ 1 → u ≠ v → v ≠ w → w ≠ u → w = 1 := by
  have all : ∀ u v w : Colour,u ≠ 1 → v ≠ 1 → u ≠ v → v ≠ w → w ≠ u → w = 1 := by decide +kernel
  exact all u v w

private theorem raw_separates {f : CNF Nat} {paint : Nat → Colour} (good : Proper (compactAttack f) paint)
    {e : Edge} (edge : e ∈ SAT.coloringEdges f) : paint e.1 ≠ paint e.2 :=
  good _ (compact_endpoints edge).1 _ (compact_endpoints edge).2
    (adjacent_iff.mpr (.inl (compact_edge.mpr edge)))

private theorem forced_palette_colour {c : Colour} (a : c ≠ 0) (b : c ≠ 2) : c = 1 := by
  have all : ∀ c : Colour,c ≠ 0 → c ≠ 2 → c = 1 := by decide
  exact all c a b

private theorem no_false_clause {f : CNF Nat} {a : Nat → Bool} {paint : Nat → Colour}
    (good : Proper (compactAttack f) paint) (anchor : Anchored (compactInput f) paint)
    (ports : ∀ l : Literal Nat,l.1 ∈ f.vars → paint (literalVertex f l) = bit (a (literalVertex f l)))
    {c : Clause Nat} {i : Nat} (hc : (c,i) ∈ f.zipIdx) :
    clauseAccepted f a c = true := by
  by_contra notAccepted
  have noLiteral : ∀ l ∈ c,a (literalVertex f l) = true := by
    have zero : clauseAccepted f a c = false := Bool.eq_false_iff.mpr notAccepted
    simpa [clauseAccepted,List.any_eq_false] using zero
  have actual : c ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc)
  have start : paint (gadgetVertex i 0 2) = 1 := by
    apply forced_palette_colour
    · have no := raw_separates good (clause_insert hc (e := (gadgetVertex i 0 2,paletteVertex 0))
        (by simp [SAT.clauseEdges]))
      exact fun hit => no (hit.trans anchor.1.symm)
    · have no := raw_separates good (clause_insert hc (e := (gadgetVertex i 0 2,paletteVertex 2))
        (by simp [SAT.clauseEdges]))
      exact fun hit => no (hit.trans anchor.2.2.symm)
  have carry (j : Nat) (hj : j ≤ c.length) : paint (gadgetVertex i j 2) = 1 := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have old : j < c.length := hj
      have prev := ih (Nat.le_of_lt old)
      have l : c[j] ∈ c := List.getElem_mem old
      have x : paint (literalVertex f c[j]) = 1 := by
        have used : c[j].1 ∈ f.vars := CNF.mem_vars.mpr ⟨c,actual,c[j].2,l⟩
        exact (ports c[j] used).trans (by simp [noLiteral c[j] l,bit])
      have pos : (c[j],j) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [old])
      have sep {u v : Nat} (hit : (u,v) ∈ SAT.stageEdges f i j c[j]) : paint u ≠ paint v :=
        raw_separates good (stage_insert hc pos hit)
      apply stage_forced (u := paint (gadgetVertex i (j+1) 0)) (v := paint (gadgetVertex i (j+1) 1))
      · rw [← prev]
        exact sep (by simp [SAT.stageEdges])
      · rw [← x]
        exact sep (by simp [SAT.stageEdges])
      · exact sep (by simp [SAT.stageEdges])
      · exact sep (by simp [SAT.stageEdges])
      · exact sep (by simp [SAT.stageEdges])
  have finish : paint (gadgetVertex i c.length 2) ≠ paint (paletteVertex 1) :=
    raw_separates good (clause_insert hc (e := (gadgetVertex i c.length 2,paletteVertex 1))
      (by simp [SAT.clauseEdges]))
  exact finish ((carry c.length le_rfl).trans anchor.2.1.symm)

private def carryBit (f : CNF Nat) (a : Nat → Bool) (c : Clause Nat) (j : Nat) : Bool :=
  !clauseAccepted f a (c.take j)

private def stageLeft (prev lit : Bool) : Colour := if !prev then 1 else if !lit then 2 else 0
private def stageRight (prev lit : Bool) : Colour := if prev && !lit then 1 else 2

private theorem stage_separates (prev lit : Bool) :
    stageLeft prev lit ≠ stageRight prev lit ∧ stageRight prev lit ≠ bit (prev && lit) ∧
    bit (prev && lit) ≠ stageLeft prev lit ∧ stageLeft prev lit ≠ bit prev ∧ stageRight prev lit ≠ bit lit := by
  cases prev <;> cases lit <;> decide

private theorem carry_next (f : CNF Nat) (a : Nat → Bool) {c : Clause Nat} {j : Nat} (hj : j < c.length) :
    carryBit f a c (j+1) = (carryBit f a c j && a (literalVertex f c[j])) := by
  unfold carryBit clauseAccepted
  rw [List.take_add_one,List.getElem?_eq_getElem hj,List.any_append]
  simp

private def paintAt (f : CNF Nat) (a : Nat → Bool) (x : Nat) : Colour :=
  match x.unpair.1 with
  | 0 => tint x.unpair.2
  | 1 => bit (a x)
  | _ =>
      let c := f[x.unpair.2.unpair.1]?.getD []
      let j := x.unpair.2.unpair.2.unpair.1
      let prev := carryBit f a c (j-1)
      let lit := a (literalVertex f (c[j-1]?.getD (0,false)))
      match x.unpair.2.unpair.2.unpair.2 with
      | 0 => stageLeft prev lit
      | 1 => stageRight prev lit
      | _ => bit (carryBit f a c j)

private theorem paint_palette (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    paintAt f a (paletteVertex i) = tint i := by simp [paintAt,paletteVertex]

private theorem paint_port (f : CNF Nat) (a : Nat → Bool) (l : Literal Nat) :
    paintAt f a (literalVertex f l) = bit (a (literalVertex f l)) := by
  simp only [paintAt,literalVertex,Nat.unpair_pair]

private theorem paint_output (f : CNF Nat) (a : Nat → Bool) (i j : Nat) :
    paintAt f a (gadgetVertex i j 2) = bit (carryBit f a (f[i]?.getD []) j) := by
  simp [paintAt,gadgetVertex]

private theorem paint_left {f : CNF Nat} (a : Nat → Bool) {i j : Nat} {c : Clause Nat} (hc : f[i]? = some c)
    (hj : j < c.length) :
    paintAt f a (gadgetVertex i (j+1) 0) = stageLeft (carryBit f a c j) (a (literalVertex f c[j])) := by
  simp [paintAt,gadgetVertex,hc,List.getElem?_eq_getElem hj]

private theorem paint_right {f : CNF Nat} (a : Nat → Bool) {i j : Nat} {c : Clause Nat} (hc : f[i]? = some c)
    (hj : j < c.length) :
    paintAt f a (gadgetVertex i (j+1) 1) = stageRight (carryBit f a c j) (a (literalVertex f c[j])) := by
  simp [paintAt,gadgetVertex,hc,List.getElem?_eq_getElem hj]

private theorem paint_anchored (f : CNF Nat) (a : Nat → Bool) : Anchored (compactInput f) (paintAt f a) := by
  simp [Anchored,compactInput,base,paint_palette,tint]

private theorem paint_proper {f : CNF Nat} {a : Nat → Bool} (consistent : railConsistent f a)
    (pass : ∀ c ∈ f,clauseAccepted f a c = true) : Proper (compactAttack f) (paintAt f a) := by
  have separates {e : Edge} (edge : e ∈ SAT.coloringEdges f) : paintAt f a e.1 ≠ paintAt f a e.2 := by
    rcases raw_cases edge with fixed | ⟨v,hv,variableEdge⟩ | ⟨c,i,hi,clause⟩
    · rcases fixed with rfl | rfl | rfl <;> simp [paint_palette,tint]
    · simp only [SAT.variableEdges,List.mem_cons,List.not_mem_nil,or_false] at variableEdge
      rcases variableEdge with rfl | rfl | rfl <;> simp only [paint_port,paint_palette]
      · exact bit_ne.mpr (consistent v hv)
      · cases a (literalVertex f (v,true)) <;> decide
      · cases a (literalVertex f (v,false)) <;> decide
    · have row : f[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hi
      have passed := pass c (List.mem_of_getElem? row)
      rcases clause_cases clause with (rfl | rfl | rfl | rfl) | ⟨l,j,atLiteral,inside⟩
      · simp [paint_output,paint_palette,row,carryBit,clauseAccepted,bit,tint]
      · simp [paint_output,paint_palette,row,carryBit,clauseAccepted,bit,tint]
      · simp [paint_output,paint_palette,row,carryBit,passed,bit,tint]
      · simp [paint_output,paint_palette,row,carryBit,passed,bit,tint]
      · have here : c[j]? = some l := List.mem_zipIdx_iff_getElem?.mp atLiteral
        obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp here
        have left := paint_left a row hj
        have right := paint_right a row hj
        have next := carry_next f a hj
        have edges := stage_separates (carryBit f a c j) (a (literalVertex f c[j]))
        simp only [SAT.stageEdges,List.mem_cons,List.not_mem_nil,or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl
        · simpa only [left,right] using edges.1
        · simpa only [right,paint_output,row,Option.getD_some,next] using edges.2.1
        · simpa only [left,paint_output,row,Option.getD_some,next] using edges.2.2.1
        · simpa only [left,paint_output,row,Option.getD_some] using edges.2.2.2.1
        · simpa only [right,paint_port] using edges.2.2.2.2
  intro x _ y _ near
  exact (compact_adjacency.mp near).elim separates (fun h => (separates h).symm)

private theorem same_outer {p : Input} {a b : Nat → Colour} (fact : Factored p a) (fixed : Anchored p b)
    (same : ∀ x ∈ outer p,a x = b x) : Factored p b := by
  refine ⟨fixed,?_,?_⟩
  · intro x hx y hy edge
    rw [← same x hx,← same y hy]
    exact fact.2.1 x hx y hy edge
  · intro r hr
    obtain ⟨c,proper,agree⟩ := fact.2.2 r hr
    exact ⟨c,proper,fun x hx => (agree x hx).trans (same x (boundary_is_outer hr hx))⟩

private theorem anchored_from_outer {p : Input} {a b : Nat → Colour} (tri : Triangle p) (fixed : Anchored p a)
    (same : ∀ x ∈ outer p,b x = a x) : Anchored p b := by
  have live {x : Nat} (hx : x ∈ slots p.2) : x ∈ outer p :=
    mem_outer.mpr ⟨tri.listed hx,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hx))⟩
  exact ⟨(same _ (live List.mem_cons_self)).trans fixed.1,
    (same _ (live (List.mem_cons_of_mem _ List.mem_cons_self))).trans fixed.2.1,
    (same _ (live (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).trans fixed.2.2⟩

theorem canonical_rows_eval {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (compiled 8 3 (compactInput f)).eval a = true ↔
      railConsistent f a ∧ f.eval (sourceAssignment f a) = true := by
  let p := compactInput f
  have tri := compact_triangle f
  rw [compiled_exact tri (fun _ hr => compact_capacity width hr)]
  constructor
  · intro facts
    obtain ⟨paint,good,agree⟩ := glue facts
    have fixed := anchored_from_outer tri facts.1 agree
    have ports (l : Literal Nat) (hl : l.1 ∈ f.vars) :
        paint (literalVertex f l) = bit (a (literalVertex f l)) :=
      (agree _ (literal_outer hl)).trans (read_free (literal_unpinned f l))
    have frame : railConsistent f a := by
      intro x hx
      have link : (literalVertex f (x,true),literalVertex f (x,false)) ∈ SAT.coloringEdges f :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,by simp [SAT.variableEdges]⟩))
      have sep := raw_separates good link
      change paint (literalVertex f (x,true)) ≠ paint (literalVertex f (x,false)) at sep
      rw [ports (x,true) hx,ports (x,false) hx] at sep
      exact bit_ne.mp sep
    refine ⟨frame,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hc
    have index : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hi,eq])
    rw [← clause_reads frame hc]
    exact no_false_clause good fixed ports index
  · rintro ⟨frame,source⟩
    have good : Proper p.1 (paintAt f a) := paint_proper frame
      (fun c hc => (clause_reads frame hc).trans ((CNF.eval_eq_true_iff ..).mp source c hc))
    have fixed := paint_anchored f a
    have fact := restriction fixed good
    apply same_outer fact (read_anchored tri a)
    intro x hx
    have recovers := read_recovers_outer tri fixed fact.2.1 hx
    cases pin : pinned p x with
    | some n =>
      change pinned (compactInput f) x = some n at pin
      rw [← recovers]
      simp [readPaint,colourNumber,pin]
    | none =>
      obtain ⟨l,rfl⟩ := outer_free_literal hx pin
      exact (paint_port f a l).trans (read_free pin).symm

theorem compiled_extension {p : Input} {m k : Nat} (tri : Triangle p)
    (fits : ∀ r ∈ pieces p,capacity m k p r = true) (a : Nat → Bool) :
    (compiled m k p).eval a = true ↔
      ∃ c,Proper p.1 c ∧ ∀ x ∈ outer p,c x = readPaint p a x := by
  rw [compiled_exact tri fits]
  refine ⟨glue,?_⟩
  rintro ⟨c,proper,same⟩
  have fixed := read_anchored tri a
  exact same_outer (restriction (anchored_from_outer tri fixed same) proper) fixed same

theorem compiled_image_eval {p : Input} {h : Graph} {code : Nat → Nat} {m k : Nat}
    (img : AdjacencyImage p.1 h code) (tri : Triangle p)
    (fits : ∀ r ∈ pieces p,capacity m k p r = true) (a : Nat → Bool) :
    (compiled m k (moved p h code)).eval a = (compiled m k p).eval (a ∘ code) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [compiled_extension (triangle_image img tri) (caps_forward_image img tri fits),compiled_extension tri fits]
  have names := outer_image img tri
  constructor
  · rintro ⟨c,proper,same⟩
    refine ⟨c ∘ code,?_,?_⟩
    · intro x hx y hy near
      exact proper _ (img.names.lower hx) _ (img.names.lower hy) ((img.edges x hx y hy).trans near)
    · intro x hx
      exact (same _ (names.lower hx)).trans (read_paint_image img tri (mem_outer.mp hx).1 a)
  · rintro ⟨c,proper,same⟩
    have inv := Function.leftInverse_invFun img.injective
    refine ⟨c ∘ Function.invFun code,?_,?_⟩
    · intro x hx y hy near
      obtain ⟨u,hu,rfl⟩ := (img.names x).mp hx
      obtain ⟨v,hv,rfl⟩ := (img.names y).mp hy
      simpa only [Function.comp_apply,inv u,inv v] using
        proper u hu v hv ((img.edges u hu v hv).symm.trans near)
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := (names x).mp hx
      rw [Function.comp_apply,inv v,same v hv,read_paint_image img tri (mem_outer.mp hv).1 a]

theorem recovered_rows_eval {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∃ h code s,PalettePaths.condenseRegularized (CrownSideRegularize.observedInput f).1 = some h ∧
      AdjacencyImage (compactInput f).1 h code ∧ compile 8 3 (moved (compactInput f) h code) = some s ∧
      ∀ a,s.eval a = true ↔ railConsistent f (a ∘ code) ∧ f.eval (sourceAssignment f (a ∘ code)) = true := by
  obtain ⟨h,code,found,img⟩ := observed_recovered_compact_image f
  let q := moved (compactInput f) h code
  have tri := compact_triangle f
  have cap : ∀ r ∈ pieces (compactInput f),capacity 8 3 (compactInput f) r = true :=
    fun _ hr => compact_capacity width hr
  have check : graphTriangle q = true := triangle_test_exact.mpr (triangle_image img tri)
  have fit : (pieces q).all (capacity 8 3 q) = true := List.all_eq_true.mpr (caps_forward_image img tri cap)
  have computed : compile 8 3 q = some (compiled 8 3 q) := by
    simp only [compile,check,fit,Bool.and_self,ite_true]
  refine ⟨h,code,compiled 8 3 q,found,img,computed,?_⟩
  intro a
  rw [compiled_image_eval img tri cap a]
  exact canonical_rows_eval width (a ∘ code)

def liftSource (f : CNF Nat) (σ : Nat → Bool) (x : Nat) : Bool :=
  σ (f.vars[x.unpair.2.unpair.1]?.getD 0) != (x.unpair.2.unpair.2 == 1)

theorem lift_literal (f : CNF Nat) (σ : Nat → Bool) {l : Literal Nat} (hit : l.1 ∈ f.vars) :
    liftSource f σ (literalVertex f l) = (σ l.1 != l.2) := by
  obtain ⟨x,b⟩ := l
  have used : x ∈ f.vars := hit
  simp only [liftSource,literalVertex,Nat.unpair_pair,List.getElem?_idxOf used,Option.getD_some]
  cases b <;> rfl

theorem lift_consistent (f : CNF Nat) (σ : Nat → Bool) : railConsistent f (liftSource f σ) := by
  intro x hx
  rw [lift_literal f σ (l := (x,true)) hx,lift_literal f σ (l := (x,false)) hx]
  change (σ x != true) ≠ (σ x != false)
  cases σ x <;> decide

theorem lift_recovers {f : CNF Nat} (σ : Nat → Bool) {x : Nat} (hit : x ∈ f.vars) :
    sourceAssignment f (liftSource f σ) x = σ x := by
  unfold sourceAssignment
  rw [lift_literal f σ (l := (x,true)) hit]
  cases σ x <;> rfl

theorem projection_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (σ : Nat → Bool) :
    (∃ a,(compiled 8 3 (compactInput f)).eval a = true ∧
      ∀ x ∈ f.vars,sourceAssignment f a x = σ x) ↔ f.eval σ = true := by
  constructor
  · rintro ⟨a,ok,matchVars⟩
    exact (CNF.eval_congr matchVars).symm.trans ((canonical_rows_eval width a).mp ok).2
  · intro source
    have agree (x : Nat) (hx : x ∈ f.vars) : sourceAssignment f (liftSource f σ) x = σ x := lift_recovers σ hx
    exact ⟨liftSource f σ,(canonical_rows_eval width _).mpr
      ⟨lift_consistent f σ,(CNF.eval_congr agree).trans source⟩,agree⟩

private def majorityAt (a b c : Nat → Bool) (x : Nat) : Bool := majority (a x) (b x) (c x)

theorem majority_not (a b c : Bool) :
    (!(majority a b c)) = majority (!a) (!b) (!c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem opposite_bit {a b : Bool} (different : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem source_majority (f : CNF Nat) (a b c : Nat → Bool) (x : Nat) :
    sourceAssignment f (majorityAt a b c) x =
      majorityAt (sourceAssignment f a) (sourceAssignment f b) (sourceAssignment f c) x :=
  majority_not _ _ _

theorem majority_invariant {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    MajorityClosed (fun a => (compiled 8 3 (compactInput f)).eval a = true) ↔
      MajorityClosed (fun a => f.eval a = true) := by
  constructor
  · intro closed a b c ha hb hc
    have accept (σ : Nat → Bool) (yes : f.eval σ = true) :
        (compiled 8 3 (compactInput f)).eval (liftSource f σ) = true :=
      (canonical_rows_eval width _).mpr
        ⟨lift_consistent f σ,(CNF.eval_congr (fun _ hx => lift_recovers σ hx)).trans yes⟩
    have probe := closed _ _ _ (accept a ha) (accept b hb) (accept c hc)
    have h := ((canonical_rows_eval width _).mp probe).2
    have agree (x : Nat) (hx : x ∈ f.vars) :
        sourceAssignment f (majorityAt (liftSource f a) (liftSource f b) (liftSource f c)) x =
          majorityAt a b c x := by
      rw [source_majority]
      simp only [majorityAt,lift_recovers a hx,lift_recovers b hx,lift_recovers c hx]
    exact (CNF.eval_congr agree).symm.trans h
  · intro closed a b c ha hb hc
    obtain ⟨fa,va⟩ := (canonical_rows_eval width a).mp ha
    obtain ⟨fb,vb⟩ := (canonical_rows_eval width b).mp hb
    obtain ⟨fc,vc⟩ := (canonical_rows_eval width c).mp hc
    apply (canonical_rows_eval width (majorityAt a b c)).mpr
    refine ⟨?_,(CNF.eval_congr (fun x _ => source_majority f a b c x)).trans (closed _ _ _ va vb vc)⟩
    intro x hx
    simp only [majorityAt,opposite_bit (fa x hx),opposite_bit (fb x hx),opposite_bit (fc x hx),← majority_not]
    cases majority (a (literalVertex f (x,true))) (b (literalVertex f (x,true)))
      (c (literalVertex f (x,true))) <;> decide

theorem transported_majority_invariant {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {h : Graph}
    {code : Nat → Nat} (img : AdjacencyImage (compactInput f).1 h code) :
    MajorityClosed (fun a => (compiled 8 3 (moved (compactInput f) h code)).eval a = true) ↔
      MajorityClosed (fun a => f.eval a = true) := by
  classical
  let p := compactInput f
  have graphs (a : Nat → Bool) :
      (compiled 8 3 (moved p h code)).eval a = (compiled 8 3 p).eval (a ∘ code) :=
    compiled_image_eval img (compact_triangle f) (fun _ hr => compact_capacity width hr) a
  rw [← majority_invariant width]
  have pull (a : Nat → Bool) : (a ∘ Function.invFun code) ∘ code = a :=
    funext fun x => congrArg a (Function.leftInverse_invFun img.injective x)
  refine ⟨?_,?_⟩
  · intro closed a b c ha hb hc
    have lift (σ : Nat → Bool) (yes : (compiled 8 3 p).eval σ = true) :
        (compiled 8 3 (moved p h code)).eval (σ ∘ Function.invFun code) = true := by
      rwa [graphs,pull]
    have yes := closed _ _ _ (lift a ha) (lift b hb) (lift c hc)
    change (compiled 8 3 (moved p h code)).eval
      (majorityAt (a ∘ Function.invFun code) (b ∘ Function.invFun code) (c ∘ Function.invFun code)) = true at yes
    have comm := pull (majorityAt a b c)
    change (majorityAt (a ∘ Function.invFun code) (b ∘ Function.invFun code) (c ∘ Function.invFun code)) ∘ code =
      majorityAt a b c at comm
    rwa [graphs,comm] at yes
  · intro closed a b c ha hb hc
    rw [graphs] at ha hb hc
    change (compiled 8 3 (moved p h code)).eval (majorityAt a b c) = true
    rw [graphs]
    exact closed (a ∘ code) (b ∘ code) (c ∘ code) ha hb hc

private theorem projects_vars (g : CNF Nat) (a : Nat → Bool) : Projects g g.vars a ↔ g.eval a = true := by
  exact ⟨fun ⟨b,yes,agree⟩ => (CNF.eval_congr agree).symm.trans yes,fun yes => ⟨a,yes,fun _ _ => rfl⟩⟩

theorem binary_projection_iff_majority (g : CNF Nat) :
    (∃ b : CNF Nat,∃ names : List Nat,(∀ r ∈ b,r.length ≤ 2) ∧ ∀ a,g.eval a = true ↔ Projects b names a) ↔
      MajorityClosed (fun a => g.eval a = true) := by
  constructor
  · rintro ⟨b,names,width,same⟩ a x y ha hx hy
    exact (same _).mpr (BinaryCoreSummary.projected_majority b names width a x y
      ((same a).mp ha) ((same x).mp hx) ((same y).mp hy))
  · intro closed
    have projected : MajorityClosed (Projects g g.vars) := by
      intro a b c ha hb hc
      exact (projects_vars g _).mpr (closed _ _ _ ((projects_vars g _).mp ha)
        ((projects_vars g _).mp hb) ((projects_vars g _).mp hc))
    have exactness := (BinaryCoreSummary.exactCheck_iff g g.vars (fun _ h => h)).mp
      (BinaryCoreSummary.exact_if_majority g g.vars (fun _ h => h) projected)
    let b := BinaryCoreSummary.summary (GuardedCoreProjection.modelTable g) g.vars
    refine ⟨b,g.vars,BinaryCoreSummary.summary_width _ _,?_⟩
    intro a
    have scope (x : Nat) (hx : x ∈ b.vars) : x ∈ g.vars := BinaryCoreSummary.summary_scope _ _ hx
    have same : Projects b g.vars a ↔ b.eval a = true := by
      exact ⟨fun ⟨y,yes,agree⟩ => (CNF.eval_congr (fun x hx => agree x (scope x hx))).symm.trans yes,
        fun yes => ⟨a,yes,fun _ _ => rfl⟩⟩
    exact (projects_vars g a).symm.trans ((exactness a).symm.trans same.symm)

theorem transported_binary_projection_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {h : Graph}
    {code : Nat → Nat} (img : AdjacencyImage (compactInput f).1 h code) :
    (∃ b : CNF Nat,∃ names : List Nat,(∀ r ∈ b,r.length ≤ 2) ∧
      ∀ a,(compiled 8 3 (moved (compactInput f) h code)).eval a = true ↔ Projects b names a) ↔
      MajorityClosed (fun a => f.eval a = true) :=
  (binary_projection_iff_majority _).trans (transported_majority_invariant width img)

end CanonicalResidual.ColourApexFold.PaletteBoundary.RailSemantics
