import ResidualScopeGuardStarTriangleFreeExact
import ResidualScopeGuardMiddleCutBarrierNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget Shape freshName pad)
open LinearEncoding (Indexed original)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev J := encPair R U
private abbrev S := encPair J U

private theorem slots_poly : ComputableInPolyTime slots J (encList S) :=
  mapWithInput (f := fun (p : Indexed) j => (p,j)) (const (encOut := encList U) (List.range 3)) id'

private theorem sites_poly : ComputableInPolyTime sites C (encList S) :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => slots p) (zipIdx R) (slots_poly.comp (snd C J))

private theorem key_poly : ComputableInPolyTime key S N :=
  binary_add' (binary_mul' (const 3) (unary_to_binary.comp (fst J U).snd'))
    (unary_to_binary.comp (snd J U))

private theorem copy_poly : ComputableInPolyTime copy S N :=
  binary_add' (binary_mul' (const 4) key_poly) (const 1)

private theorem reads_poly : ComputableInPolyTime reads S L := by
  change ComputableInPolyTime (fun s : Site => s.1.1.getD s.2 (0,false)) S L
  simpa only [List.getD_eq_getElem?_getD] using
    listGetDWithInput (fst J U).fst' (snd J U) (0,false)

private theorem fresh_poly (g : Gadget) :
    ComputableInPolyTime (fun p : Nat × Nat => freshName g p.1 p.2) (encPair N N) N :=
  binary_add' (binary_mul' (const 4)
    (binary_add' (binary_mul' (const g.bound) (fst N N)) (snd N N))) (const 3)

private theorem picked_poly : ComputableInPolyTime (fun p : Site => (copy p,true)) S L :=
  copy_poly.prod (const true)

private theorem core_poly : ComputableInPolyTime core J R := by
  have atSlot (j : Nat) := picked_poly.comp ((id' (encIn := J)).prod (const j))
  exact cons' (atSlot 0) (cons' (atSlot 1) (cons' (atSlot 2) (const [])))

private theorem link_poly (g : Gadget) : ComputableInPolyTime (link g) S R := by
  have source := (binary_mul' (const 2) reads_poly.fst').prod reads_poly.snd'
  have guardCode : ComputableInPolyTime (guard g) S L :=
    (fresh_poly g |>.comp (key_poly.prod (const g.port.1))).prod (const g.port.2)
  exact cons' (copy_poly.prod (const false)) (cons' source (cons' guardCode (const [])))

private theorem pad_poly (g : Gadget) : ComputableInPolyTime (fun s : Site => pad g (key s)) S C := by
  let ctx := fst (encPair S R) L
  let l := snd (encPair S R) L
  have lifted := ((fresh_poly g).comp ((key_poly.comp ctx.fst').prod l.fst')).prod l.snd'
  have liftRow := mapWithInput (f := fun (w : Site × Clause Nat) (l : Literal Nat) =>
    (freshName g (key w.1) l.1,l.2)) (snd S R) lifted
  exact mapWithInput (f := fun (s : Site) (r : Clause Nat) => r.relabel (freshName g (key s)))
    (const g.formula) liftRow

theorem encode_poly (g : Gadget) : ComputableInPolyTime (encode g) C C := by
  have cores := (map core_poly).comp (zipIdx R)
  have links := (map (link_poly g)).comp sites_poly
  have pads := flatMapWithInput (f := fun (_ : CNF Nat) s => pad g (key s))
    sites_poly ((pad_poly g).comp (snd C S))
  exact listAppend' (listAppend' cores links) pads

def reduce (g : Gadget) (f : CNF Nat) : CNF Nat := encode g (Barrier.source f)

theorem reduce_poly (g : Gadget) : ComputableInPolyTime (reduce g) C C :=
  (encode_poly g).comp Barrier.source_poly

theorem reduce_shape (g : Gadget) (f : CNF Nat) : Shape (reduce g f) ∧ reduce g f ≠ [] :=
  ⟨encode_shape g (Barrier.source_shape f).1,encode_nonempty g (Barrier.source_shape f).2⟩

theorem reduce_exact (g : Gadget) (f : CNF Nat) : (reduce g f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (encode_exact g (fun r hr => ((Barrier.source_shape f).1 r hr).1)).trans (Barrier.source_exact f)

theorem reduce_declines (g : Gadget) (f : CNF Nat) : PooledUnits.solve (reduce g f) = none :=
  solve_declines (reduce_shape g f).1.1 (reduce_shape g f).1.2 (reduce_shape g f).2

def Stalled (f : CNF Nat) : Prop := (∀ r ∈ f, r.length ≤ 3) ∧ PooledUnits.solve f = none

def stalledSAT : Set (CNF Nat) := {f | Stalled f ∧ f.Satisfiable}

def stalledCheck (f : CNF Nat) : Bool := StarConsequences.widthCheck f && (PooledUnits.solve f == none)

theorem stalledCheck_exact (f : CNF Nat) : stalledCheck f = true ↔ Stalled f := by
  simp [stalledCheck,StarConsequences.widthCheck,Stalled,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq]

theorem stalledCheck_poly : ComputableInPolyTime stalledCheck C B := by
  have small : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B := by fun_prop
  have width := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3)) id' (small.comp (snd C R))
  exact bool_and' width (beq PooledUnits.solve_poly (const none))

theorem shape_npHard : NPHard C {f : CNF Nat | (Shape f ∧ f ≠ []) ∧ f.Satisfiable} := by
  obtain ⟨g⟩ := Padding.gadget_exists
  refine EUThreeSAT_npHard.trans ⟨reduce g,reduce_poly g,fun f => ?_⟩
  change f ∈ EUThreeSAT ↔ (Shape (reduce g f) ∧ reduce g f ≠ []) ∧ (reduce g f).Satisfiable
  exact ((and_iff_right (reduce_shape g f)).trans (reduce_exact g f)).symm

theorem stalled_npComplete : NPComplete C stalledSAT := by
  obtain ⟨g⟩ := Padding.gadget_exists
  have lower : NPHard C stalledSAT := EUThreeSAT_npHard.trans ⟨reduce g,reduce_poly g,fun f => by
    have stalled : Stalled (reduce g f) :=
      ⟨fun r hr => ((reduce_shape g f).1.1.1 r hr).1.le,reduce_declines g f⟩
    change f ∈ EUThreeSAT ↔ Stalled (reduce g f) ∧ (reduce g f).Satisfiable
    exact ((and_iff_right stalled).trans (reduce_exact g f)).symm⟩
  have upper : PolyTimeReducible C C stalledSAT ThreeSAT := by
    refine ⟨fun f => if stalledCheck f then f else ([[]] : CNF Nat),
      stalledCheck_poly.ite id' (const [[]]),?_⟩
    intro f
    change (Stalled f ∧ f.Satisfiable) ↔ (if stalledCheck f then f else [[]]) ∈ ThreeSAT
    cases hit : stalledCheck f with
    | true =>
      have h := (stalledCheck_exact f).mp hit
      change (Stalled f ∧ f.Satisfiable) ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
      exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨h,p.2⟩⟩
    | false =>
      have no : ¬ Stalled f := fun h => Bool.false_ne_true (hit.symm.trans ((stalledCheck_exact f).mpr h))
      simp [no,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,lower⟩

theorem P_eq_NP_if_triangle_free_decided (decider : CNF Nat → Bool) (native : ComputableInPolyTime decider C B)
    (correct : ∀ f, Shape f → f ≠ [] → (decider f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  obtain ⟨g⟩ := Padding.gadget_exists
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨decider ∘ reduce g,native.comp (reduce_poly g),fun f => ?_⟩
    have ready := reduce_shape g f
    exact ((correct _ ready.1 ready.2).trans (reduce_exact g f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

private def rejectingControl : CNF Nat := GuardAnchorChoice.impossible

private def acceptingControl : CNF Nat := [(0,true),(1,false),(2,false)] :: rejectingControl.tail

theorem matched_controls (g : Gadget) :
    acceptingControl.map DistinctSupports.support = rejectingControl.map DistinctSupports.support ∧
    (reduce g acceptingControl).Satisfiable ∧ ¬(reduce g rejectingControl).Satisfiable ∧
    (reduce g acceptingControl).length = (reduce g rejectingControl).length ∧
    PooledUnits.solve (reduce g acceptingControl) = none ∧ PooledUnits.solve (reduce g rejectingControl) = none := by
  have sourceGood : Barrier.source acceptingControl = acceptingControl := by decide +kernel
  have sourceBad : Barrier.source rejectingControl = rejectingControl := by decide +kernel
  have sourceBaseline : Barrier.source ([[]] : CNF Nat) = rejectingControl := by decide +kernel
  have malformed : ¬ (([[]] : CNF Nat) ∈ EUThreeSAT) := by
    intro allowed
    have row := allowed.1 [] List.mem_cons_self
    simp [Clause.IsExactThreeDistinct] at row
  have bad : ¬ rejectingControl.Satisfiable := by
    intro sat
    exact malformed ((Barrier.source_exact _).mp (sourceBaseline.symm ▸ sat))
  have good : acceptingControl.Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  have sizes : acceptingControl.length = rejectingControl.length := by decide +kernel
  refine ⟨by decide +kernel,(reduce_exact g _).mpr ⟨by decide +kernel,good⟩,
    fun sat => bad ((reduce_exact g _).mp sat).2,?_,reduce_declines g _,reduce_declines g _⟩
  simp only [reduce,encode_rows,sourceGood,sourceBad,sizes]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
