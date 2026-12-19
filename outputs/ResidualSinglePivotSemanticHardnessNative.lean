import ResidualSinglePivotSemanticHardness
import ResidualBoundedPivotNative

namespace CanonicalResidual.SinglePivotSemantic

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairEraseSemantic (guarded read)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption C
private abbrev V := encPair C encBits

theorem guarded_poly : ComputableInPolyTime guarded C C := by
  exact (listDropWithInput PairEraseSemantic.raw_poly (const 4)).of_enc_eq (fun _ => rfl)

theorem wrap_poly : ComputableInPolyTime wrap C C := listAppend' (const incident) guarded_poly

theorem unlift_poly : ComputableInPolyTime unlift L L :=
  (binary_div' (binary_sub' (fst N B) (const 4)) (const 2)).prod (snd N B)

theorem slot_poly : ComputableInPolyTime (fun q : CNF Nat × Nat => slot q.1 q.2) (encPair C U) R := by
  let i := unary_mul' (const 2) (snd C U)
  let left := listGetDWithInput (fst C U) i ([] : Clause Nat)
  let right := listGetDWithInput (fst C U) (unary_add' i (const 1)) ([] : Clause Nat)
  have get (j : Nat) : ComputableInPolyTime (fun row => read row j) R L := by
    exact (listGetDWithInput (id' (encIn := R)) (const (encOut := U) j) (0,false)).of_enc_eq
      (fun _ => rfl)
  let first := unlift_poly.comp ((get 1).comp left)
  let second := unlift_poly.comp ((get 1).comp right)
  let third := unlift_poly.comp ((get 2).comp right)
  exact cons' first (cons' second (cons' third (const [])))

theorem candidate_poly : ComputableInPolyTime candidate C C := by
  let indices := unary_range' (unary_div' (length_list R) (const 2))
  exact mapWithInput (f := fun g i => slot g i) indices slot_poly

attribute [local irreducible] recover guarded candidate in
theorem recover_poly : ComputableInPolyTime recover C O := by
  let old := fst C C
  let source := snd C C
  let formOK := EUThreeSAT.computableInPolyTime_syntaxCheck.comp source
  let check := beq (guarded_poly.comp source) old
  let accepted := (optionSome C).comp source
  let run := ((bool_and' formOK check).ite accepted (const none)).comp (id'.prod candidate_poly)
  exact run.of_enc_eq (fun q => by rw [recover]; rfl)

def reduce (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then wrap f else wrap PairEraseSemantic.emptyCube

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite wrap_poly (const (wrap PairEraseSemantic.emptyCube))

theorem reduce_exact (f : CNF Nat) : eraseAtZero (reduce f) ↔ f ∉ EUThreeSAT := by
  change eraseAtZero (reduce f) ↔ ¬ (f.IsExactThreeDistinct ∧ f.Satisfiable)
  cases check : EUThreeSAT.syntaxCheck f
  · have no : ¬ f.IsExactThreeDistinct := fun h =>
      Bool.false_ne_true (check.symm.trans ((EUThreeSAT.syntaxCheck_iff _).mpr h))
    simp [reduce,check,wrap_exact PairEraseSemantic.emptyCube_width,PairEraseSemantic.emptyCube_unsat,no]
  · have width := (EUThreeSAT.syntaxCheck_iff _).mp check
    simp [reduce,check,wrap_exact width,width]

theorem reduce_promise (f : CNF Nat) :
    (∀ r ∈ reduce f,r.length ≤ 3) ∧ (reduce f).eval (fun v => v == 2) = true ∧
      BoundedPivot.localRows (reduce f,0) = incident ∧
      (recover (BoundedPivot.outsideRows (reduce f,0))).isSome = true := by
  have image {q : CNF Nat} (well : q.IsExactThreeDistinct) :
      (∀ r ∈ wrap q,r.length ≤ 3) ∧ (wrap q).eval (fun v => v == 2) = true ∧
        BoundedPivot.localRows (wrap q,0) = incident ∧
        (recover (BoundedPivot.outsideRows (wrap q,0))).isSome = true := by
    refine ⟨wrap_width well,wrap_known_model q,local_wrap q,?_⟩
    simp [outside_wrap,recover_image well]
  cases check : EUThreeSAT.syntaxCheck f
  · simpa [reduce,check] using image PairEraseSemantic.emptyCube_width
  · simpa [reduce,check] using image ((EUThreeSAT.syntaxCheck_iff _).mp check)

def language : Set (CNF Nat) := {f | eraseAtZero f}

def badAt (f : CNF Nat) (a : Nat → Bool) : Bool :=
  (BoundedPivot.outsideRows (f,0)).eval a &&
    !((BoundedPivot.phase (f,0) false).eval a || (BoundedPivot.phase (f,0) true).eval a)

theorem badAt_exact (f : CNF Nat) (a : Nat → Bool) :
    badAt f a = true ↔ (BoundedPivot.outsideRows (f,0)).eval a = true ∧
      ¬ ∃ b : Bool,f.eval (Function.update a 0 b) = true := by
  have phases :
      (BoundedPivot.phase (f,0) false).eval a = true ∨ (BoundedPivot.phase (f,0) true).eval a = true ↔
        (BoundedPivot.summary (f,0)).eval a = true := by
    rw [← PairProjection.disjoin_eval]
    have dedupEval (r : Clause Nat) : Clause.eval a r.dedup = r.eval a := by
      rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
      simp only [List.mem_dedup]
    simp only [BoundedPivot.summary,CNF.eval_eq_true_iff,List.forall_mem_map,dedupEval]
  rw [← BoundedPivot.output_exact (f,0) a]
  change _ ↔ _ ∧ ¬ (BoundedPivot.outsideRows (f,0) ++ BoundedPivot.summary (f,0) : CNF Nat).eval a = true
  simp only [badAt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,CNF.eval_append]
  have phaseBool := Bool.or_eq_true_iff.trans phases
  constructor
  · rintro ⟨keep,miss⟩
    exact ⟨keep,fun hit => miss (phaseBool.mpr hit.2)⟩
  · rintro ⟨keep,miss⟩
    exact ⟨keep,fun hit => miss ⟨keep,phaseBool.mp hit⟩⟩

def bad (p : CNF Nat × List Bool) : Bool := badAt p.1 (SAT.assignment p.1 p.2)

theorem bad_poly : ComputableInPolyTime bad V B := by
  have left := (fst C encBits).prod (const (encOut := encPair N N) (0,0))
  have out : ComputableInPolyTime (fun p : CNF Nat × List Bool =>
      (BoundedPivot.outsideRows (p.1,0)).eval (SAT.assignment p.1 p.2)) V B :=
    CNF.computableInPolyTime_eval (PairProjection.outsideRows_poly.comp left)
      SAT.computableInPolyTime_assignment
  let data := (fst C encBits).prod (const (encOut := N) 0)
  have bit (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × List Bool =>
      (BoundedPivot.phase (p.1,0) b).eval (SAT.assignment p.1 p.2)) V B :=
    CNF.computableInPolyTime_eval ((BoundedPivot.phase_poly b).comp data)
      SAT.computableInPolyTime_assignment
  exact bool_and' out (bool_not.comp (bool_or' (bit false) (bit true)))

private theorem scope_of_rows {f g : CNF Nat} (parent : ∀ r ∈ g,∃ c ∈ f,r ⊆ c) : g.vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨c,hc,sub⟩ := parent r hr
  exact CNF.mem_vars.mpr ⟨c,hc,b,sub hl⟩

theorem badAt_congr {f : CNF Nat} {a b : Nat → Bool} (agree : ∀ v ∈ f.vars,b v = a v) :
    badAt f b = badAt f a := by
  have off : (BoundedPivot.outsideRows (f,0)).eval b = (BoundedPivot.outsideRows (f,0)).eval a :=
    CNF.eval_congr (fun v use => agree v (scope_of_rows (fun c hc =>
      ⟨c,(List.mem_filter.mp hc).1,fun _ h => h⟩) use))
  have phase (bit : Bool) : (BoundedPivot.phase (f,0) bit).eval b = (BoundedPivot.phase (f,0) bit).eval a := by
    apply CNF.eval_congr
    intro v use
    apply agree v
    apply scope_of_rows ?_ use
    intro r hr
    obtain ⟨c,used,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact ⟨c,(List.mem_filter.mp used).1,fun _ h => (List.mem_filter.mp h).1⟩
  simp only [badAt,off,phase]

theorem verifies_bad : IsVerifier encCNF Polynomial.X bad languageᶜ := by
  classical
  apply IsVerifier.of_padding
  · intro f bits _ found erase
    have h := (badAt_exact f (SAT.assignment f bits)).mp found
    exact h.2 (erase _ h.1)
  · intro f fails
    change ¬ eraseAtZero f at fails
    obtain ⟨a,h⟩ := not_forall.mp fails
    have failure := not_imp.mp h
    refine ⟨f.vars.map a,by simpa using SAT.length_vars_le f,fun pad => ?_⟩
    let b := SAT.assignment f (f.vars.map a ++ List.replicate pad false)
    change badAt f b = true
    rw [badAt_congr (fun _ used => SAT.assignment_vars_map_append f a _ used)]
    exact (badAt_exact f a).mpr failure

theorem erase_coNPComplete : coNPComplete C language := by
  have upper : language ∈ coNP C := mem_coNP.mpr (mem_NP.mpr ⟨_,_,bad_poly,verifies_bad⟩)
  have lower : PolyTimeReducible C C EUThreeSATᶜ language :=
    ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩
  exact ⟨upper,EUThreeSAT_npHard.compl.trans lower⟩

theorem P_eq_NP_of_promised_decider (check : CNF Nat → Bool)
    (native : ComputableInPolyTime check C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → f.eval (fun v => v == 2) = true →
      BoundedPivot.localRows (f,0) = incident →
      (recover (BoundedPivot.outsideRows (f,0))).isSome = true →
      (check f = true ↔ eraseAtZero f)) {X : Type} (enc : X ↪ List Bool) :
    P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !check (reduce f),bool_not.comp (native.comp reduce_poly),fun f => ?_⟩
    obtain ⟨width,sat,localPart,recognized⟩ := reduce_promise f
    have tested := (correct _ width sat localPart recognized).trans (reduce_exact f)
    cases h : check (reduce f) <;> simp_all
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

theorem exact_decider_iff_P_eq_NP :
    (∃ ask : CNF Nat → Bool, ComputableInPolyTime ask C B ∧
      ∀ f,ask f = true ↔ eraseAtZero f) ↔ P C = NP C := by
  constructor
  · rintro ⟨ask,time,answer⟩
    exact P_eq_NP_of_promised_decider ask time (fun f _ _ _ _ => answer f) C
  · intro equality
    have negative : languageᶜ ∈ P C :=
      equality.symm ▸ (mem_coNP.mp erase_coNPComplete.1)
    have positive : language ∈ P C := by simpa using compl_mem_P negative
    obtain ⟨ask,time,answer⟩ := mem_P.mp positive
    exact ⟨ask,time,fun f => (answer f).symm⟩

end CanonicalResidual.SinglePivotSemantic

