import ResidualFourCubeRelativeNative
import ResidualIncidenceSaturatedTernary

namespace CanonicalResidual.IncidenceSaturated.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (earlyResidual early_residual_correct early_residual_poly early_residual_width)

set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

attribute [local irreducible] ComputableInPolyTime

def exteriorBinary (p : Input) : CNF Nat :=
  (retained p).filter fun r => decide (r.length ≤ 2)

def context (p : Input) : FourCube.Relative.Input := (exteriorBinary p,bundle p)

theorem exterior_width (p : Input) : ∀ r ∈ exteriorBinary p,r.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem exterior_agrees (p : Input) (a : Nat → Bool) (yes : (retained p).eval a = true) :
    (exteriorBinary p).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1)

def compile (p : Input) : Option (CNF Nat) :=
  if ready p then (FourCube.Relative.synth (context p)).map (finish p) else none

theorem unpack {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∃ h, ready p = true ∧ FourCube.Relative.synth (context p) = some h ∧ finish p h = g := by
  cases ok : ready p
  · simp [compile,ok] at hit
  · rw [compile,ite_eq_left ok] at hit
    obtain ⟨h,found,eq⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨h,rfl,found,eq⟩

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b, (∀ v ∉ pairNames p, b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨h,ready,proof,rfl⟩ := unpack hit
  exact finish_replace ready (fun x pass =>
    (FourCube.Relative.synth_exact proof).2.2 x (exterior_agrees p x pass)) a

theorem compile_sat {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (compile_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem compile_width {p : Input} {g : CNF Nat} (hit : compile p = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨h,_,found,rfl⟩ := unpack hit
  exact IncidenceSaturated.Ternary.finish_width p h width (FourCube.Relative.synth_exact found).1

theorem compile_removes {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∀ v ∈ pairNames p, v ∉ g.vars := by
  obtain ⟨h,_,_,rfl⟩ := unpack hit
  exact IncidenceSaturated.Ternary.finish_removes p h

theorem covers_isolated_success {p : Input} {g : CNF Nat}
    (old : IncidenceSaturated.Ternary.compile p = some g) : (compile p).isSome = true := by
  obtain ⟨summary,ok,proof,_⟩ := IncidenceSaturated.Ternary.compile_unpack old
  have spec := FourCube.Ternary.synth_exact proof
  have fromOld : ∀ v ∈ summary.vars, v ∈ FourCube.names (bundle p) := by
    have no : FourCube.Ternary.obstruction (bundle p) = false := by
      cases h : FourCube.Ternary.obstruction (bundle p)
      · rfl
      · simp [FourCube.Ternary.synth,h] at proof
    have eq : FourCube.Ternary.summary (bundle p) = summary := by
      simpa [FourCube.Ternary.synth,no] using proof
    intro v used
    exact FourCube.Ternary.summary_scope (eq.symm ▸ used)
  have visible : summary.vars ⊆ FourCube.Relative.visible (context p) := by
    intro v hv
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (fromOld v hv))
    exact FourCube.Relative.visible_term hr lit
  cases new : FourCube.Relative.synth (context p)
  · exact ((FourCube.Relative.decline_no_ternary
        ((FourCube.Relative.binary_exact _).mpr (exterior_width p)) new summary spec.1 visible)
        (fun a _ => spec.2 a)).elim
  · simp [compile,ok,new]

def entry (p : CNF Nat × List Nat) : Option (CNF Nat) :=
  if p.2.length == 2 then compile (p.1,p.2.getD 0 0,p.2.getD 1 0) else none

def reduce (f : CNF Nat) : Option (CNF Nat) :=
  (IncidenceAutarky.zones f).findSome? (fun ns => entry (f,ns))

private theorem found {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ p : Input, p.1 = f ∧ compile p = some g := by
  obtain ⟨_,ns,_,_,picked,_⟩ := List.findSome?_eq_some_iff.mp hit
  unfold entry at picked
  split at picked
  · exact ⟨_,rfl,picked⟩
  · contradiction

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨p,eq,checked⟩ := found hit
  exact eq ▸ compile_sat checked

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨p,eq,checked⟩ := found hit
  exact compile_width checked (eq.symm ▸ width)

def sourceStep (f : CNF Nat) : CNF Nat :=
  let g := earlyResidual f
  (reduce g).getD g

theorem source_step_three (f : CNF Nat) : sourceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have old := early_residual_width f
  cases hit : reduce (earlyResidual f)
  · rw [sourceStep,hit,Option.getD_none]
    exact (and_iff_right old).trans (early_residual_correct f)
  · rename_i g
    have width := reduce_width hit old
    rw [sourceStep,hit,Option.getD_some]
    exact (and_iff_right width).trans ((reduce_sat hit).trans (early_residual_correct f))

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C

private theorem exterior_poly : ComputableInPolyTime exteriorBinary I C := by
  have small : ComputableInPolyTime (fun p : Input × Clause Nat => decide (p.2.length ≤ 2))
      (encPair I BatchBinary.encRow) B :=
    unary_le' ((length_list BatchBinary.encLit).comp (snd I BatchBinary.encRow)) (const 2)
  unfold exteriorBinary
  exact filterWithInput (test := fun (_ : Input) (r : Clause Nat) => decide (r.length ≤ 2))
    retained_poly small

theorem compile_poly : ComputableInPolyTime compile I O := by
  have model : ComputableInPolyTime context I FourCube.Relative.encInput := exterior_poly.prod bundle_poly
  have build := optionMapWithInput (f := finish) (FourCube.Relative.synth_poly.comp model) finish_poly
  unfold compile
  exact ready_poly.ite build (const none)

theorem entry_poly : ComputableInPolyTime entry (encPair C Ns) O := by
  let ns := snd C Ns
  let first := listGetDWithInput ns (const 0) 0
  let second := listGetDWithInput ns (const 1) 0
  have build := compile_poly.comp ((fst C Ns).prod (first.prod second))
  unfold entry
  exact (beq ((length_list N).comp ns) (const 2)).ite build (const none)

theorem reduce_poly : ComputableInPolyTime reduce C O := by
  unfold reduce
  exact findSome_poly (offer := fun f ns => entry (f,ns)) IncidenceAutarky.zones_poly entry_poly

attribute [local irreducible] reduce earlyResidual in
theorem source_step_poly : ComputableInPolyTime sourceStep C C := by
  unfold sourceStep
  have run : ComputableInPolyTime (fun g : CNF Nat => (reduce g).getD g) C C :=
    optionGetDWithInput reduce_poly (id' (encIn := C))
  exact run.comp early_residual_poly

private def split := IncidenceSaturated.Ternary.sample false

private def negativeFrame : CNF Nat := [[(2,false),(3,false)],[(3,false),(4,false)],
  [(4,false),(5,false)],[(5,false),(2,false)]]

private def switched : Input := (touched split ++ negativeFrame,split.2)

theorem linked_split_pair_accepted : (compile split).isSome = true := by
  decide +kernel

theorem negative_split_pair_declines : compile switched = none := by
  decide +kernel

end CanonicalResidual.IncidenceSaturated.Relative
