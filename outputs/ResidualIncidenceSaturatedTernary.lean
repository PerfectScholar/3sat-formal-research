import ResidualFourCubeTernaryNative
import ResidualIncidenceSaturatedNative
import ResidualPhaseChoiceHellyProductGlobalSignedEarlyErase
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.IncidenceSaturated.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (earlyResidual early_residual_correct early_residual_poly early_residual_width)

set_option maxHeartbeats 950000
set_option maxRecDepth 10000
attribute [local irreducible] ComputableInPolyTime

def compile (p : Input) : Option (CNF Nat) :=
  if ready p then (FourCube.Ternary.synth (bundle p)).map (finish p) else none

theorem compile_unpack {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∃ h, ready p = true ∧ FourCube.Ternary.synth (bundle p) = some h ∧ finish p h = g := by
  cases ok : ready p
  · simp [compile,ok] at hit
  · rw [compile,ite_eq_left ok] at hit
    obtain ⟨h,found,eq⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨h,rfl,found,eq⟩

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b, (∀ v ∉ pairNames p, b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨h,ready,proof,rfl⟩ := compile_unpack hit
  exact finish_replace ready (fun a _ => (FourCube.Ternary.synth_exact proof).2 a) a

theorem compile_sat {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (compile_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private theorem restrict_width {f : CNF Nat} (v : Nat) (b : Bool)
    (bound : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ f.restrict v b, r.length ≤ 3 := by
  intro r hr
  obtain ⟨old,used,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (bound old used)

theorem finish_width (p : Input) (h : CNF Nat)
    (width : ∀ r ∈ p.1,r.length ≤ 3) (small : ∀ r ∈ h,r.length ≤ 3) :
    ∀ r ∈ finish p h, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with before | after
  · exact width r (List.mem_filter.mp before).1
  · exact restrict_width _ _ (restrict_width _ _ small) r after

theorem compile_width {p : Input} {g : CNF Nat} (hit : compile p = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) : ∀ r ∈ g, r.length ≤ 3 := by
  obtain ⟨h,_,found,rfl⟩ := compile_unpack hit
  exact finish_width p h width (FourCube.Ternary.synth_exact found).1

theorem finish_removes (p : Input) (h : CNF Nat) :
    ∀ v ∈ pairNames p, v ∉ (finish p h).vars := by
  intro v hidden live
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp hr with before | after
  · have touches : IncidenceAutarky.touch (pairNames p) r = true :=
      List.any_eq_true.mpr ⟨(v,b),literal,List.contains_iff_mem.mpr hidden⟩
    have notTouch := (List.mem_filter.mp before).2
    simp [touches] at notTouch
  · have diffY := CNF.fst_ne_of_mem_restrict after literal
    obtain ⟨r₁,h₁,sub,_⟩ := CNF.exists_of_mem_restrict after
    have diffX := CNF.fst_ne_of_mem_restrict h₁ (sub _ literal)
    simp [pairNames,diffX,diffY] at hidden

theorem compile_removes {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∀ v ∈ pairNames p, v ∉ g.vars := by
  obtain ⟨h,_,_,rfl⟩ := compile_unpack hit
  exact finish_removes p h

def entry (p : CNF Nat × List Nat) : Option (CNF Nat) :=
  if p.2.length == 2 then compile (p.1,p.2.getD 0 0,p.2.getD 1 0) else none

def reduce (f : CNF Nat) : Option (CNF Nat) :=
  (IncidenceAutarky.zones f).findSome? (fun zone => entry (f,zone))

private theorem reduce_found {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ p : Input, p.1 = f ∧ compile p = some g := by
  obtain ⟨_,ns,_,_,picked,_⟩ := List.findSome?_eq_some_iff.mp hit
  unfold entry at picked
  split at picked
  · exact ⟨_,rfl,picked⟩
  · contradiction

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨p,eq,checked⟩ := reduce_found hit
  exact eq ▸ compile_sat checked

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g)
    (width : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ g, r.length ≤ 3 := by
  obtain ⟨p,eq,checked⟩ := reduce_found hit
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

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C

theorem compile_poly : ComputableInPolyTime compile I O := by
  have made := optionMapWithInput (f := finish) (FourCube.Ternary.synth_poly.comp bundle_poly) finish_poly
  unfold compile
  exact ready_poly.ite made (const none)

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

private def links : CNF Nat := [[(2,false),(3,true)],[(3,false),(4,true)],
  [(4,false),(5,true)],[(5,false),(2,true)]]

def sample (shared : Bool) : Input :=
  ([[(0,false),(1,false),(2,true)],[(0,false),(1,true),(3,true)],
    [(0,true),(1,false),(4,true)],[(0,true),(1,true),(if shared then 4 else 5,true)]] ++ links,0,1)

theorem samples_are_unchanged_by_erasure (shared : Bool) :
    IncidenceAutarky.erase (sample shared).1 = (sample shared).1 := by
  cases shared <;> decide +kernel

theorem binary_declines_shared_sample : IncidenceSaturated.compile (sample true) = none := by
  decide +kernel

theorem ternary_erases_pair_in_shared_sample : (reduce (sample true).1).isSome = true := by
  decide +kernel

theorem split_sample_has_quartic_obstruction : compile (sample false) = none := by
  decide +kernel

end CanonicalResidual.IncidenceSaturated.Ternary
