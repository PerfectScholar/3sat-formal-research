
import BicliqueAutoGeometry

namespace CanonicalResidual.Coverage.BicliqueAuto.Selective

open Cslib.Logic.PL Cslib.Complexity
open ChoiceCapacity.Transversal.Deficit ConflictTransversal ConflictTransversal.ClassRelaxation SemanticSupport
open BicliqueBatch

def choose (es : List Edge) : List Lane :=
  (propose es).filter (fun lane => (edgeKeys lane).all es.contains)

theorem chosen_edges (es : List Edge) : allKeys (choose es) ⊆ es := by
  intro e used
  obtain ⟨lane,seen,contains⟩ := List.mem_flatMap.mp used
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp seen).2 e contains)

def readUsing (allowedEdges : List Edge) (r : Clause Nat) : Option Edge :=
  (read r).filter allowedEdges.contains

def savedUsing (es : List Edge) (f : CNF Nat) : CNF Nat :=
  f.filter (fun r => !(readUsing es r).isSome)

private theorem using_spec {es : List Edge} {e : Edge} {r : Clause Nat} :
    readUsing es r = some e ↔ read r = some e ∧ e ∈ es := by
  unfold readUsing
  cases read r <;> simp [Option.filter]
  exact ⟨fun ⟨h,eq⟩ => ⟨eq,eq ▸ h⟩,fun ⟨eq,h⟩ => ⟨eq.symm ▸ h,eq⟩⟩

theorem untouched {f : CNF Nat} {r : Clause Nat} (seen : r ∈ f)
    (notChosen : ∀ e, read r = some e → e ∉ allKeys (choose (keys f))) :
    r ∈ savedUsing (allKeys (choose (keys f))) f := by
  apply List.mem_filter.mpr
  refine ⟨seen,?_⟩
  cases h : readUsing (allKeys (choose (keys f))) r with
  | none => rfl
  | some e =>
    have source := using_spec.mp h
    exact (notChosen e source.1 source.2).elim

private theorem rule_exact {f : CNF Nat} {es : List Edge} (subset : es ⊆ keys f) (a : Nat → Bool) :
    f.eval a = true ↔ (savedUsing es f).eval a = true ∧ ∀ e ∈ es, allowed a e := by
  rw [source_eval]
  simp only [CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨keep,all⟩
    refine ⟨fun r hr => ?_,fun e he => all e (subset he)⟩
    have src := (List.mem_filter.mp hr).1
    cases h : read r with
    | none => exact keep r (List.mem_filter.mpr ⟨src,by simp [h]⟩)
    | some e =>
      exact (read_eval h a).mpr (all e (List.mem_filterMap.mpr ⟨r,src,h⟩))
  · rintro ⟨keep,selected⟩
    refine ⟨fun r hr => keep r (List.mem_filter.mpr
      ⟨(List.mem_filter.mp hr).1,by
        have off : read r = none := by
          have test := (List.mem_filter.mp hr).2
          cases h : read r <;> simp [h] at test ⊢
        simp [readUsing,off]⟩),fun e he => ?_⟩
    by_cases touched : e ∈ es
    · exact selected e touched
    · obtain ⟨r,hr,h⟩ := List.mem_filterMap.mp he
      have save : r ∈ savedUsing es f := List.mem_filter.mpr ⟨hr,by
        simp [readUsing,h,Option.filter,List.contains_iff_mem,touched]⟩
      exact (read_eval h a).mp (keep r save)

def make (f : CNF Nat) : Option (CNF Nat) :=
  let bs := choose (keys f)
  let g := savedUsing (allKeys bs) f ++ routed (baseOf f) bs
  if boundCheck g then some g else none

theorem exact_projection {f g : CNF Nat} (hit : make f = some g) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool, (∀ v < baseOf f, b v = a v) ∧ g.eval b = true := by
  let bs := choose (keys f)
  let keep := savedUsing (allKeys bs) f
  let out := keep ++ routed (baseOf f) bs
  have h : (if boundCheck out then some out else none) = some g := hit
  by_cases ok : boundCheck out = true
  · have eq : out = g := by simpa [ok] using h
    subst g
    have olds : Old (baseOf f) bs := fun lane hm =>
      proposal_old f lane (List.mem_filter.mp hm).1
    have scope : ∀ v ∈ keep.vars, v < baseOf f := by
      intro v hv
      obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp hv
      exact base_bound (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,s,hl⟩)
    rw [rule_exact (chosen_edges (keys f)) a,model_keys,projection keep (baseOf f) bs scope olds a]
  · simp [ok] at h

theorem shape {f g : CNF Nat} (hit : make f = some g) : Shape (labeled g) := by
  unfold make at hit
  dsimp only at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact checked_shape (by assumption)
  · contradiction

def solve (cap : Nat) (f : CNF Nat) : Option Bool :=
  (make f).bind (fun g => HallProbe.Induced.solveTrim cap (labeled g))

theorem sound {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve cap f = some b) : b = true ↔ f.Satisfiable := by
  cases h : make f with
  | none => simp [solve,h] at hit
  | some g =>
    have valid := shape h
    have answer : HallProbe.Induced.solveTrim cap (labeled g) = some b := by
      simpa [solve,h] using hit
    rw [HallProbe.Induced.solveTrim_same valid,← HallProbe.solve_same valid] at answer
    rw [HallProbe.solve_exact valid answer]
    change HasTransversal (ConflictTransversal.encode g) ↔ f.Satisfiable
    rw [encode_exact]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(exact_projection h a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨w,_,yes⟩ := (exact_projection h a).mp ha
      exact ⟨w,yes⟩


theorem preserves_unselected_rows {f g : CNF Nat} (compiled : make f = some g)
    {r : Clause Nat} (seen : r ∈ f)
    (outside : ∀ e, read r = some e → e ∉ allKeys (choose (keys f))) :
    r ∈ g := by
  unfold make at compiled
  dsimp only at compiled
  split at compiled
  · obtain rfl := Option.some.inj compiled
    exact List.mem_append_left _ (untouched seen outside)
  · contradiction

theorem normalized_sound {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve cap (ChoiceLearning.prepareThree 1 f) = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (sound hit).trans (ChoiceLearning.prepareThree_exact 1 f)

end CanonicalResidual.Coverage.BicliqueAuto.Selective

#print axioms CanonicalResidual.Coverage.BicliqueAuto.Selective.sound


