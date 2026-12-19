import ResidualTwoClauseBinaryConsequencesExact

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ImplicationCover (Oracle base base_width falsifiable falsifiable_exact)

def wideRows (f : CNF Nat) : CNF Nat := f.filter fun r => decide (2 < r.length)

def blockedPartners (o : Oracle) (rows : CNF Nat) : Bool :=
  rows.any fun r => rows.any fun s => !compatiblePair o r s

def learns (o : Oracle) (wide : CNF Nat) (q : Clause Nat) : Bool :=
  let pins := denial q
  ProjectedPins.Shared.check o pins && blockedPartners o (wide.map (available o pins))

def learned (f : CNF Nat) : CNF Nat :=
  let o := GuardImplicationTable.build (base f)
  let wide := wideRows f
  (candidates f).filter (learns o wide)

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

theorem learns_exact {b : CNF Nat} (width : ∀ r ∈ b,r.length ≤ 2) (wide : CNF Nat) (q : Clause Nat) :
    learns (GuardImplicationTable.build b) wide q = true ↔
      (∃ a,b.eval a = true ∧ q.eval a = false) ∧
      ∃ r ∈ wide, ∃ s ∈ wide, ∀ a,(full (b,r,s)).eval a = true → q.eval a = true := by
  let o := GuardImplicationTable.build b
  let pins := denial q
  constructor
  · intro yes
    obtain ⟨live,bad⟩ := Bool.and_eq_true_iff.mp yes
    have here : falsifiable o q = true := live
    refine ⟨(falsifiable_exact width q).mp here,?_⟩
    obtain ⟨a,ha,found⟩ := List.any_eq_true.mp bad
    obtain ⟨c,hc,missing⟩ := List.any_eq_true.mp found
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    have nope : impliesRow o (r,s) q = true := by
      change !(ProjectedPins.Shared.check o pins && compatiblePair o (available o pins r) (available o pins s)) = true
      rw [live,Bool.true_and]
      exact missing
    exact ⟨r,hr,s,hs,(impliesRow_exact (p := (b,r,s)) width q).mp nope⟩
  · rintro ⟨openQ,r,hr,s,hs,yes⟩
    have live : ProjectedPins.Shared.check o pins = true := (falsifiable_exact width q).mpr openQ
    have nope := (impliesRow_exact (p := (b,r,s)) width q).mpr yes
    change !(ProjectedPins.Shared.check o pins && compatiblePair o (available o pins r) (available o pins s)) = true at nope
    rw [live,Bool.true_and] at nope
    exact Bool.and_eq_true_iff.mpr ⟨live,List.any_eq_true.mpr
      ⟨available o pins r,List.mem_map_of_mem hr,
        List.any_eq_true.mpr ⟨available o pins s,List.mem_map_of_mem hs,nope⟩⟩⟩

theorem learned_exact (f : CNF Nat) (q : Clause Nat) :
    q ∈ learned f ↔ q ∈ candidates f ∧
      (∃ a,(base f).eval a = true ∧ q.eval a = false) ∧
      ∃ r ∈ wideRows f, ∃ s ∈ wideRows f, ∀ a,(full (base f,r,s)).eval a = true → q.eval a = true := by
  rw [learned,List.mem_filter,learns_exact (base_width f)]

theorem learned_width (f : CNF Nat) : ∀ q ∈ learned f,q.length ≤ 2 :=
  fun q h => (candidates_exact.mp ((learned_exact f q).mp h).1).1

theorem enrich_model (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = f.eval a := by
  rw [enrich,CNF.eval_append]
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => (Bool.and_eq_true_iff.mp h).1,fun model => ?_⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨model,(CNF.eval_eq_true_iff ..).mpr fun q hq => ?_⟩
  obtain ⟨_,_,r,hr,s,hs,law⟩ := (learned_exact f q).mp hq
  have below : (base f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun _ x => (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp x).1
  have left := (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  have right := (CNF.eval_eq_true_iff ..).mp model s (List.mem_filter.mp hs).1
  exact law a (by simp [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,below,left,right])

def align (f : CNF Nat) : CNF Nat :=
  let g := ClauseMinimum.normalize f
  if ClauseMinimum.narrow g then g else enrich g

theorem align_model (f : CNF Nat) (a : Nat → Bool) : (align f).eval a = f.eval a := by
  change (if ClauseMinimum.narrow (ClauseMinimum.normalize f) then ClauseMinimum.normalize f
    else enrich (ClauseMinimum.normalize f)).eval a = _
  split
  · exact ClauseMinimum.normalize_model f a
  · exact (enrich_model _ a).trans (ClauseMinimum.normalize_model f a)

def resolve (f : CNF Nat) : Option Bool :=
  ClauseMinimum.resolve (align f)

theorem resolve_exact {f : CNF Nat} {b : Bool} (hit : resolve f = some b) :
    b = true ↔ f.Satisfiable := by
  simpa only [CNF.Satisfiable,align_model] using ClauseMinimum.resolve_exact (f := align f) hit

def attempt (f : CNF Nat) : Option Bool :=
  (resolve f).orElse fun _ => ClauseMinimum.attempt f

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : resolve f with
  | none => exact ClauseMinimum.attempt_sound (by simpa [attempt,h] using hit)
  | some c =>
    have same : c = b := by simpa [attempt,h] using hit
    exact resolve_exact (h.trans (congrArg some same))

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : ClauseMinimum.attempt f = some b) :
    attempt f = some b := by
  cases h : resolve f with
  | none => simp [attempt,h,hit]
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((resolve_exact h).trans (ClauseMinimum.attempt_sound hit).symm)
    simp [attempt,h,eq]

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
