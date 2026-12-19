import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionSolver
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionStability

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation (Scoped)
set_option maxHeartbeats 2500000

def phase (ks : List Nat) : Bool := (ks.map fun _=>true).sum

def pull (e : Eqn) : Eqn := ⟨e.vars.flatMap mask,e.rhs+phase e.vars⟩

theorem paint_sum (ks : List Nat) (a : Nat→Bool) :
    (ks.map (productPaint a)).sum=((ks.flatMap mask).map a).sum+phase ks := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,phase,paint_mask,ih]
    cases ((mask k).map a).sum <;> cases ((rest.flatMap mask).map a).sum <;>
      cases ((rest.map fun _=>true).sum) <;> decide

theorem pull_exact (e : Eqn) (a : Nat→Bool) :
    (pull e).Holds a↔e.Holds (productPaint a) := by
  change ((e.vars.flatMap mask).map a).sum=e.rhs+phase e.vars↔(e.vars.map (productPaint a)).sum=e.rhs
  rw [paint_sum]
  cases ((e.vars.flatMap mask).map a).sum <;> cases phase e.vars <;> cases e.rhs <;> decide

theorem pull_board_exact (es : Equations) (a : Nat→Bool) :
    AffineSystem.Holds (es.map pull) a↔es.Holds (productPaint a) := by
  constructor
  · intro fit e em
    exact (pull_exact e a).mp (fit _ (List.mem_map_of_mem em))
  · intro fit e em
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp em
    exact (pull_exact old a).mpr (fit old om)

theorem normalize_exact (ns : List Nat) (es : Equations) (nd : ns.Nodup)
    (scope : ∀ e∈es,e.vars⊆ns) (a : Nat→Bool) :
    (Saturation.normalize ns es).Holds a↔es.Holds a := by
  constructor
  · intro fit e em
    exact (PhaseJoin.AffineRows.canonical_eval e nd (scope e em) a).mp (fit _ (List.mem_map_of_mem em))
  · exact Saturation.normalize_sound ns es nd scope a

theorem dyadic_board_exact (q : System) (b : Nat→Bool) :
    (Precision.newRows q).Holds b↔∀ k,∃ z,Dyadic.Matches z (fun i=>b ((names q).getD i 0))∧
      ∀ r∈Precision.compile q,Dyadic.Holds (names q).length k r z := by
  let ns := names q
  let es := Precision.completeBoard ns.length (Precision.compile q)
  have eq : AffineSystem.Holds (es.map (Precision.relabel ns)) b↔es.Holds (fun i=>b (ns.getD i 0)) := by
    constructor
    · intro fit e em
      exact (Precision.relabel_exact ns e b).mp (fit _ (List.mem_map_of_mem em))
    · intro fit e em
      obtain ⟨old,om,rfl⟩ := List.mem_map.mp em
      exact (Precision.relabel_exact ns old b).mpr (fit old om)
  exact (normalize_exact ns _ (List.nodup_dedup _) (Precision.relabel_scope ns (Precision.compile q)) b).trans
    (eq.trans (Precision.full_dyadic_projection ns.length (Precision.compile q) _))

def pulledRows (q : System) : Equations := (Precision.newRows q).map pull

theorem pulled_scope (vs : System) (g : Equations) (e : Eqn)
    (em : e∈pulledRows (Saturation.quotient vs g)) : e.vars⊆names vs := by
  let q := Saturation.quotient vs g
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp em
  have scope : Scoped (names q) (Precision.newRows q) := Saturation.normalize_scoped _ _ (List.nodup_dedup _)
  intro x xm
  obtain ⟨key,km,part⟩ := List.mem_flatMap.mp xm
  exact mask_source vs key (Saturation.quotient_names vs g ((scope old om).2 km)) part

def learnedPrepared (ns : List Nat) (q : System) (ctx : Context) : Equations :=
  Saturation.normalize ns (pairRows ctx++pulledRows q)

def learned (vs : System) (g : Equations) : Equations :=
  let q := Saturation.quotient vs g
  learnedPrepared (names vs) q (Kernel.prepare q)

theorem combined_scope (vs : System) (g : Equations) (e : Eqn)
    (em : e∈pairRows (Kernel.prepare (Saturation.quotient vs g))++pulledRows (Saturation.quotient vs g)) :
    e.vars⊆names vs := by
  rcases List.mem_append.mp em with prior|new
  · exact Saturation.learned_scope vs g e prior
  · exact pulled_scope vs g e new

theorem learned_exact (vs : System) (g : Equations) (a : Nat→Bool) :
    (learned vs g).Holds a↔(pairRows (Kernel.prepare (Saturation.quotient vs g))).Holds a∧
      (Precision.newRows (Saturation.quotient vs g)).Holds (productPaint a) := by
  let q := Saturation.quotient vs g
  let prior := pairRows (Kernel.prepare q)
  change (Saturation.normalize (names vs) (prior++pulledRows q)).Holds a↔_
  exact (normalize_exact (names vs) _ (List.nodup_dedup _) (combined_scope vs g) a).trans
    ((CanonicalResidual.AffineRelativeBasis.holds_append prior (pulledRows q) a).trans
      (Iff.rfl.and (pull_board_exact (Precision.newRows q) a)))

theorem learned_sound (vs : System) (g : Equations) (a : Nat→Bool)
    (fit : Satisfies vs a) (base : g.Holds a) : (learned vs g).Holds a := by
  have live := Saturation.quotient_model vs g a fit base
  exact (learned_exact vs g a).mpr ⟨Saturation.pair_rows_sound_general _ a live,Precision.new_rows_sound _ _ live⟩

def step (vs : System) (g : Equations) : Option Equations :=
  if XORSAT.solve g then
    let q := Saturation.quotient vs g
    let ctx := Kernel.prepare q
    if bad ctx.2 ctx.1.length then none else some (Saturation.extend g (learnedPrepared (names vs) q ctx))
  else none

theorem step_none (vs : System) (g : Equations) (sound : Saturation.Sound vs g) (h : step vs g=none) :
    ¬∃ a,Satisfies vs a := by
  rintro ⟨a,fit⟩
  have base := sound a fit
  unfold step at h
  dsimp only at h
  split at h
  · split at h
    · rename_i reject
      exact bad_reject _ reject ⟨productPaint a,Saturation.quotient_model vs g a fit base⟩
    · contradiction
  · rename_i reject
    exact reject ((XORSAT.solve_eq_true_iff g).mpr ⟨a,base⟩)

theorem step_some (vs : System) (g after : Equations) (inv : Saturation.Invariant vs g) (h : step vs g=some after) :
    Saturation.Invariant vs after∧(after=g∨g.length<after.length) := by
  unfold step at h
  dsimp only at h
  split at h
  · split at h
    · contradiction
    · have eq : Saturation.extend g (learned vs g)=after := Option.some.inj h
      subst after
      have sc : Scoped (names vs) (learned vs g) := Saturation.normalize_scoped _ _ (List.nodup_dedup _)
      refine ⟨⟨?_,Saturation.extend_scoped _ _ _ inv.2.1 sc,Saturation.extend_compact _ _ inv.2.2⟩,
        Saturation.extend_progress _ _⟩
      intro a fit
      exact (Saturation.extend_exact _ _ a).mpr ⟨inv.1 a fit,learned_sound vs g a fit (inv.1 a fit)⟩
  · contradiction

theorem step_fixed_facts (vs : System) (g : Equations) (h : step vs g=some g) :
    XORSAT.solve g=true ∧
    bad (Kernel.prepare (Saturation.quotient vs g)).2 (Kernel.prepare (Saturation.quotient vs g)).1.length=false ∧
    ∀ a,g.Holds a→(learned vs g).Holds a := by
  unfold step at h
  dsimp only at h
  split at h
  · rename_i consistent
    split at h
    · contradiction
    · rename_i notBad
      refine ⟨consistent,Bool.eq_false_iff.mpr notBad,?_⟩
      have eq : Saturation.extend g (learned vs g)=g := Option.some.inj h
      intro a base
      exact ((Saturation.extend_exact g (learned vs g) a).mp (eq.symm ▸ base)).2
  · contradiction

theorem step_fixed_dyadic (vs : System) (g : Equations) (h : step vs g=some g)
    (a : Nat→Bool) (base : g.Holds a) :
    let q := Saturation.quotient vs g
    ∀ k,∃ z,Dyadic.Matches z (fun i=>productPaint a ((names q).getD i 0)) ∧
      ∀ r∈Precision.compile q,Dyadic.Holds (names q).length k r z := by
  have facts := step_fixed_facts vs g h
  have pulled := (learned_exact vs g a).mp (facts.2.2 a base)
  exact (dyadic_board_exact _ _).mp pulled.2

#print axioms paint_sum
#print axioms pull_exact
#print axioms pull_board_exact
#print axioms dyadic_board_exact
#print axioms pulled_scope
#print axioms learned_exact
#print axioms learned_sound
#print axioms step_none
#print axioms step_some
#print axioms step_fixed_facts
#print axioms step_fixed_dyadic

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback


