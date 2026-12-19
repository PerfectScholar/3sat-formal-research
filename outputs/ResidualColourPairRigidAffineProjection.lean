import ResidualColourPairRigidScopeGlue
import ResidualPhaseAffineProjection
import ResidualGuardedParityDelayedSyndromeParallel

/-! Exact 0/1/2-phase affine summaries on the shared rigid vertices. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

abbrev Context := Prepared × List Nat
abbrev Packet := Context × List Nat

def hidden (rows : Equations) (visible : List Nat) : List Nat :=
  (XORSAT.labels rows).filter fun v => !visible.contains v

def exportRows (rows : Equations) (visible : List Nat) : Equations :=
  PhaseJoin.AffineRows.project rows (hidden rows visible)

def impossible : Equations := [⟨[],true⟩]

def chosenRows (q : Packet) (x : Nat) (b : Bool) : Equations :=
  Feedback.system q.1.1.1 (localOff q.2 (candidate q.1.1.2 x b))

def phase (q : Packet) (x : Nat) (b : Bool) : Equations :=
  if possible q.1.1.2 x b then exportRows (chosenRows q x b) q.1.2 else impossible

def fuse (F G : Equations) : Option Equations :=
  if XORSAT.solve F then
    if XORSAT.solve G then
      if Parallels.entails F G then some G
      else if Parallels.entails G F then some F
      else if Parallels.parallel F G then some (Parallels.join F G) else none
    else some F
  else some G

def phases (q : Packet) (x : Nat) : Option Equations := fuse (phase q x false) (phase q x true)

def summarize (q : Packet) : Option Equations :=
  (pick (q.1.1.1,q.2) q.1.1.2).bind (phases q)

theorem system_names {p : Pattern} {off : List Nat} {v : Nat}
    (h : v ∈ XORSAT.labels (Feedback.system p off)) : v ∈ off := by
  obtain ⟨r,seen,used⟩ := XORSAT.mem_labels.mp h
  have source {es : List Edge} {sign : Bool}
      (seen : r ∈ (es.filter (Feedback.both off)).map (Feedback.equation sign)) : v ∈ off := by
    obtain ⟨e,ok,rfl⟩ := List.mem_map.mp seen
    have ends := (Feedback.both_exact ..).mp (List.mem_filter.mp ok).2
    exact (List.mem_pair.mp (show v ∈ [e.1,e.2] from used)).elim
      (fun eq => eq.symm ▸ ends.1) (fun eq => eq.symm ▸ ends.2)
  exact (List.mem_append.mp seen).elim source source

theorem export_exact {rows : Equations} {names visible : List Nat} (scope : XORSAT.labels rows ⊆ names)
    (a : Nat → Bool) :
    (exportRows rows visible).Holds a ↔
      ∃ d,rows.Holds d ∧ ∀ v ∈ names, v ∈ visible → d v = a v := by
  rw [exportRows,PhaseJoin.AffineRows.project_exact]
  constructor
  · rintro ⟨d,agrees,fit⟩
    refine ⟨d,fit,fun v _ shown => agrees v ?_⟩
    intro used
    have h := (List.mem_filter.mp used).2
    simp only [List.contains_iff_mem.mpr shown,Bool.not_true,Bool.false_eq_true] at h
  · rintro ⟨d,fit,agrees⟩
    classical
    let t (v : Nat) := if v ∈ hidden rows visible then d v else a v
    refine ⟨t,fun v outside => ite_eq_right outside,?_⟩
    intro r present
    have same (v : Nat) (used : v ∈ r.vars) : t v = d v := by
      by_cases gone : v ∈ hidden rows visible
      · exact ite_eq_left gone
      · have original := XORSAT.mem_labels.mpr ⟨r,present,used⟩
        have shown : v ∈ visible := by
          by_contra off
          exact gone (List.mem_filter.mpr ⟨original,by simpa using off⟩)
        exact (ite_eq_right gone).trans (agrees v (scope original) shown).symm
    unfold AffineEquation.Holds
    rw [List.map_congr_left same]
    exact fit r present

theorem impossible_exact (a : Nat → Bool) : ¬ impossible.Holds a := by
  intro h
  have no := h ⟨[],true⟩ List.mem_cons_self
  simp [AffineEquation.Holds,Bool.zero_eq_false] at no

theorem phase_exact {p : Pattern} {ns visible : List Nat} {x : Nat}
    (split : splits (p,ns) (build (frame p)) x = true) (b : Bool) (a : Nat → Bool) :
    (phase ((prepare p,visible),ns) x b).Holds a ↔
      ∃ z d, ProjectedModel (p,ns) z d ∧ z x = b ∧ ∀ v ∈ ns, v ∈ visible → d v = a v := by
  let z := candidate (build (frame p)) x b
  have rows_of {t : Nat → Bool} (fit : (frame p).eval t = true) (pin : t x = b) :
      localOff ns z = localOff ns t :=
    List.filter_congr fun v used => congrArg Bool.not (by
      simpa only [z,← pin] using projected_candidate_agrees (frame_width p) split fit used)
  change (if possible (build (frame p)) x b then exportRows (Feedback.system p (localOff ns z)) visible
    else impossible).Holds a ↔ _
  split
  · rename_i allowed
    obtain ⟨t,fit,pin⟩ := possible_exact.mp allowed
    have labels : XORSAT.labels (Feedback.system p (localOff ns z)) ⊆ ns :=
      fun v h => (List.mem_filter.mp (system_names h)).1
    rw [export_exact labels]
    constructor
    · rintro ⟨d,tint,agrees⟩
      exact ⟨t,d,⟨fit,rows_of fit pin ▸ tint⟩,pin,agrees⟩
    · rintro ⟨t,d,⟨fit,tint⟩,pin,agrees⟩
      exact ⟨d,by rwa [rows_of fit pin],agrees⟩
  · rename_i missing
    exact ⟨fun h => (impossible_exact a h).elim,fun ⟨t,_,fit,pin,_⟩ =>
      (missing (possible_exact.mpr ⟨t,fit.1,pin⟩)).elim⟩

private theorem no_model {F : Equations} (no : XORSAT.solve F ≠ true) (a : Nat → Bool) : ¬ F.Holds a :=
  fun h => no ((XORSAT.solve_eq_true_iff F).mpr ⟨a,h⟩)

theorem fuse_exact {F G H : Equations} (found : fuse F G = some H) (a : Nat → Bool) :
    H.Holds a ↔ F.Holds a ∨ G.Holds a := by
  unfold fuse at found
  split at found
  · split at found
    · rename_i liveG
      split at found
      · rename_i dominates
        obtain rfl := Option.some.inj found
        exact ⟨Or.inr,fun h => h.elim ((Parallels.entails_exact F G).mp dominates a) id⟩
      · split at found
        · rename_i dominates
          obtain rfl := Option.some.inj found
          exact ⟨Or.inl,fun h => h.elim id ((Parallels.entails_exact G F).mp dominates a)⟩
        · split at found
          · rename_i parallel
            obtain rfl := Option.some.inj found
            exact Parallels.join_exact F G parallel liveG a
          · contradiction
    · rename_i dead
      obtain rfl := Option.some.inj found
      exact ⟨Or.inl,fun h => h.resolve_right (no_model dead a)⟩
  · rename_i dead
    obtain rfl := Option.some.inj found
    exact ⟨Or.inr,fun h => h.resolve_left (no_model dead a)⟩

theorem fuse_total_of_nested {F G : Equations}
    (nested : (∀ a,F.Holds a → G.Holds a) ∨ (∀ a,G.Holds a → F.Holds a)) :
    ∃ H, fuse F G = some H := by
  unfold fuse
  split
  · split
    · rcases nested with h | h
      · rw [ite_eq_left ((Parallels.entails_exact F G).mpr h)]
        exact ⟨_,rfl⟩
      · split
        · exact ⟨_,rfl⟩
        · rw [ite_eq_left ((Parallels.entails_exact G F).mpr h)]
          exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem fuse_total_of_parallel {F G : Equations} (parallel : Parallels.parallel F G = true) :
    ∃ H, fuse F G = some H := by
  rw [fuse,ite_eq_left parallel]
  split <;> try exact ⟨_,rfl⟩
  split <;> try exact ⟨_,rfl⟩
  split <;> try exact ⟨_,rfl⟩
  split <;> exact ⟨_,rfl⟩

theorem summarize_exact {p : Pattern} {ns : List Nat} {H : Equations}
    (found : summarize ((prepare p,rigid (prepare p)),ns) = some H) (a : Nat → Bool) :
    H.Holds a ↔ ScopedAt p ns a := by
  let q : Packet := ((prepare p,rigid (prepare p)),ns)
  change (pick (p,ns) (build (frame p))).bind (phases q) = some H at found
  cases chosen : pick (p,ns) (build (frame p)) with
  | none => simp only [chosen,Option.bind,reduceCtorEq] at found
  | some x =>
    have go : phases q x = some H := by simpa only [chosen,Option.bind] using found
    have split : splits (p,ns) (build (frame p)) x = true := List.find?_some chosen
    have parsed := fuse_exact go a
    change H.Holds a ↔
      (phase ((prepare p,rigid (prepare p)),ns) x false).Holds a ∨
      (phase ((prepare p,rigid (prepare p)),ns) x true).Holds a at parsed
    rw [phase_exact split false,phase_exact split true] at parsed
    refine parsed.trans ⟨?_,?_⟩
    · rintro (⟨z,d,fit,_,agrees⟩ | ⟨z,d,fit,_,agrees⟩) <;> exact ⟨z,d,fit,agrees⟩
    · rintro ⟨z,d,fit,agrees⟩
      cases pin : z x
      · exact .inl ⟨z,d,fit,pin,agrees⟩
      · exact .inr ⟨z,d,fit,pin,agrees⟩

theorem summarize_total {p : Pattern} {ns : List Nat} (bound : AtMostTwoProjections (frame p) ns)
    (compat : ∀ x, splits (p,ns) (build (frame p)) x = true →
      ∃ H, phases ((prepare p,rigid (prepare p)),ns) x = some H) :
    ∃ H, summarize ((prepare p,rigid (prepare p)),ns) = some H := by
  obtain ⟨x,listed,split⟩ := pivot_of_two_projections (q := (p,ns)) (frame_width p) bound
  change ∃ H, (pick (p,ns) (build (frame p))).bind
    (phases ((prepare p,rigid (prepare p)),ns)) = some H
  cases h : pick (p,ns) (build (frame p)) with
  | none => exact ((List.find?_eq_none.mp h x listed) split).elim
  | some y => exact compat y (List.find?_some h)

theorem summarize_total_of_dominant {p : Pattern} {ns : List Nat} {z : Nat → Bool}
    (bound : AtMostTwoProjections (frame p) ns)
    (dominates : ∀ t d, ProjectedModel (p,ns) t d → ProjectedModel (p,ns) z d) :
    ∃ H, summarize ((prepare p,rigid (prepare p)),ns) = some H := by
  apply summarize_total bound
  intro x split
  let q : Packet := ((prepare p,rigid (prepare p)),ns)
  have entails (b : Bool) (a : Nat → Bool) (h : (phase q x b).Holds a) :
      (phase q x (z x)).Holds a := by
    obtain ⟨t,d,model,_,agrees⟩ := (phase_exact split b a).mp h
    exact (phase_exact split (z x) a).mpr ⟨z,d,dominates t d model,rfl,agrees⟩
  unfold phases
  apply fuse_total_of_nested
  cases pick : z x
  · exact .inr (fun a h => by simpa only [pick] using entails true a h)
  · exact .inl (fun a h => by simpa only [pick] using entails false a h)

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
