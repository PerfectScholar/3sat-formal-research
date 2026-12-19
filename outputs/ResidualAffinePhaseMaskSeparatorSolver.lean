import ResidualAffinePhaseMaskSeparator

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator

open Cslib.Logic.PL
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open ClosedComponentSqueeze (assignments assignments_of_fits assignments_count)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

abbrev Plan := (Query × Query) × (Equations × Names)

def prepare (q : Query) (cut : Names) : Plan :=
  (((leftBoard q.1 cut,TwoTerminal.localRows q.2 cut),
    (rightBoard q.1 cut,TwoTerminal.outsideRows q.2 cut)),(bridge q.1 cut,cut))

def withPins (p : Query) (pins : Equations) : Query := (p.1 ++ pins,p.2)

def wordNames (rows : Equations) : Names := rows.map fun _ => 0

def branch (p : Plan) (word : List Bool) : Option Bool :=
  let left := Joint.solve (withPins p.1.1 (leftPins p.2.2 p.2.1 word))
  let right := Joint.solve (withPins p.1.2 (rightPins p.2.2 p.2.1 word))
  if left == some false || right == some false then some false
  else if left == some true && right == some true then some true else none

theorem branch_exact {q : Query} {cut : Names} {word : List Bool} {b : Bool}
    (got : branch (prepare q cut) word = some b) :
    b = true ↔ Satisfiable (leftPhase q cut (bridge q.1 cut) word) ∧
      Satisfiable (rightPhase q cut (bridge q.1 cut) word) := by
  let l := leftPhase q cut (bridge q.1 cut) word
  let r := rightPhase q cut (bridge q.1 cut) word
  change (if Joint.solve l == some false || Joint.solve r == some false then some false
    else if Joint.solve l == some true && Joint.solve r == some true then some true
    else none) = some b at got
  split at got
  · rename_i bad
    obtain rfl := Option.some.inj got
    have no : ¬ (Satisfiable l ∧ Satisfiable r) := by
      intro h
      rcases Bool.or_eq_true_iff.mp bad with hl | hr
      · exact Bool.false_ne_true ((Joint.solve_exact (beq_iff_eq.mp hl)).mpr h.1)
      · exact Bool.false_ne_true ((Joint.solve_exact (beq_iff_eq.mp hr)).mpr h.2)
    simpa [l,r] using (show false = true ↔ Satisfiable l ∧ Satisfiable r by simp [no])
  · split at got
    · rename_i good
      obtain rfl := Option.some.inj got
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨fun _ => ⟨(Joint.solve_exact (beq_iff_eq.mp hl)).mp rfl,
        (Joint.solve_exact (beq_iff_eq.mp hr)).mp rfl⟩,fun _ => rfl⟩
    · cases got

def somePhase (answers : List (Option Bool)) : Option Bool :=
  if answers.any (· == some true) then some true
  else if answers.all (· == some false) then some false else none

def inspect (cap : Nat) (p : Plan) : Option Bool :=
  let names := wordNames p.2.1
  if names.length ≤ cap then somePhase ((assignments cap names).map (branch p)) else none

theorem inspect_exact {cap : Nat} {q : Query} {cut : Names} {b : Bool} (closed : Closed q.2 cut)
    (got : inspect cap (prepare q cut) = some b) : b = true ↔ Satisfiable q := by
  let rows := bridge q.1 cut
  let names := wordNames rows
  let ws := assignments cap names
  let answers := ws.map (branch (prepare q cut))
  change (if names.length ≤ cap then somePhase answers else none) = some b at got
  split at got
  · rename_i fit
    have mem (w : List Bool) : w ∈ ws ↔ w.length = rows.length := by
      change w ∈ assignments cap names ↔ _
      rw [assignments_of_fits fit,mem_bitWords]
      simp only [names,wordNames,List.length_map]
    unfold somePhase at got
    split at got
    · rename_i yes
      obtain rfl := Option.some.inj got
      obtain ⟨_,listed,hit⟩ := List.any_eq_true.mp yes
      obtain ⟨w,used,rfl⟩ := List.mem_map.mp listed
      have good := (branch_exact (beq_iff_eq.mp hit)).mp rfl
      exact ⟨fun _ => (factor_sat q cut closed).mpr ⟨w,(mem w).mp used,good⟩,fun _ => rfl⟩
    · split at got
      · rename_i no
        obtain rfl := Option.some.inj got
        refine ⟨fun h => (Bool.false_ne_true h).elim,fun sat => ?_⟩
        obtain ⟨w,width,models⟩ := (factor_sat q cut closed).mp sat
        have bad := List.all_eq_true.mp no _ (List.mem_map_of_mem ((mem w).mpr width))
        exact (branch_exact (beq_iff_eq.mp bad)).mpr models
      · cases got
  · cases got

theorem phase_budget {cap : Nat} {F : Equations} {cut : Names}
    (fits : (bridge F cut).length ≤ cap) :
    (assignments cap (wordNames (bridge F cut))).length = 2^(bridge F cut).length := by
  have width : (wordNames (bridge F cut)).length = (bridge F cut).length := List.length_map ..
  rw [assignments_count (width.symm ▸ fits),width]

def candidates (q : Query) : List Names := ClosedComponentSqueeze.components q.2

def direct (cap : Nat) (q : Query) : Option Bool :=
  let visible := observed q
  ((candidates visible).map (fun cut => inspect cap (prepare visible cut))).findSome? id

theorem direct_exact {cap : Nat} {q : Query} {b : Bool} (got : direct cap q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨front,answer,tail,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp got
  have listed : answer ∈ (candidates (observed q)).map (fun cut => inspect cap (prepare (observed q) cut)) := by
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨cut,used,rfl⟩ := List.mem_map.mp listed
  exact (inspect_exact (fun _ hr _ hl => ClosedComponentSqueeze.components_closed used hr hl) hit).trans
    (observed_sat q)

def solve (cap : Nat) (q : Query) : Option Bool := (direct cap q).orElse fun _ => Joint.solve q

theorem solve_exact {cap : Nat} {q : Query} {b : Bool} (got : solve cap q = some b) :
    b = true ↔ Satisfiable q := by
  cases h : direct cap q with
  | none => exact Joint.solve_exact (by simpa [solve,h] using got)
  | some bit =>
    have same : bit = b := by simpa [solve,h] using got
    exact same ▸ direct_exact h

theorem solve_retains {cap : Nat} {q : Query} {b : Bool} (before : Joint.solve q = some b) :
    solve cap q = some b := by
  cases h : direct cap q with
  | none => simpa [solve,h] using before
  | some bit =>
    have same : bit = b := Bool.eq_iff_iff.mpr ((direct_exact h).trans (Joint.solve_exact before).symm)
    simp [solve,h,same]

def tryMask (p : Probe) : Option Bool := solve 2 (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (got : tryMask p = some b) :
    b = true ↔ HasMask p :=
  (solve_exact got).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  obtain ⟨q,v,b⟩ := p
  unfold prune
  split
  · rename_i test
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp test)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator
