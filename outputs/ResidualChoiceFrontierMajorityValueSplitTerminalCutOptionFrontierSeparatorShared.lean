import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGeometry
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Shared

open SignedSharing (Form Triple)
open IncidentEquality.Batch (lookup)

set_option maxHeartbeats 1400000

def zeroWord (ks : List Nat) : List Bool := ks.map fun _ => false

def scopes (q : Query) (ks : List Nat) : List (List Nat) :=
  let reference := conditioned q ks (zeroWord ks)
  Ports.parts reference.1 reference.2

abbrev Layout := Ports.Ends × (List Nat × (Form × List Form))

/-- Detect and extract all blocks once, using one reference choice of port values. -/
def layout (q : Query) (ks : List Nat) : Layout :=
  (q.2,ks,groundBefore q.2 ks q.1,(scopes q ks).map (Ports.body q.1))

def groundResult (p : Layout) (word : List Bool) : Bool :=
  (conditioned (p.2.2.1,p.1) p.2.1 word).1.all fun r => Ports.rowEval r (Ports.portValue p.1)

def reports (cap : Nat) (p : Layout) (word : List Bool) : List (Option Bool) :=
  p.2.2.2.map fun f => Dominance.solve cap (conditioned (f,p.1) p.2.1 word)

def branch (cap : Nat) (p : Layout) (word : List Bool) : Option Bool :=
  if p.1.1 == p.1.2 || !groundResult p word then some false else Ports.report (reports cap p word)

def scan (cap width : Nat) (p : Layout) : Option Bool :=
  either ((casesAt width p.2.1).map (branch cap p))

def limited (cap width : Nat) (q : Query) (ks : List Nat) : Option Bool :=
  if ks.length ≤ width then scan cap width (layout q ks) else none

def solve (cap width : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  limited cap width q (boundaryNames q candidates)

theorem scopes_retained {q : Query} {ks : List Nat} (unique : ks.Nodup)
    (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) {region : List Nat} (used : region ∈ scopes q ks)
    {x : Nat} (here : x ∈ region) : retained q.2 ks x = true := by
  let u := zeroWord ks
  let p := conditioned q ks u
  have full : u.length = ks.length := List.length_map _
  have pins : p.2 = q.2 := conditioned_pins hi lo u
  have seen : x ∈ Ports.interiorNames p.1 p.2 :=
    Ports.mem_interiorNames.mpr (Ports.parts_interior used here)
  rw [pins,show p.1 = q.1.map (Pivot.rename (lookup (labels q.2 ks u))) from rfl,
    interior_names_shared (renaming_shape q.2 unique full)] at seen
  exact (List.mem_filter.mp seen).2

theorem branch_eq (cap : Nat) {q : Query} {ks : List Nat} {w : List Bool}
    (unique : ks.Nodup) (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) (full : w.length = ks.length) :
    branch cap (layout q ks) w = Components.solve cap (conditioned q ks w) := by
  let p := conditioned q ks w
  let ρ := lookup (labels q.2 ks w)
  have pins : p.2 = q.2 := conditioned_pins hi lo w
  have shape := renaming_shape q.2 unique full
  have exactScopes : Ports.parts p.1 p.2 = scopes q ks :=
    parts_conditioned_shared unique hi lo full (List.length_map _)
  have ground : groundResult (layout q ks) w = Ports.groundCheck p.1 p.2 := by
    unfold groundResult Ports.groundCheck
    change ((groundBefore q.2 ks q.1).map (Pivot.rename ρ)).all
      (fun r => Ports.rowEval r (Ports.portValue q.2)) =
      (Ports.ground p.1 p.2).all (fun r => Ports.rowEval r (Ports.portValue p.2))
    rw [pins,show p.1 = q.1.map (Pivot.rename ρ) from rfl,ground_renaming_shared shape]
  have all : reports cap (layout q ks) w = Components.reports (Dominance.solve cap) p := by
    unfold reports Components.reports
    change ((scopes q ks).map (Ports.body q.1)).map (fun f => Dominance.solve cap (conditioned (f,q.2) ks w)) =
      (Ports.parts p.1 p.2).map (fun region => Dominance.solve cap (Ports.body p.1 region,p.2))
    rw [List.map_map,exactScopes]
    apply List.map_congr_left
    intro region used
    apply congrArg (Dominance.solve cap)
    apply Prod.ext
    · have retainedIn : ∀ x ∈ region, retained q.2 ks x = true :=
        fun _ here => scopes_retained unique hi lo used here
      change (Ports.body q.1 region).map (Pivot.rename ρ) = Ports.body p.1 region
      rw [show p.1 = q.1.map (Pivot.rename ρ) from rfl,body_renaming_shared shape _ retainedIn]
    · exact (conditioned_pins (q := (Ports.body q.1 region,q.2)) hi lo w).trans pins.symm
  unfold branch Components.solve Components.factor
  change (if q.2.1 == q.2.2 || !groundResult (layout q ks) w then some false
    else Ports.report (reports cap (layout q ks) w)) =
    (if p.2.1 == p.2.2 || !Ports.groundCheck p.1 p.2 then some false
    else Ports.report (Components.reports (Dominance.solve cap) p))
  rw [ground,all,pins]

theorem solve_eq (cap width : Nat) (q : Query) (candidates : List Nat) :
    solve cap width q candidates = Separator.solve cap width q candidates := by
  let ks := boundaryNames q candidates
  have unique : ks.Nodup := List.nodup_dedup _
  have hi : q.2.1 ∉ ks := fun h => (boundaryNames_exact.mp h).2.1 rfl
  have lo : q.2.2 ∉ ks := fun h => (boundaryNames_exact.mp h).2.2 rfl
  change (if ks.length ≤ width then scan cap width (layout q ks) else none) =
    (if ks.length ≤ width then either (localResults cap width q ks) else none)
  by_cases fits : ks.length ≤ width
  · have casesEq : (casesAt width ks).map (branch cap (layout q ks)) = localResults cap width q ks := by
      apply List.map_congr_left
      intro word used
      rw [casesAt_exact fits,words_exact] at used
      exact branch_eq cap unique hi lo used
    simp only [fits,ite_true]
    exact congrArg either casesEq
  · simp only [fits,ite_false]

theorem solve_sound {cap width : Nat} {q : Query} {candidates : List Nat} {b : Bool}
    (hit : solve cap width q candidates = some b) :
    b = true ↔ Pinned q :=
  Separator.solve_sound ((solve_eq cap width q candidates).symm.trans hit)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Shared
