import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorSharedNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.LocalScope

open SignedSharing (Form Triple)
open IncidentEquality.Batch (lookup renameQuery)
open Shared (Layout layout scopes zeroWord)

set_option maxHeartbeats 1300000

def scope (ks : List Nat) (f : Form) : List Nat := ks.filter (Pivot.names f).contains

theorem scope_exact {ks : List Nat} {f : Form} {x : Nat} : x ∈ scope ks f ↔ x ∈ ks ∧ x ∈ Pivot.names f := by
  simp [scope,List.mem_filter]

theorem scope_unique {ks : List Nat} {f : Form} (unique : ks.Nodup) : (scope ks f).Nodup :=
  unique.filter _

theorem conditioned_scope {q : Query} {ks : List Nat} (unique : ks.Nodup)
    (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) (a : Nat → Bool) :
    conditioned q ks (ks.map a) = conditioned q (scope ks q.1) ((scope ks q.1).map a) := by
  let short := scope ks q.1
  apply Prod.ext
  · change q.1.map (Pivot.rename (lookup (labels q.2 ks (ks.map a)))) =
      q.1.map (Pivot.rename (lookup (labels q.2 short (short.map a))))
    apply List.map_congr_left
    intro r used
    have same (x : Nat) (occurs : x ∈ Pivot.rowNames r) :
        lookup (labels q.2 ks (ks.map a)) x = lookup (labels q.2 short (short.map a)) x := by
      have inForm : x ∈ Pivot.names q.1 := List.mem_flatMap.mpr ⟨r,used,occurs⟩
      have hit : x ∈ short ↔ x ∈ ks := scope_exact.trans ⟨And.left,fun h => ⟨h,inForm⟩⟩
      rw [lookup_model_word q.2 unique,lookup_model_word q.2 (scope_unique unique)]
      by_cases h : x ∈ ks
      · exact (ite_eq_left h).trans (ite_eq_left (show x ∈ scope ks q.1 from hit.mpr h)).symm
      · exact (ite_eq_right h).trans (ite_eq_right (show x ∉ scope ks q.1 from h ∘ hit.mp)).symm
    unfold Pivot.rename
    rw [same r.1 (by simp [Pivot.rowNames]),same r.2.1 (by simp [Pivot.rowNames]),
      same r.2.2 (by simp [Pivot.rowNames])]
  · have hi' : q.2.1 ∉ short := fun h => hi (scope_exact.mp h).1
    have lo' : q.2.2 ∉ short := fun h => lo (scope_exact.mp h).1
    exact (conditioned_pins hi lo _).trans (conditioned_pins hi' lo' _).symm

def pieces (p : Layout) : List Form := p.2.2.1 :: p.2.2.2

theorem piece_subset {q : Query} {ks : List Nat} {f : Form} (used : f ∈ pieces (layout q ks)) : f ⊆ q.1 := by
  rcases List.mem_cons.mp used with rfl | part
  · exact List.filter_sublist.subset
  · obtain ⟨region,_,rfl⟩ := List.mem_map.mp part
    exact List.filter_sublist.subset

private theorem pinned_ground {f : Form} {pins : Ports.Ends} (h : Pinned (Ports.ground f pins,pins)) :
    Ports.groundCheck f pins = true := by
  obtain ⟨a,model,yes,no⟩ := h
  apply (Ports.groundCheck_exact f pins).mpr
  intro r used
  have distinct : pins.1 ≠ pins.2 := by
    intro same
    rw [same,no] at yes
    contradiction
  have only := (List.mem_filter.mp used).2
  apply (Ports.row_congr (a := a) (b := Ports.portValue pins) ?_).mp (model r used)
  intro x hx
  rcases (Ports.isPort_exact ..).mp (List.all_eq_true.mp only x hx) with rfl | rfl
  · simpa [Ports.portValue] using yes
  · change a pins.2 = (pins.2 == pins.1)
    cases h : pins.2 == pins.1
    · exact no
    · exact (distinct (beq_iff_eq.mp h).symm).elim

theorem pieces_exact {q : Query} {ks : List Nat} (unique : ks.Nodup)
    (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) :
    Pinned q ↔ ∃ a : Nat → Bool, a q.2.1 = true ∧ a q.2.2 = false ∧
      ∀ f ∈ pieces (layout q ks), Pinned (conditioned (f,q.2) (scope ks f) ((scope ks f).map a)) := by
  constructor
  · rintro ⟨a,works,yes,no⟩
    refine ⟨a,yes,no,fun f keep => ?_⟩
    exact conditioned_model (fun r used => works r (piece_subset keep used)) yes no
  · rintro ⟨a,yes,no,all⟩
    let word := ks.map a
    let p := conditioned q ks word
    let ρ := lookup (labels q.2 ks word)
    have full : word.length = ks.length := List.length_map _
    have pins : p.2 = q.2 := conditioned_pins hi lo word
    have distinct : q.2.1 ≠ q.2.2 := by
      intro eq
      rw [eq,no] at yes
      contradiction
    have allGlobal (f : Form) (used : f ∈ pieces (layout q ks)) : Pinned (conditioned (f,q.2) ks word) :=
      (conditioned_scope (q := (f,q.2)) unique hi lo a).symm ▸ all f used
    have shape := renaming_shape q.2 unique full
    have groundModel : Pinned (Ports.ground p.1 p.2,p.2) := by
      let f := groundBefore q.2 ks q.1
      have model := allGlobal f List.mem_cons_self
      have eq : conditioned (f,q.2) ks word = (Ports.ground p.1 p.2,p.2) := by
        apply Prod.ext
        · change f.map (Pivot.rename ρ) = Ports.ground p.1 p.2
          rw [pins,show p.1 = q.1.map (Pivot.rename ρ) from rfl,ground_renaming_shared shape]
        · exact (conditioned_pins (q := (f,q.2)) hi lo word).trans pins.symm
      exact eq ▸ model
    have partsEq : Ports.parts p.1 p.2 = scopes q ks :=
      parts_conditioned_shared unique hi lo full (List.length_map _)
    have locals : ∀ region ∈ Ports.parts p.1 p.2, Pinned (Ports.body p.1 region,p.2) := by
      intro region used
      rw [partsEq] at used
      let f := Ports.body q.1 region
      have model := allGlobal f (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
      have eq : conditioned (f,q.2) ks word = (Ports.body p.1 region,p.2) := by
        apply Prod.ext
        · change f.map (Pivot.rename ρ) = Ports.body p.1 region
          rw [show p.1 = q.1.map (Pivot.rename ρ) from rfl,
            body_renaming_shared shape _ (fun _ here => Shared.scopes_retained unique hi lo used here)]
        · exact (conditioned_pins (q := (f,q.2)) hi lo word).trans pins.symm
      exact eq ▸ model
    apply conditioned_sound (q := q) (ks := ks) (word := word)
    exact (Ports.components_exact p).mpr ⟨by simpa [pins] using distinct,pinned_ground groundModel,locals⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.LocalScope
