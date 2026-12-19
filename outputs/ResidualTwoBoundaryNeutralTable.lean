import ResidualOneTerminalBatchNative
import ResidualFourLiteralCollapseBalancedTable

/-! Connectivity obstruction and local two-boundary extension certificates. -/
namespace CanonicalResidual.OneTerminalBatch.TwoBoundaryNeutral

open Cslib.Logic.PL AutarkyWidth
open CanonicalResidual.FourLiteralCollapse
open TwoTerminal (Names localRows outsideRows touches flood grow)

def edge (f : CNF Nat) (root u v : Nat) : Prop :=
  u ≠ root ∧ v ≠ root ∧ ∃ r ∈ f, (∃ b : Bool,(u,b) ∈ r) ∧ (∃ b : Bool,(v,b) ∈ r)

def connectedAway (f : CNF Nat) : Prop :=
  ∀ root ∈ f.distinctVars, ∀ u ∈ f.distinctVars, ∀ v ∈ f.distinctVars,
    u ≠ root → v ≠ root → Relation.ReflTransGen (edge f root) u v

private theorem follows {f : CNF Nat} {root x y : Nat} {inside : Names}
    (closed : TwoTerminal.Closed f (root,root) inside) (h : Relation.ReflTransGen (edge f root) x y)
    (start : x ∈ inside) : y ∈ inside := by
  induction h with
  | refl => exact start
  | tail _ next ih =>
    obtain ⟨_,off,r,hr,⟨ub,left⟩,⟨vb,right⟩⟩ := next
    have hit := TwoTerminal.mem_local.mpr ⟨hr,_,left,ih⟩
    exact (closed r hit _ right).resolve_right (fun eq => eq.elim off off)

private theorem flood_starts {f : CNF Nat} {root x : Nat} (used : x ∈ f.distinctVars) (k : Nat) :
    x ∈ flood k f (root,root) x := by
  have walk : ∀ n : Nat, ∀ found : Names, found ⊆ f.distinctVars → x ∈ found →
      x ∈ (grow f (root,root))^[n] found := by
    intro n
    induction n with
    | zero => exact fun _ _ hx => hx
    | succ n ih =>
      intro found active here
      rw [Function.iterate_succ_apply]
      exact ih _ (TwoTerminal.grow_active ..) (TwoTerminal.grow_keeps active here)
  exact walk k [x] (by simpa) List.mem_cons_self

private theorem seed_scope {ns : Names} {p : Nat × Nat} (used : p ∈ seeds ns) : p.1 ∈ ns ∧ p.2 ∈ ns := by
  obtain ⟨u,hu,there⟩ := List.mem_flatMap.mp used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp there
  exact ⟨hu,hv⟩

theorem connected_declines {cap : Nat} {f : CNF Nat} (large : cap+1 < f.numVars)
    (connected : connectedAway f) : selected cap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q used
  obtain ⟨found,checkTrue⟩ := List.mem_filter.mp used
  have layoutTrue := (Bool.and_eq_true_iff.mp checkTrue).1
  obtain ⟨away,limited,closed⟩ := (layout_iff ..).mp layoutTrue
  obtain ⟨⟨root,x⟩,seed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
  obtain ⟨rootOn,seedOn⟩ := seed_scope seed
  let inside := flood cap f (root,root) x
  have starts : x ∈ inside := flood_starts seedOn cap
  have xoff : x ≠ root := fun eq => away ((congrArg (fun v => v ∈ inside) eq).mp starts)
  have covers : f.distinctVars.toFinset.erase root ⊆ inside.toFinset := by
    intro v hv
    obtain ⟨voff,hv⟩ := Finset.mem_erase.mp hv
    have canGo := connected root rootOn x seedOn v (List.mem_toFinset.mp hv) xoff voff
    exact List.mem_toFinset.mpr (follows closed canGo starts)
  have counts := (Finset.card_le_card covers).trans (List.toFinset_card_le inside)
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr rootOn),
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] at counts
  change inside.length ≤ cap at limited
  omega

theorem connected_fixed {cap : Nat} {f : CNF Nat} (large : cap+1 < f.numVars)
    (connected : connectedAway f) : run cap f = f := by
  simp [run,connected_declines large connected,outsideRows,touches]

theorem pair_extends (left right : Bool) : BalancedTable.table.eval (fun v =>
    if v = 0 then left else if v = 7 then right else (v == 4) || (v == 8)) = true := by
  cases left <;> cases right <;> decide +kernel

def pairProfile (left right : Bool) (o : Option Nat) (v : Nat) : Bool :=
  if v = 0 then left else if v = 7 then right else o == some v

theorem pair_profiles_empty (left right : Bool) :
    (none :: (List.range 9).map some).all (fun o =>
      decide (greatestAutarky BalancedTable.table (pairProfile left right o) = ∅)) = true := by
  cases left <;> cases right <;> decide +kernel

theorem every_pair_incident : (List.range 9).all (fun u => (List.range 9).all (fun v =>
    BalancedTable.table.any (fun r => (r.any fun l => l.1 == u) && (r.any fun l => l.1 == v)))) = true := by
  decide +kernel

end CanonicalResidual.OneTerminalBatch.TwoBoundaryNeutral
