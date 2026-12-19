import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContext
import ResidualScopeAffineBoard
import ResidualSharedXORPropagation
import ResidualAffineRelativeBasisSolver

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open SameScopeTrim (value)
open ScopeAffineSamples (visible board AffineReads affineReads_congr affine_induction row_affine xorTriple)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1700000

abbrev ScopeTable := SameScopeTrim.Table

def stamp (ports : Names) (a : Nat → Bool) : Pins := ports.map fun v => (v,a v)

def encodeTable (ports : Names) (positive : Phases) : ScopeTable := (ports,positive.map (List.map Prod.snd))

def pinVisible (pins : Pins) : XORSAT.System :=
  PhaseJoin.SharedXORFactors.Propagation.pins (pins.map fun l => (visible l.1,l.2))

def viable (system : XORSAT.System) (pins : Pins) : Bool := XORSAT.solve (pinVisible pins ++ system)

def check (ports : Names) (phases positive : Phases) : Option ScopeTable :=
  let t := encodeTable ports positive
  let system := board [t]
  let negative := phases.filter fun p => !positive.contains p
  if negative.all (fun p => !viable system p) then some t else none

def Projects (ports : Names) (system : XORSAT.System) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool, system.Holds w ∧ ∀ v ∈ ports, w (visible v) = a v

abbrev WellFormed (ports : Names) (phases : Phases) : Prop :=
  ∀ p ∈ phases, ∃ a : Nat → Bool, p = stamp ports a

def Represents (ports : Names) (phases positive : Phases) (system : XORSAT.System) : Prop :=
  ∀ a, stamp ports a ∈ phases → (Projects ports system a ↔ stamp ports a ∈ positive)

theorem stamp_value {ports : Names} {a : Nat → Bool} {v : Nat} (live : v ∈ ports) :
    value ports (ports.map a) v = a v := by
  simp only [value,List.getElem?_map,List.getElem?_idxOf live,Option.map_some,Option.getD_some]

theorem pin_exact (p : Pins) (a : Nat → Bool) :
    (pinVisible p).Holds a ↔ ∀ l ∈ p, a (visible l.1) = l.2 := by
  simp only [pinVisible,PhaseJoin.SharedXORFactors.Propagation.pins_exact,
    List.forall_mem_map,Literal.eval_eq_true_iff]

theorem viable_exact (ports : Names) (system : XORSAT.System) (a : Nat → Bool) :
    viable system (stamp ports a) = true ↔ Projects ports system a := by
  rw [viable,XORSAT.solve_eq_true_iff]
  apply exists_congr fun w => ?_
  rw [holds_append,pin_exact]
  simp only [stamp,List.forall_mem_map,and_comm]

theorem projects_board (t : ScopeTable) (a : Nat → Bool) : Projects t.1 (board [t]) a ↔ AffineReads t a := by
  constructor
  · rintro ⟨w,model,agrees⟩
    have all := (ScopeAffineSamples.board_exact [t] (w ∘ visible)).mp ⟨w,model,fun _ => rfl⟩
    exact (affineReads_congr agrees).mp (all t List.mem_cons_self)
  · intro h
    have all : ∀ u ∈ [t], AffineReads u a := by
      intro u hu
      simp only [List.mem_singleton] at hu
      exact hu.symm ▸ h
    obtain ⟨w,hw,agrees⟩ := (ScopeAffineSamples.board_exact [t] a).mpr all
    exact ⟨w,hw,fun v _ => agrees v⟩

theorem represented_row {ports : Names} {positive : Phases} {a : Nat → Bool}
    (known : stamp ports a ∈ positive) : AffineReads (encodeTable ports positive) a := by
  have word : ports.map a ∈ (encodeTable ports positive).2 := by
    simpa only [encodeTable,stamp,List.map_map,Function.comp_def] using
      List.mem_map_of_mem (f := List.map Prod.snd) known
  exact (affineReads_congr (fun v hv => stamp_value hv)).mp (row_affine word)

theorem check_data {ports : Names} {phases positive : Phases} {t : ScopeTable}
    (found : check ports phases positive = some t) :
    t = encodeTable ports positive ∧
      (phases.filter fun p => !positive.contains p).all (fun p => !viable (board [t]) p) = true := by
  simp only [check] at found
  split at found
  · obtain rfl := Option.some.inj found
    exact ⟨rfl,by assumption⟩
  · contradiction

theorem check_exact {ports : Names} {phases positive : Phases} {t : ScopeTable}
    (found : check ports phases positive = some t) {a : Nat → Bool} (present : stamp ports a ∈ phases) :
    AffineReads t a ↔ stamp ports a ∈ positive := by
  obtain ⟨rfl,discard⟩ := check_data found
  refine ⟨fun h => ?_,represented_row⟩
  by_contra no
  have seen : stamp ports a ∈ phases.filter (fun p => !positive.contains p) :=
    List.mem_filter.mpr ⟨present,by simp [no]⟩
  have rejected := List.all_eq_true.mp discard _ seen
  have yes := (viable_exact ports _ a).mpr ((projects_board (encodeTable ports positive) a).mpr h)
  rw [yes] at rejected
  contradiction

theorem projects_congr {ports : Names} {system : XORSAT.System} {a b : Nat → Bool}
    (same : ∀ v ∈ ports, a v = b v) : Projects ports system a ↔ Projects ports system b := by
  constructor <;> rintro ⟨w,model,values⟩
  · exact ⟨w,model,fun v hv => (values v hv).trans (same v hv)⟩
  · exact ⟨w,model,fun v hv => (values v hv).trans (same v hv).symm⟩

theorem projects_triple (ports : Names) (system : XORSAT.System) {a b c : Nat → Bool}
    (ha : Projects ports system a) (hb : Projects ports system b) (hc : Projects ports system c) :
    Projects ports system (xorTriple a b c) := by
  obtain ⟨x,hx,ax⟩ := ha
  obtain ⟨y,hy,by'⟩ := hb
  obtain ⟨z,hz,cz⟩ := hc
  refine ⟨xorTriple x y z,?_,fun v hv => by simp [xorTriple,ax v hv,by' v hv,cz v hv]⟩
  intro e he
  have holds := (isPolymorphism_parity_iff.mp e.isPolymorphism_parity) x (hx e he) y (hy e he) z (hz e he)
  have eq : xorTriple x y z = x + y + z := by funext v; simp [xorTriple,Bool.add_eq_xor]
  exact eq.symm ▸ holds

theorem check_iff_representable {ports : Names} {phases positive : Phases}
    (shaped : WellFormed ports phases) (included : positive ⊆ phases) :
    (check ports phases positive).isSome = true ↔ ∃ system, Represents ports phases positive system := by
  constructor
  · intro yes
    obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨rfl,_⟩ := check_data found
    exact ⟨board [encodeTable ports positive],fun a ha =>
      (projects_board (encodeTable ports positive) a).trans (check_exact found ha)⟩
  · rintro ⟨system,exactly⟩
    let t := encodeTable ports positive
    have extend {a : Nat → Bool} (h : AffineReads t a) : Projects ports system a := by
      refine affine_induction h (fun _ _ _ => projects_triple ports system) (fun b same =>
        (projects_congr same).mp) ?_
      intro word hw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      obtain ⟨w,rfl⟩ := shaped p (included hp)
      have model := (exactly w (included hp)).mpr hp
      apply (projects_congr (a := w) (fun v hv => ?_)).mp model
      simpa only [t,encodeTable,stamp,List.map_map,Function.comp_def] using (stamp_value (a := w) hv).symm
    have all : (phases.filter fun p => !positive.contains p).all (fun p => !viable (board [t]) p) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      obtain ⟨seen,no⟩ := List.mem_filter.mp hp
      obtain ⟨a,rfl⟩ := shaped p seen
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro yes
      have span := (projects_board t a).mp ((viable_exact ports _ a).mp yes)
      have kept := (exactly a seen).mp (extend span)
      simp [kept] at no
    simp only [check,show (phases.filter fun p => !positive.contains p).all
      (fun p => !viable (board [encodeTable ports positive]) p) = true from all,ite_true,Option.isSome_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
