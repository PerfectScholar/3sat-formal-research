import ResidualSignedIncidenceProjectionNative
import ResidualSignedIncidenceProjectionSize

/-! Recompute signed owners after each exact projection until the surviving names stabilize. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel)

set_option maxHeartbeats 1050000

theorem compile_names {f : CNF Nat} {v : Nat} (seen : v ∈ (compile f).distinctVars) :
    v ∈ f.distinctVars ∧ v ∉ inside f := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
  have flat : (v,b) ∈ (compile f).flatten := List.mem_flatten.mpr ⟨r,hr,hl⟩
  have before := (rows_partition f).flatten.mem_iff.mp ((compile_literal_sublist f).subset flat)
  obtain ⟨s,hs,literal⟩ := List.mem_flatten.mp before
  exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,b,literal⟩),compile_exterior hr hl⟩

theorem compile_idle {f : CNF Nat} (empty : inside f = []) : compile f = f := by
  have noZones : discover (query f) = [] := by
    unfold discover fuel
    rw [active_query,empty]
    rfl
  have keep : Trim.header (query f) = f := by
    change outsideRows f (inside f) = f
    rw [empty]
    apply List.filter_eq_self.mpr
    intro r _
    have clear : touches [] r = false := Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨_,_,absurd⟩ := (touches_iff [] r).mp h
      exact List.not_mem_nil absurd)
    simpa only [Bool.not_eq_true'] using clear
  simp [compile,pieces,keep,noZones]

theorem compile_descends {f : CNF Nat} (live : inside f ≠ []) :
    (compile f).numVars < f.numVars := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ live
  have contained : (compile f).distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
    fun _ h => List.mem_toFinset.mpr (compile_names (List.mem_toFinset.mp h)).1
  have diff : (compile f).distinctVars.toFinset ≠ f.distinctVars.toFinset := by
    intro eq
    have orig : v ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hv).1
    have now : v ∈ (compile f).distinctVars := List.mem_toFinset.mp (eq.symm ▸ orig)
    exact (compile_names now).2 hv
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨contained,diff⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict

def rounds (fuel : Nat) (f : CNF Nat) : CNF Nat := (compile)^[fuel] f

theorem rounds_succ (n : Nat) (f : CNF Nat) : rounds (n+1) f = rounds n (compile f) :=
  Function.iterate_succ_apply _ _ _

theorem rounds_names {n : Nat} {f : CNF Nat} : (rounds n f).distinctVars ⊆ f.distinctVars := by
  induction n generalizing f with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [rounds_succ]
    exact fun _ h => (compile_names (ih h)).1

theorem idle_rounds {f : CNF Nat} (idle : inside f = []) (n : Nat) : rounds n f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds_succ,compile_idle idle,ih]

theorem rounds_stable (f : CNF Nat) (n : Nat) (enough : f.numVars ≤ n) : inside (rounds n f) = [] := by
  induction n generalizing f with
  | zero =>
    change inside f = []
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v h
    have atLeast := List.length_pos_of_mem (List.mem_filter.mp h).1
    rw [CNF.length_distinctVars] at atLeast
    omega
  | succ n ih =>
    by_cases empty : inside f = []
    · rw [idle_rounds empty]
      exact empty
    · rw [rounds_succ]
      have falling := compile_descends empty
      exact ih (compile f) (by omega)

theorem rounds_exact (n : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (rounds n f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∈ (rounds n f).distinctVars,b v = a v) ∧ f.eval b = true := by
  induction n generalizing f a with
  | zero =>
    change f.eval a = true ↔ _
    constructor
    · exact fun h => ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨b,agrees,model⟩
      exact (CNF.eval_congr (fun v hv => (agrees v (CNF.mem_distinctVars.mpr hv)).symm)).trans model
  | succ n ih =>
    rw [rounds_succ,ih]
    constructor
    · rintro ⟨m,same,ok⟩
      obtain ⟨b,agrees,valid⟩ := (compile_exact f m).mp ok
      exact ⟨b,fun v hv => (agrees v (compile_names (rounds_names hv)).2).trans (same v hv),valid⟩
    · rintro ⟨b,same,valid⟩
      exact ⟨b,same,(compile_exact f b).mpr ⟨b,fun _ _ => rfl,valid⟩⟩

def stabilize (f : CNF Nat) : CNF Nat := rounds f.numVars f

theorem stabilize_empty (f : CNF Nat) : inside (stabilize f) = [] :=
  rounds_stable f f.numVars le_rfl

theorem stabilize_fixed (f : CNF Nat) : stabilize (stabilize f) = stabilize f :=
  idle_rounds (stabilize_empty f) _

theorem stabilize_exact (f : CNF Nat) (a : Nat → Bool) :
    (stabilize f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∈ (stabilize f).distinctVars,b v = a v) ∧ f.eval b = true :=
  rounds_exact _ _ _

theorem stabilize_sat (f : CNF Nat) : (stabilize f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,seen⟩
    obtain ⟨b,_,solves⟩ := (stabilize_exact f a).mp seen
    exact ⟨b,solves⟩
  · rintro ⟨a,seen⟩
    exact ⟨a,(stabilize_exact f a).mpr ⟨a,fun _ _ => rfl,seen⟩⟩

theorem stabilize_poly : ComputableInPolyTime stabilize encCNF encCNF := by
  have count : ComputableInPolyTime CNF.numVars encCNF encUnary :=
    ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)).of_enc_eq
      (fun f => congrArg encUnary (CNF.length_distinctVars f).symm)
  exact (iterate_spec count id' compile_poly
    (fun (f : CNF Nat) _ g => (encCNF g).length ≤ (encCNF f).length)
    (fun _ => le_rfl) (fun _ _ g _ h => (compile_bits g).trans h)
    (size := fun f => (encCNF f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
