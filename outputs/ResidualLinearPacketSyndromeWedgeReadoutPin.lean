import ResidualLinearPacketSyndromeWedgeBinaryReadoutWidth

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.SignedAffineStamps (certificate stamp)

set_option maxHeartbeats 2900000
set_option maxRecDepth 14000

def remaining (v : Nat) (e : Eqn) : List Nat := e.vars.filter (· != v)

def removedBits (v : Nat) (b : Bool) (e : Eqn) : List Bool :=
  e.vars.map (fun w => w == v && b)

def strip (v : Nat) (b : Bool) (e : Eqn) : Eqn :=
  ⟨remaining v e,e.rhs + (removedBits v b e).sum⟩

private theorem split_sum (u : Nat) (b : Bool) (a : Nat → Bool) (pinned : a u = b) (vs : List Nat) :
    (vs.map a).sum = ((vs.filter (· != u)).map a).sum + (vs.map fun w => w == u && b).sum := by
  induction vs with
  | nil => simp
  | cons w ws ih =>
    by_cases same : w = u
    · subst w
      simp [pinned,ih]
      ac_rfl
    · simp [same,beq_eq_false_iff_ne.mpr same,ih,add_assoc]
      rfl

theorem strip_exact (v : Nat) (b : Bool) (e : Eqn) (a : Nat → Bool) (pinned : a v = b) :
    (strip v b e).Holds a ↔ e.Holds a := by
  unfold AffineEquation.Holds strip remaining removedBits
  dsimp only
  have rearrange (x y r : Bool) : x = r + y ↔ x + y = r := by
    cases x <;> cases y <;> cases r <;> decide
  exact (rearrange _ _ _).trans (by rw [← split_sum v b a pinned])

def Safe (F : Equations) (v : Nat) : Prop := ∀ e ∈ F, (remaining v e).length ≤ 2

def ready (p : Equations × Nat) : Bool := p.1.all (fun e => decide ((remaining p.2 e).length ≤ 2))

theorem ready_exact (F : Equations) (v : Nat) : ready (F,v) = true ↔ Safe F v := by
  simp [ready,Safe,List.all_eq_true]

theorem reduced_wide_nodup {F : Equations} {e : Eqn} (used : e ∈ Readout.board F)
    (wide : 2 < e.vars.length) : e.vars.Nodup := by
  classical
  by_cases live : XORSAT.Satisfiable F
  · have source := used
    rw [Readout.board_rows live] at source
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp source
    let ns := XORSAT.labels F
    let st := stamp (certificate F).1 ns v
    let ds := Readout.support ns st.2.coeffs
    change 2 < (v::ds).length at wide
    have many : 1 < ds.length := by simp only [List.length_cons] at wide; omega
    have unique : ds.Nodup := (XORSAT.nodup_labels F).sublist (Readout.support_sublist _ _)
    apply List.nodup_cons.mpr
    refine ⟨fun present => ?_,unique⟩
    have other : ∃ w ∈ ds, w ≠ v := by
      cases h : ds with
      | nil => simp [h] at many
      | cons x tail =>
        by_cases same : x = v
        · have no : x ∉ tail := (List.nodup_cons.mp (h ▸ unique)).1
          cases tail with
          | nil => simp [h] at many
          | cons y rest =>
            exact ⟨y,by simp,fun id => no (by simp [id,same])⟩
        · exact ⟨x,by simp,same⟩
    obtain ⟨w,hw,ne⟩ := other
    obtain ⟨a,ha,zeroRead⟩ := Readout.support_assign F live v (fun _ => false)
    obtain ⟨b,hb,oneRead⟩ := Readout.support_assign F live v (fun y => y == w)
    have law (a : Nat → Bool) (ha : F.Holds a) : a v + (ds.map a).sum = st.2.rhs :=
      (Readout.board_exact F a).mpr ha _ used
    have zero : (ds.map a).sum = false := by
      rw [List.map_congr_left (g := fun _ => false) (fun x hx => zeroRead x hx),Readout.sum_zero]
    have one : (ds.map b).sum = true := by
      rw [List.map_congr_left (g := fun x => x == w) (fun x hx => oneRead x hx)]
      exact Readout.sum_single ds unique hw
    have bv : b v = false :=
      (oneRead v present).trans (beq_eq_false_iff_ne.mpr ne.symm)
    have rhs0 := law a ha
    have rhs1 := law b hb
    rw [zeroRead v present,zero] at rhs0
    rw [bv,one] at rhs1
    exact Bool.false_ne_true (rhs0.trans rhs1.symm)
  · have dead : (CanonicalResidual.SignedAffineStamps.analyze F).1 ≠ true :=
      fun h => live ((CanonicalResidual.SignedAffineStamps.analyze_live F).mp h)
    have rows : Readout.board F = [⟨[],true⟩] := by simp [Readout.board,dead]
    rw [rows,List.mem_singleton] at used
    subst e
    simp at wide

def firstWide (F : Equations) : Option Eqn := F.find? (fun e => 2 < e.vars.length)

def candidates (F : Equations) : List Nat :=
  ((firstWide F).map (fun e => if e.vars.length ≤ 3 then e.vars else [])).getD []

theorem candidates_length (F : Equations) : (candidates F).length ≤ 3 := by
  unfold candidates
  cases h : firstWide F with
  | none => simp
  | some e =>
    change (if e.vars.length ≤ 3 then e.vars else []).length ≤ 3
    split <;> simp_all

def choose (F : Equations) : Option Nat := (candidates F).find? (fun v => ready (F,v))

theorem choose_sound {F : Equations} {v : Nat} (seen : choose F = some v) : Safe F v :=
  (ready_exact F v).mp (List.find?_some (p := fun w => ready (F,w)) seen)

private theorem belongs_to_wide {e : Eqn} {v : Nat} (wide : 2 < e.vars.length)
    (narrow : (remaining v e).length ≤ 2) : v ∈ e.vars := by
  by_contra clear
  have equal : remaining v e = e.vars := List.filter_eq_self.mpr (fun w hw => by
    simp [show w ≠ v from fun same => clear (same ▸ hw)])
  rw [equal] at narrow
  omega

theorem choose_complete {F : Equations}
    (simple : ∀ e ∈ F, 2 < e.vars.length → e.vars.Nodup) (wide : ¬ AffineWidthTwo.Narrow F) :
    (choose F).isSome = true ↔ ∃ v, Safe F v := by
  constructor
  · cases selected : choose F with
    | none => simp
    | some v => exact fun _ => ⟨v,choose_sound selected⟩
  · rintro ⟨v,safe⟩
    have seen : firstWide F ≠ none := by
      intro absent
      apply wide
      intro e he
      have off := List.find?_eq_none.mp absent e he
      simpa using off
    cases hf : firstWide F with
    | none => contradiction
    | some e =>
      have w : 2 < e.vars.length :=
        of_decide_eq_true (List.find?_some (p := fun r : Eqn => decide (2 < r.vars.length)) hf)
      have he : e ∈ F := List.mem_of_find?_eq_some hf
      have hit := belongs_to_wide w (safe e he)
      have size := safe e he
      have compatible : remaining v e = e.vars.erase v :=
        ((simple e he w).erase_eq_filter v).symm
      rw [compatible,List.length_erase_of_mem hit] at size
      have three : e.vars.length ≤ 3 := by omega
      have candidate : v ∈ candidates F := by simp [candidates,hf,three,hit]
      cases h : choose F with
      | none => exact False.elim ((List.find?_eq_none.mp h v candidate) ((ready_exact _ _).mpr safe))
      | some a => rfl

theorem packet_choose_complete {q p : AffineClauseVolume.Query} (hp : p ∈ Joint.packets q)
    (wide : ¬ AffineWidthTwo.Narrow p.1) :
    (choose p.1).isSome = true ↔ ∃ v, Safe p.1 v :=
  choose_complete (fun _ he h => reduced_wide_nodup (BinaryReadout.packet_affine_subboard hp he) h) wide

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin
