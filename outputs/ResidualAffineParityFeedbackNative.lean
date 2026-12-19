import ResidualAffineParityFeedback
import ResidualAffineParityBoardProjectionNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (Eqn Equations encEqn)
open TwoTerminal (localRows outsideRows localRows_poly outsideRows_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev V := encList encNat
private abbrev M := encPair G C
private abbrev Y := encPair V G
private abbrev J := encOption Y
private abbrev O := encOption encBool
private abbrev T := encPair M encBool

set_option maxHeartbeats 1300000

private theorem offer_poly : ComputableInPolyTime (fun p : State × Support => offer p.1 p.2)
    (encPair M V) J := by
  let input := encPair M V
  let old := fst M V
  let ns := snd M V
  let empty := (listIsEmpty' R).comp (localRows_poly.comp (old.snd'.prod ns))
  have result : ComputableInPolyTime (fun p : State × Support =>
      (BoardProjection.packet p.1 p.2).map (p.2,·)) input J :=
    optionMapWithInput (f := fun (p : State × Support) reply => (p.2,reply)) BoardProjection.packet_poly
      ((fst input G).snd'.prod (snd input G))
  exact (empty.ite (const (encOut := J) none) result).of_enc_eq (fun _ => rfl)

theorem select_poly : ComputableInPolyTime select M J :=
  findSome_poly (offer := offer) (regions_poly.comp (snd G C)) offer_poly

private theorem apply_move_poly : ComputableInPolyTime (fun p : State × Move => applyMove p.1 p.2)
    (encPair M Y) M := by
  let old := fst M Y
  let move := snd M Y
  exact (listAppend' old.fst' move.snd').prod (outsideRows_poly.comp (old.snd'.prod move.fst'))

theorem step_poly : ComputableInPolyTime step M M := by
  exact (optionElimWithInput (body := applyMove) select_poly id' apply_move_poly).of_enc_eq
    (fun s => by cases h : select s <;> simp [step,h])

private def growth (original : State) : Nat := 8 * (M original).length + 10

private theorem vars_length {original : State} {e : Eqn}
    (within : e.vars = [] ∨ ∃ r ∈ original.1, e.vars.Sublist r.vars) :
    (V e.vars).length ≤ (M original).length := by
  rcases within with empty | ⟨r,used,sub⟩
  · rw [empty,encList_nil]
    exact Nat.zero_le _
  · calc
      _ ≤ (V r.vars).length := length_encList_sublist encNat sub
      _ ≤ (E r).length := by
        rw [encAffineEquation_apply]
        exact length_le_encPair_left V encBool (r.vars,r.rhs)
      _ ≤ (G original.1).length := length_le_encList_of_mem E used
      _ ≤ (M original).length := length_le_encPair_left G C original

private theorem step_bits {original s : State} (within : SupportsFrom original.1 s.1) :
    (M (step s)).length ≤ (M s).length + growth original := by
  cases found : select s with
  | none =>
    simp only [step,found,Option.elim_none]
    exact Nat.le_add_right _ _
  | some m =>
    obtain ⟨ns,reply⟩ := m
    obtain ⟨count,small⟩ := packet_shape (select_exact found).2.2
    have bound (e : Eqn) (used : e ∈ reply) : (E e).length ≤ 2 * (M original).length + 2 := by
      have names : ((encList encNat) e.vars).length ≤ (M original).length :=
        vars_length ((supports_trans within small) e used)
      rw [encAffineEquation_apply,length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have extra : (G reply).length ≤ 4 * (M original).length + 5 := by
      change ((encList E) reply).length ≤ _
      exact ((length_encList_le E reply bound).trans (Nat.mul_le_mul_right _ count)).trans (by omega)
    have outside : (C (outsideRows s.2 ns)).length ≤ (C s.2).length :=
      length_encList_sublist R List.filter_sublist
    rw [step,found,Option.elim_some]
    change (encPair G C (s.1 ++ reply,outsideRows s.2 ns)).length ≤ _
    have add : (G (s.1 ++ reply)).length = (G s.1).length + (G reply).length := by
      change ((encList E) (s.1 ++ reply)).length = ((encList E) s.1).length + ((encList E) reply).length
      rw [encList_append,List.length_append]
    rw [length_encPair,length_encPair]
    simp only [add]
    unfold growth
    omega

theorem tick_poly : ComputableInPolyTime tick T T := by
  let notFound := (id' (encIn := M)).prod (const (encOut := encBool) true)
  let advance := apply_move_poly.prod (const (encOut := encBool) false)
  let choose := optionElimWithInput (body := fun s m => (applyMove s m,false))
    select_poly notFound advance
  exact ((snd M encBool).ite id' (choose.comp (fst M encBool))).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close M M := by
  let budget := (length_list R).comp (snd G C)
  let start : ComputableInPolyTime (fun s : State => (s,false)) M T :=
    id'.prod (const (encOut := encBool) false)
  have grows : PolyBounded (fun s : State => (M s).length) growth :=
    ((PolyBounded.const 8).mul .self).add (.const 10)
  have hsize : PolyBounded (fun s : State => (M s).length)
      (fun s => 2 * ((M s).length + s.2.length * growth s) + 2) :=
    ((PolyBounded.const 2).mul (PolyBounded.self.add (budget.polyBounded.mul grows))).add (.const 2)
  have compiled : ComputableInPolyTime (fun s : State => tick^[s.2.length] (s,false)) M T :=
    (iterate_spec budget start tick_poly
      (fun original i p => (p.2 = true → step p.1 = p.1) ∧ SupportsFrom original.1 p.1.1 ∧
        (M p.1).length ≤ (M original).length + i * growth original)
      (fun s => ⟨by simp,supports_refl s.1,by simp⟩)
      (fun _ i p _ inv => by
        obtain ⟨same,frozen⟩ := tick_refines p inv.1
        refine ⟨frozen,?_⟩
        rw [same]
        exact ⟨supports_trans inv.2.1 (step_supports p.1),by
          simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
            (step_bits inv.2.1).trans (Nat.add_le_add_right inv.2.2 _)⟩)
      hsize
      (fun original i p hi inv => by
        change i ≤ original.2.length at hi
        have bounded := inv.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        change (encPair M encBool p).length ≤ _
        rw [length_encPair]
        simp only [encBool_apply,List.length_singleton]
        omega)).1
  exact (fst M encBool).comp compiled

theorem answer_poly : ComputableInPolyTime answer M O := by
  let clauses := snd G C
  let blocked := contains clauses (const (encOut := R) [])
  let inconsistent := bool_not.comp (XORSAT.computableInPolyTime_solve.comp (fst G C))
  let empty := (listIsEmpty' R).comp clauses
  exact ((bool_or' blocked inconsistent).ite (const (some false))
    (empty.ite (const (some true)) (const none))).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt M O :=
  answer_poly.comp (close_poly.comp BatchRepair.expose_poly)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback
