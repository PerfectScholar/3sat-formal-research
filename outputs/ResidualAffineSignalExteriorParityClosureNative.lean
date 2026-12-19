import ResidualAffineSignalExteriorParityClosure
import ResidualAffineSignalExteriorParityCutNative
import ResidualJointParityComponentsNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Closure

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names mem_local mem_outside)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (scaffold scaffold_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel (retire)

set_option maxRecDepth 7200
set_option maxHeartbeats 3200000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Q := encPair M B
private abbrev O := encOption B

theorem live_poly : ComputableInPolyTime live M encUnary :=
  (length_list N).comp (SAT.computableInPolyTime_distinctVars.comp scaffold_poly)

theorem tick_poly (k : Nat) : ComputableInPolyTime (tick k) Q Q := by
  let query := (advance_poly k).comp (fst M B)
  let exhausted := (fst M B).prod (const (encOut := B) true)
  let reduced := (snd Q M).prod (const (encOut := B) false)
  let step := optionElimWithInput (body := fun (_ : Run) t => (t,false)) query exhausted reduced
  exact ((snd M B).ite id' step).of_enc_eq (fun q => rfl)

private theorem name_length {s : State} {v : Nat} (used : v ∈ (scaffold s).vars) :
    (N v).length ≤ (M s).length := by
  rcases scaffold_mem.mp used with base | ⟨e,found,near⟩
  · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp base
    calc
      _ ≤ (L (v,b)).length := length_le_encPair_left N B (v,b)
      _ ≤ (R r).length := length_le_encList_of_mem L lit
      _ ≤ (C s.2).length := length_le_encList_of_mem R hr
      _ ≤ (M s).length := length_le_encPair_right G C s
  · calc
      _ ≤ (V e.vars).length := length_le_encList_of_mem N near
      _ ≤ (E e).length := by
        rw [encAffineEquation_apply]
        change _ ≤ (encPair V B (e.vars,e.rhs)).length
        exact length_le_encPair_left V B (e.vars,e.rhs)
      _ ≤ (G s.1).length := length_le_encList_of_mem E found
      _ ≤ (M s).length := length_le_encPair_left G C s

def growth (s : State) : Nat :=
  40 * ((live s + 3) * (2 * (M s).length + 1)) + 80 * (M s).length + 155

theorem advance_growth {k : Nat} {original s t : State} (scope : (scaffold s).vars ⊆ (scaffold original).vars)
    (completed : advance k s = some t) : (M t).length ≤ (M s).length + growth original := by
  have source : (scaffold t).vars ⊆ (scaffold original).vars := fun _ used => scope (advance_scope completed used)
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp completed
  obtain ⟨thin,b,_,g,rfl,_,hit⟩ := select_data selected
  obtain ⟨shape,count⟩ := inspect_shape (fun r hr => thin r (mem_outside.mp hr).1) hit
  let a := (M original).length
  let w := live original + 3
  have portCount : (ports s b).length ≤ live original := by
    have distinct : (ports s b).Nodup := (CNF.nodup_distinctVars _).filter _
    apply distinct.length_le_of_subset
    intro v used
    obtain ⟨p,_⟩ := ports_exact.mp used
    obtain ⟨r,hr,sign,near⟩ := CNF.mem_vars.mp p
    exact CNF.mem_distinctVars.mpr (scope (scaffold_mem.mpr (.inl
      (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,sign,near⟩))))
  have equationCost (e : AffineEquation Nat) (used : e ∈ g.1) : (E e).length ≤ 2 * (w * (2 * a + 1)) + 2 := by
    have width := (inspect_affine_width hit e used).trans (max_le (portCount.trans (by omega)) (by omega) :
      max (ports s b).length 3 ≤ w)
    have name (v : Nat) (near : v ∈ e.vars) : (N v).length ≤ a :=
      name_length (source (scaffold_mem.mpr (.inr ⟨e,List.mem_append_right _ used,near⟩)))
    have listCost := (length_encList_le N e.vars name).trans (Nat.mul_le_mul_right _ width)
    rw [encAffineEquation_apply,length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  have clauseCost (r : Clause Nat) (used : r ∈ g.2) : (R r).length ≤ 8 * a + 10 := by
    have litCost (l : Literal Nat) (near : l ∈ r) : (L l).length ≤ 2 * a + 2 := by
      have name := name_length (source (scaffold_mem.mpr (.inl
        (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ used,l.2,near⟩))))
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      change (N l.1).length ≤ a at name
      omega
    have cost := (length_encList_le L r litCost).trans (Nat.mul_le_mul_right _ (shape.2 r used).1)
    change ((encList L) r).length ≤ _
    omega
  have eqCount : g.1.length ≤ 5 := by omega
  have clCount : g.2.length ≤ 5 := by omega
  have newEq : (G g.1).length ≤ 20 * (w * (2 * a + 1)) + 25 := by
    have cost := (length_encList_le E g.1 equationCost).trans (Nat.mul_le_mul_right _ eqCount)
    exact cost.trans (by omega)
  have newCl : (C g.2).length ≤ 80 * a + 105 := by
    have cost := (length_encList_le R g.2 clauseCost).trans (Nat.mul_le_mul_right _ clCount)
    exact cost.trans (by omega)
  have oldEq : (G (retire s b).1).length ≤ (G s.1).length := length_encList_sublist E List.filter_sublist
  have oldCl : (C (retire s b).2).length ≤ (C s.2).length := length_encList_sublist R List.filter_sublist
  have eqAppend : (G ((retire s b).1 ++ g.1)).length = (G (retire s b).1).length + (G g.1).length := by
    change ((encList E) ((retire s b).1 ++ g.1)).length = _
    rw [encList_append,List.length_append]
    rfl
  have clAppend : (C ((retire s b).2 ++ g.2)).length = (C (retire s b).2).length + (C g.2).length := by
    change ((encList R) ((retire s b).2 ++ g.2)).length = _
    rw [encList_append,List.length_append]
    rfl
  change (encPair G C ((retire s b).1 ++ g.1,(retire s b).2 ++ g.2)).length ≤ (M s).length + growth original
  rw [length_encPair,length_encPair]
  simp only [eqAppend,clAppend]
  change _ ≤ _ + (40 * (w * (2 * a + 1)) + 80 * a + 155)
  omega

theorem tick_growth {k : Nat} {original : State} {q : Run} (scope : (scaffold q.1).vars ⊆ (scaffold original).vars) :
    (M (tick k q).1).length ≤ (M q.1).length + growth original := by
  cases stop : q.2
  · cases found : advance k q.1 with
    | none => simp [tick,stop,found]
    | some t => simpa only [tick,stop,Bool.false_eq_true,ite_false,found,Option.elim_some] using advance_growth scope found
  · simp [tick,stop]

theorem trace_encoding (k n : Nat) (s : State) :
    (M ((tick k)^[n] (s,false)).1).length ≤ (M s).length + n * growth s := by
  have invariant : ∀ i : Nat, let q := (tick k)^[i] (s,false)
      (scaffold q.1).vars ⊆ (scaffold s).vars ∧ (M q.1).length ≤ (M s).length + i * growth s := by
    intro i
    induction i with
    | zero => exact ⟨List.Subset.refl _,by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨fun _ used => ih.1 (tick_scope k _ used),(tick_growth ih.1).trans (by
        simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using Nat.add_le_add_right ih.2 (growth s))⟩
  exact (invariant n).2

theorem closeRun_poly (k : Nat) : ComputableInPolyTime (closeRun k) M Q := by
  have names : PolyBounded (fun s : State => (M s).length) live := live_poly.polyBounded
  have affine : PolyBounded (fun s : State => (M s).length)
      (fun s => (live s + 3) * (2 * (M s).length + 1)) :=
    (names.add (.const 3)).mul (((PolyBounded.const 2).mul .self).add (.const 1))
  have size : PolyBounded (fun s : State => (M s).length) growth :=
    (((PolyBounded.const 40).mul affine).add ((PolyBounded.const 80).mul .self)).add (.const 155)
  have cap : PolyBounded (fun s : State => (M s).length) (fun s => 2 * ((M s).length + live s * growth s) + 2) :=
    ((PolyBounded.const 2).mul (PolyBounded.self.add (names.mul size))).add (.const 2)
  have init : ComputableInPolyTime (fun s : State => (s,false)) M Q := id'.prod (const false)
  exact (iterate_spec live_poly init (tick_poly k)
    (fun original i q => (scaffold q.1).vars ⊆ (scaffold original).vars ∧
      (M q.1).length ≤ (M original).length + i * growth original)
    (fun _ => ⟨List.Subset.refl _,by simp⟩)
    (fun original i q _ inv => ⟨fun _ used => inv.1 (tick_scope k q used),(tick_growth inv.1).trans (by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using Nat.add_le_add_right inv.2 (growth original))⟩)
    cap (fun s i q hi inv => by
      have bound := inv.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (growth s) hi) _)
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega)).1

theorem close_poly (k : Nat) : ComputableInPolyTime (close k) M M :=
  (fst M B).comp (closeRun_poly k)

theorem finishChain_poly (k rank : Nat) : ComputableInPolyTime (finishChain k rank) M O := by
  let finish := MixedSummary.finishMixed_poly k rank
  let next := (finish.comp (close_poly k)).comp (snd M M)
  let fallback := optionElimWithInput (body := fun (_ : State) t => finishMixed k rank (close k t))
    (advance_poly k) (const none) next
  exact BinaryTorsoPath.Mixed.orElse_poly finish
    (fallback.of_enc_eq (fun s => by cases advance k s <;> rfl))

theorem solveClosed_poly (k rank : Nat) : ComputableInPolyTime (solveClosed k rank) M O := by
  let next := (finishChain_poly k rank).comp (snd M M)
  let fallback := optionElimWithInput (body := fun (_ : State) t => finishChain k rank t)
    (advance_poly k) (const none) next
  exact BinaryTorsoPath.Mixed.orElse_poly (MixedSummary.solveClosed_poly k rank)
    (fallback.of_enc_eq (fun s => by cases advance k s <;> rfl))

theorem solve_poly (k rank : Nat) : ComputableInPolyTime (solve k rank) M O :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite ((solveClosed_poly k rank).comp (Relative.close_poly k)) (const none)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solve_poly k rank).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut.Closure
