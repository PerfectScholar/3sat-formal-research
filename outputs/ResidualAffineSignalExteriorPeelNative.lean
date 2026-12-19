import ResidualAffineSignalExteriorPeel
import ResidualAffineSignalDependenceNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows_poly outsideRows_poly mem_outside mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (inspect_poly sites_poly touches_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (localState)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel (retire)

set_option maxRecDepth 6200
set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev K := encPair M V
private abbrev P := encPair V C
private abbrev O := encOption encBool

private theorem affineFilters_poly (take : Bool) :
    ComputableInPolyTime (fun p : State × Names => p.1.1.filter fun e =>
      (e.vars.any p.2.contains) == take) K G := by
  let x := fst K E
  let e := snd K E
  let hit := touches_poly.comp (x.snd'.prod e)
  exact filterWithInput (test := fun (p : State × Names) e => (e.vars.any p.2.contains) == take)
    (fst M V).fst' (beq hit (const take))

theorem local_poly :
    ComputableInPolyTime (fun p : State × Names => localState p.1 p.2) K M := by
  let binary := localRows_poly.comp ((fst M V).snd'.prod (snd M V))
  exact ((affineFilters_poly true).prod binary).of_enc_eq (fun p => by simp [localState])

theorem retire_poly :
    ComputableInPolyTime (fun p : State × Names => retire p.1 p.2) K M := by
  let binary := outsideRows_poly.comp ((fst M V).snd'.prod (snd M V))
  exact ((affineFilters_poly false).prod binary).of_enc_eq (fun p => by simp [retire])

theorem ports_poly : ComputableInPolyTime (fun p : State × Names => ports p.1 p.2) K V := by
  let src := (CNF.computableInPolyTime_distinctVars N).comp
    (localRows_poly.comp ((fst M V).snd'.prod (snd M V)))
  let q := fst K N
  let test := bool_not.comp (contains q.snd' (snd K N))
  exact filterWithInput (test := fun (p : State × Names) v => !p.2.contains v) src test

set_option maxHeartbeats 2300000 in
theorem inspectPacket_poly (k : Nat) :
    ComputableInPolyTime (fun p : State × Names => inspectPacket k p.1 p.2) K (encOption P) := by
  let args := local_poly.prod ports_poly
  let summary := (inspect_poly k 4).comp ((const (encOut := C) []).prod args)
  let pack := (optionSome P).comp ((fst K C).snd'.prod (snd K C))
  let computed := optionElimWithInput (body := fun (q : State × Names) g => some (q.2,g))
    summary (const none) pack
  let hasRows := bool_not.comp ((listIsEmpty' E).comp local_poly.fst')
  let small := unary_le' ((length_list N).comp ports_poly) (const 2)
  exact ((bool_and' hasRows small).ite computed (const none)).of_enc_eq (fun p => by
    simp only [inspectPacket,Function.comp_apply]
    split
    · cases CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.inspect
        k 4 [] (localState p.1 p.2) (ports p.1 p.2) <;> rfl
    · rfl)

theorem select_poly (k : Nat) : ComputableInPolyTime (select k) M (encOption P) :=
  findSome_poly (offer := inspectPacket k) (sites_poly.comp (fst G C)) (inspectPacket_poly k)

theorem replace_poly : ComputableInPolyTime (fun p : State × Packet => replace p.1 p.2)
    (encPair M P) M := by
  let p := snd M P
  let rest := retire_poly.comp ((fst M P).prod p.fst')
  exact rest.fst'.prod (listAppend' rest.snd' p.snd')

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) M M :=
  (optionElimWithInput (body := replace) (select_poly k) id' replace_poly).of_enc_eq
    (fun s => by unfold step; cases select k s <;> rfl)

private theorem name_length {s : State} {v : Nat} (used : v ∈ s.2.vars) : (N v).length ≤ (M s).length := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  calc
    _ ≤ (L (v,b)).length := length_le_encPair_left N B (v,b)
    _ ≤ (R r).length := length_le_encList_of_mem L lit
    _ ≤ (C s.2).length := length_le_encList_of_mem R hr
    _ ≤ (M s).length := length_le_encPair_right G C s

def growth (s : State) : Nat := 672 * (M s).length + 886

theorem replace_growth {original s : State} {b : Names} {g : CNF Nat}
    (scope : s.2.vars ⊆ original.2.vars) (count : g.length ≤ 21)
    (shape : ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ports s b) :
    (M (replace s (b,g))).length ≤ (M s).length + growth original := by
    have bound (r : Clause Nat) (used : r ∈ g) : (R r).length ≤ 8 * (M original).length + 10 := by
      obtain ⟨width,names⟩ := shape r used
      have lit (l : Literal Nat) (used : l ∈ r) : (L l).length ≤ 2 * (M original).length + 2 := by
        obtain ⟨q,hq,bit,hl⟩ := CNF.mem_vars.mp ((ports_exact.mp (names l used)).1)
        have n := name_length (scope (CNF.mem_vars.mpr ⟨q,(mem_local.mp hq).1,bit,hl⟩))
        change (encPair N B l).length ≤ _
        rw [length_encPair]
        simp only [encBool_apply,List.length_singleton]
        omega
      exact (length_encList_le L r lit).trans (by
        have bound := Nat.mul_le_mul_right (2 * (2 * (M original).length + 2) + 1) width
        omega)
    have extra : (C g).length ≤ 336 * (M original).length + 443 := by
      exact ((length_encList_le R g bound).trans (Nat.mul_le_mul_right _ count)).trans (by omega)
    have oldAff : (G (retire s b).1).length ≤ (G s.1).length := length_encList_sublist E List.filter_sublist
    have oldCnf : (C (retire s b).2).length ≤ (C s.2).length := length_encList_sublist R List.filter_sublist
    change (encPair G C ((retire s b).1,(retire s b).2 ++ g)).length ≤ _
    have adds : (C ((retire s b).2 ++ g)).length = (C (retire s b).2).length + (C g).length := by
      change ((encList R) ((retire s b).2 ++ g)).length =
        ((encList R) (retire s b).2).length + ((encList R) g).length
      rw [encList_append,List.length_append]
    rw [length_encPair,length_encPair,adds]
    simp only [growth]
    omega

theorem step_growth {k : Nat} {original s : State} (scope : s.2.vars ⊆ original.2.vars) :
    (M (step k s)).length ≤ (M s).length + growth original := by
  cases found : select k s with
  | none => simp [step,found]
  | some p =>
    obtain ⟨b,_,g,rfl,_,small,hit⟩ := select_data found
    obtain ⟨count,shape⟩ := summary_shape small hit
    simpa only [step,found,Option.elim_some] using replace_growth scope count shape

theorem repeat_poly {advance : State → State} (machine : ComputableInPolyTime advance M M)
    (scope : ∀ s,(advance s).2.vars ⊆ s.2.vars)
    (size : ∀ original s,s.2.vars ⊆ original.2.vars →
      (M (advance s)).length ≤ (M s).length + growth original) :
    ComputableInPolyTime (fun s : State => advance^[s.1.length] s) M M := by
  let budget := (length_list E).comp (fst G C)
  have grows : PolyBounded (fun s : State => (M s).length) growth :=
    ((PolyBounded.const 672).mul .self).add (.const 886)
  have cap : PolyBounded (fun s : State => (M s).length)
      (fun s => (M s).length + s.1.length * growth s) :=
    PolyBounded.self.add (budget.polyBounded.mul grows)
  exact (iterate_spec budget (id' (encIn := M)) machine
    (fun original i s => s.2.vars ⊆ original.2.vars ∧
      (M s).length ≤ (M original).length + i * growth original)
    (fun _ => ⟨List.Subset.refl _,by simp⟩)
    (fun original i s _ inv => by
      refine ⟨fun _ used => inv.1 (scope s used),?_⟩
      exact (size original s inv.1).trans (by
        simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using Nat.add_le_add_right inv.2 (growth original)))
    cap
    (fun s i p hi inv => inv.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1

theorem close_poly (k : Nat) : ComputableInPolyTime (close k) M M :=
  repeat_poly (step_poly k) (step_vars k) (fun _ _ => step_growth)

theorem fits_poly : ComputableInPolyTime fits C B :=
  allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2)) (id' (encIn := C))
    (unary_le' ((length_list L).comp (snd C R)) (const 2))

theorem finish_poly : ComputableInPolyTime finish M O := by
  let dead := contains (snd G C) (const (encOut := R) [])
  let early := (listIsEmpty' E).comp (fst G C)
  let answer := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd G C))
  exact dead.ite (const (some false)) (early.ite answer (const none))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) M O :=
  (fits_poly.comp (snd G C)).ite (finish_poly.comp (close_poly k)) (const none)

theorem solveSignals_poly (k : Nat) :
    ComputableInPolyTime (solveSignals k) (encCNFOver (encList encNat)) O :=
  (solve_poly k).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel
