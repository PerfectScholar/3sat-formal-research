import ResidualPrivateLinkCoreWitness

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Witness.Controls

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.SharedBinaryProbeClosure
open DistinctSupports (support support_mem)

set_option maxHeartbeats 1800000
set_option maxRecDepth 7800

def fixture (central : Bool) : CNF Nat :=
  [[(0,central),(5,central),(10,central)],
   [(0,true),(1,true),(2,true)],[(2,true),(3,true),(4,true)],
   [(5,true),(6,true),(7,true)],[(7,false),(8,false),(9,false)],
   [(10,true),(11,true),(12,true)],[(12,true),(13,true),(14,true)]]

private def leaf (i : Fin 3) : Clause Nat :=
  ([[ (2,true),(3,true),(4,true)],[(7,false),(8,false),(9,false)],
    [(12,true),(13,true),(14,true)]] : List (Clause Nat))[i]

private theorem leaf_mem (b : Bool) (i : Fin 3) : leaf i ∈ fixture b := by
  cases b <;> fin_cases i <;> decide +kernel

private theorem shape (b : Bool) : HornPair.LinearThree (fixture b) := by
  unfold HornPair.LinearThree
  cases b <;> decide +kernel

private theorem away_group {c : Clause Nat} (few : c.length ≤ 2) :
    ∃ i : Fin 3,∀ l ∈ c, l.1 / 5 ≠ i.val := by
  by_contra! all
  let groups := (c.map (fun l => l.1 / 5)).toFinset
  have covers : Finset.univ.image (Fin.val : Fin 3 → Nat) ⊆ groups := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨l,hl,atI⟩ := all i
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,atI⟩)
  have lower := Finset.card_le_card covers
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_univ,Fintype.card_fin] at lower
  have upper := List.toFinset_card_le (c.map (fun l => l.1 / 5))
  rw [List.length_map] at upper
  change groups.card ≤ c.length at upper
  omega

private def touchesLeaf (i : Fin 3) (s : Clause Nat) : Bool :=
  s.any (fun l => decide (l.1 ∈ support (leaf i)))

private theorem incidence_check (b : Bool) (i : Fin 3) :
    (fixture b).all (fun s => !touchesLeaf i s || s.all (fun l => l.1 / 5 == i.val)) = true := by
  cases b <;> fin_cases i <;> decide +kernel

private theorem separated_leaf {b : Bool} {c : Clause Nat} (few : c.length ≤ 2) :
    ∃ r ∈ fixture b, SingleScan.OffScan (fixture b) c r := by
  obtain ⟨i,missing⟩ := away_group few
  refine ⟨leaf i,leaf_mem b i,?_⟩
  intro s hs l hl hLeaf
  have meets : touchesLeaf i s = true := List.any_eq_true.mpr ⟨l,hl,decide_eq_true hLeaf⟩
  have checked := List.all_eq_true.mp (incidence_check b i) s hs
  have names : s.all (fun k => k.1 / 5 == i.val) = true := by simpa [meets] using checked
  apply Finset.disjoint_left.mpr
  intro v inS inCand
  obtain ⟨p,hp,rfl⟩ := support_mem.mp inCand
  obtain ⟨q,hq,name⟩ := support_mem.mp inS
  have located := beq_iff_eq.mp (List.all_eq_true.mp names q hq)
  exact missing p hp (name ▸ located)

def adjacent (u v : Nat) : Prop :=
  (fixture true).any (fun r => (r.map Prod.fst).contains u && (r.map Prod.fst).contains v) = true

private def hub (v : Nat) : Nat := 5*(v/5)

private def bend (v : Nat) : Nat := if v%5 < 3 then v else hub v + 2

private theorem routes (v : Fin 15) :
    adjacent 0 (hub v.val) ∧ adjacent (hub v.val) (bend v.val) ∧ adjacent (bend v.val) v.val := by
  unfold adjacent
  fin_cases v <;> decide +kernel

theorem fixture_connected (v : Nat) (used : v ∈ (fixture true).distinctVars) :
    Relation.ReflTransGen adjacent 0 v := by
  have bounds : (fixture true).distinctVars.all (fun n => decide (n < 15)) = true := by decide +kernel
  have fits := of_decide_eq_true (List.all_eq_true.mp bounds v used)
  obtain ⟨first,middle,last⟩ := routes ⟨v,fits⟩
  exact ((Relation.ReflTransGen.single first).tail middle).tail last

theorem no_constant_model (b : Bool) : (fixture true).eval (fun _ => b) = false := by
  cases b <;> decide +kernel

theorem sign_control :
    (fixture true).map (List.map Prod.fst) = (fixture false).map (List.map Prod.fst) ∧
      SharedBinaryProbeClosure.Witness.probe (fixture true) [] [] = true ∧
      SharedBinaryProbeClosure.Witness.probe (fixture false) [] [] = false ∧
      (fixture false).Satisfiable := by
  refine ⟨rfl,?_,?_,⟨fun v => !(v == 0 || v == 8 || v == 9),by decide +kernel⟩⟩
  · rw [SharedBinaryProbeClosure.Witness.empty_probe_of_linear (shape true)]
    decide +kernel
  · rw [SharedBinaryProbeClosure.Witness.empty_probe_of_linear (shape false)]
    decide +kernel

theorem old_core_undecided (b : Bool) : SharedBinaryProbeClosure.run (fixture b) = none := by
  apply SingleScan.run_eq_none (shape b)
  intro c hc
  exact separated_leaf ((BinaryCoreSummary.catalog_spec _ _).mp hc).1

theorem pinned_frame_gain :
    prepared (fixture true) [] [(0,false)] = [[(0,true)]] ∧
    certifies (fixture true) [] [(0,false)] = false ∧
    SharedBinaryProbeClosure.Witness.probe (fixture true) [] [(0,false)] = true := by
  obtain ⟨r,hr,away⟩ := separated_leaf (b := true) (c := [(0,false)]) (by decide)
  exact ⟨by decide +kernel,SingleScan.certifies_false_of_offScan (shape true) (by simp [Thin])
    (fun _ => rfl) hr away,by decide +kernel⟩

private def leafBit (i k : Fin 3) (j : Nat) : Bool := (k.val == j) == (i.val != 1)

private def patchArm (i k : Fin 3) (a : Nat → Bool) (v : Nat) : Bool :=
  let start := 5*i.val
  if v = start+1 then true
  else if v = start+2 then leafBit i k 0
  else if v = start+3 then leafBit i k 1
  else if v = start+4 then leafBit i k 2
  else a v

private theorem patch_agrees (i k : Fin 3) (a : Nat → Bool) {v : Nat} (out : v/5 ≠ i.val) :
    patchArm i k a v = a v := by
  have apart (d : Nat) (small : d < 5) : v ≠ 5*i.val+d := by
    intro hit
    apply out
    rw [hit]
    omega
  simp [patchArm,apart 1 (by decide),apart 2 (by decide),apart 3 (by decide),apart 4 (by decide)]

private def spoke (i : Fin 3) : Clause Nat :=
  [(5*i.val,true),(5*i.val+1,true),(5*i.val+2,true)]

private theorem row_location (i : Fin 3) :
    ∀ r ∈ fixture true, r = spoke i ∨ r = leaf i ∨ ∀ l ∈ r,
      l.1 ≠ 5*i.val+1 ∧ l.1 ≠ 5*i.val+2 ∧ l.1 ≠ 5*i.val+3 ∧ l.1 ≠ 5*i.val+4 := by
  fin_cases i <;> decide +kernel

private theorem patch_leaf (i k : Fin 3) (a : Nat → Bool) : (leaf i).eval (patchArm i k a) = true := by
  fin_cases i <;> fin_cases k <;>
    simp [leaf,patchArm,leafBit,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem patch_accepts (i k : Fin 3) {a : Nat → Bool} (yes : (fixture true).eval a = true) :
    (fixture true).eval (patchArm i k a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases row_location i r hr with rfl | rfl | away
  · exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(5*i.val+1,true),by simp [spoke],by simp [patchArm]⟩
  · exact patch_leaf i k a
  · have same : r.eval (patchArm i k a) = r.eval a := Clause.eval_congr fun l hl => by
      obtain ⟨p,q,r,s⟩ := away l hl
      simp [patchArm,p,q,r,s]
    exact same.trans ((CNF.eval_eq_true_iff ..).mp yes r hr)

private theorem patch_majority_falsifies (i : Fin 3) (a : Nat → Bool) :
    (leaf i).eval (fun v => BoundaryStates.majority (patchArm i 0 a v)
      (patchArm i 1 a v) (patchArm i 2 a v)) = false := by
  fin_cases i <;> simp [leaf,patchArm,leafBit,BoundaryStates.majority,Clause.eval_cons,Literal.eval]

theorem satisfiable_phase_not_majority {c : Clause Nat} (few : c.length ≤ 2)
    (hasModel : ∃ a : Nat → Bool, (fixture true).eval a = true ∧ c.eval a = false) :
    ¬ BoundaryStates.MajorityClosed (fun a : Nat → Bool => (fixture true).eval a = true ∧ c.eval a = false) := by
  intro closed
  obtain ⟨i,miss⟩ := away_group few
  obtain ⟨a,on,off⟩ := hasModel
  have phase (k : Fin 3) : (fixture true).eval (patchArm i k a) = true ∧ c.eval (patchArm i k a) = false :=
    ⟨patch_accepts i k on, (Clause.eval_congr (fun l hl => patch_agrees i k a (miss l hl))).trans off⟩
  have voted := closed (patchArm i 0 a) (patchArm i 1 a) (patchArm i 2 a) (phase 0) (phase 1) (phase 2)
  have yes := (CNF.eval_eq_true_iff ..).mp voted.1 (leaf i) (leaf_mem true i)
  rw [patch_majority_falsifies] at yes
  contradiction

theorem no_exact_binary_projection {c : Clause Nat} (few : c.length ≤ 2)
    (hasModel : ∃ a : Nat → Bool, (fixture true).eval a = true ∧ c.eval a = false)
    {q : CNF Nat} (thin : Thin q) (names : List Nat) :
    ¬ ∀ a : Nat → Bool, GuardedCoreProjection.Projects q names a ↔
      (fixture true).eval a = true ∧ c.eval a = false := by
  intro exactProjection
  apply satisfiable_phase_not_majority few hasModel
  intro a b d yesA yesB yesD
  exact (exactProjection _).mp (BinaryCoreSummary.projected_majority q names thin a b d
    ((exactProjection _).mpr yesA) ((exactProjection _).mpr yesB) ((exactProjection _).mpr yesD))

attribute [local irreducible] sourceImage Saturation.run Recovered.runRecovered runRecovered
  SharedBinaryProbeClosure.run SharedBinaryProbeClosure.Witness.run in
private theorem lift_gain {f : CNF Nat} (sat : f ∈ EUThreeSAT)
    (earlier : SharedBinaryProbeClosure.run (Barrier.source f) = none)
    (later : SharedBinaryProbeClosure.Witness.run (Barrier.source f) = some true) :
    Recovered.run (sourceImage f) = none ∧ run (sourceImage f) = some true := by
  have old : Recovered.runRecovered 0 (sourceImage f) = none :=
    (Recovered.runRecovered_sourceImage f).trans earlier
  have next : runRecovered 0 (sourceImage f) = some true :=
    (runRecovered_sourceImage f).trans later
  constructor
  · simpa only [Recovered.run,old,Option.orElse_none] using source_sat_unresolved sat
  · simp only [run,next,Option.orElse_some]

attribute [local irreducible] sourceImage SharedBinaryProbeClosure.run SharedBinaryProbeClosure.Witness.run in
theorem connected_gain :
    Recovered.run (sourceImage (fixture true)) = none ∧ run (sourceImage (fixture true)) = some true := by
  have original : Barrier.source (fixture true) = fixture true := by decide +kernel
  have sat : fixture true ∈ EUThreeSAT := ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),
    SharedBinaryProbeClosure.Witness.probe_sound sign_control.2.1⟩
  have accept : SharedBinaryProbeClosure.Witness.run (fixture true) = some true := by
    simp only [SharedBinaryProbeClosure.Witness.run,sign_control.2.1,ite_true]
  exact lift_gain sat ((congrArg SharedBinaryProbeClosure.run original).trans (old_core_undecided true))
    ((congrArg SharedBinaryProbeClosure.Witness.run original).trans accept)

#eval
  (SharedBinaryProbeClosure.Witness.probe (fixture true) [] [],
   SharedBinaryProbeClosure.Witness.probe (fixture false) [] [])

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Witness.Controls
