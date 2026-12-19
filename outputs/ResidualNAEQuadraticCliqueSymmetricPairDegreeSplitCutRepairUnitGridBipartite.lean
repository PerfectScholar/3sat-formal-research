import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridHardness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FixedDemand

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

def oddWirePad (q : Network) : Network :=
  if q.2.length % 2 = 0 then (q.1,((0,0),1)::q.2) else q

theorem odd_wire_pad_odd (q : Network) : (oddWirePad q).2.length % 2 = 1 := by
  unfold oddWirePad
  split
  · simp only [List.length_cons]
    omega
  · omega

theorem odd_wire_pad_unit (q : Network) (unit : UnitData q) : UnitData (oddWirePad q) := by
  unfold oddWirePad
  split
  · exact ⟨unit.1,fun w hw => by
      rcases List.mem_cons.mp hw with rfl | rest
      · rfl
      · exact unit.2 w rest⟩
  · exact unit

theorem odd_wire_pad_exact (q : Network) (s : Nat → Bool) : violates (oddWirePad q) s ↔ violates q s := by
  unfold oddWirePad
  split
  · simp [violates,capacity]
  · rfl

def gridColor (p : Nat) : Nat :=
  (p.unpair.2.unpair.1+p.unpair.2.unpair.2.unpair.1+p.unpair.2.unpair.2.unpair.2)%2

theorem color_name (v r c a : Nat) : gridColor (gridName v r c a) = (r+c+a)%2 := by
  simp [gridColor,gridName,Nat.unpair_pair]

def Bipartite (q : Network) : Prop :=
  ∃ color : Nat → Nat, (∀ p, color p < 2) ∧ ∀ e ∈ q.2, color e.1.1 ≠ color e.1.2

theorem split_bipartite {q : Network} (odd : q.2.length%2 = 1) : Bipartite (splitNetwork q) := by
  refine ⟨gridColor,fun p => Nat.mod_lt _ (by decide),?_⟩
  intro e mem
  change e ∈ outerWires q++innerWires q at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp outer
    simp only [movedWire,V,color_name,Nat.zero_add]
    omega
  · rcases inner_mem inner with ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩ | ⟨v,r,c,rfl⟩
    all_goals
      simp only [hEdge,joinEdge,vEdge,H,V,color_name]
      omega

theorem odd_wire_pad_poly : ComputableInPolyTime oddWirePad encNetwork encNetwork := by
  let wires := snd encDemands encWires
  let num := (length_list_binary encWire).comp wires
  let guard := beq (binary_mod' num (const 2)) (const 0)
  let add := (fst encDemands encWires).prod
    (cons' (const (encOut := encWire) ((0,0),1)) wires)
  exact (guard.ite add id').of_enc_eq (fun q => by simp [oddWirePad])

def bipartiteGlobal (x : CliqueInstance) : Network := splitNetwork (oddWirePad (cliqueGlobalUnit x))

def UnitBipartiteViolation : Set Network := {q | UnitSparseData q ∧ Bipartite q ∧ ∃ s : Nat → Bool, violates q s}

def UnitBipartiteSafe : Set Network := {q | UnitSparseData q ∧ Bipartite q ∧ CutPays q.1 q.2}

theorem bipartite_global_valid (x : CliqueInstance) : UnitSparseData (bipartiteGlobal x) ∧ Bipartite (bipartiteGlobal x) :=
  ⟨split_sparse _ (odd_wire_pad_unit _ (clique_global_unit x)),split_bipartite (odd_wire_pad_odd _)⟩

theorem bipartite_global_exact (x : CliqueInstance) :
    x ∈ Clique ↔ ∃ s : Nat → Bool, violates (bipartiteGlobal x) s := by
  rw [clique_global_unit_exact]
  have pad : (∃ s : Nat → Bool, violates (cliqueGlobalUnit x) s) ↔
      ∃ s : Nat → Bool, violates (oddWirePad (cliqueGlobalUnit x)) s :=
    exists_congr (fun s => (odd_wire_pad_exact _ s).symm)
  exact pad.trans (unit_split_exact _ (odd_wire_pad_unit _ (clique_global_unit x)))

theorem bipartite_global_poly : ComputableInPolyTime bipartiteGlobal encCliqueInstance encNetwork :=
  unit_split_poly.comp (odd_wire_pad_poly.comp clique_global_unit_poly)

theorem bipartite_sparse_unit_violating_hard : NPHard encNetwork UnitBipartiteViolation :=
  Clique_npHard.trans ⟨bipartiteGlobal,bipartite_global_poly,fun x => by
    change x ∈ Clique ↔ UnitSparseData (bipartiteGlobal x) ∧ Bipartite (bipartiteGlobal x) ∧ _
    rw [bipartite_global_exact]
    simp [(bipartite_global_valid x).1,(bipartite_global_valid x).2]⟩

theorem bipartite_sparse_unit_safe_hard : coNPHard encNetwork UnitBipartiteSafe := by
  apply Clique_npHard.compl.trans
  refine ⟨bipartiteGlobal,bipartite_global_poly,fun x => ?_⟩
  change x ∉ Clique ↔ UnitSparseData (bipartiteGlobal x) ∧ Bipartite (bipartiteGlobal x) ∧
    CutPays (bipartiteGlobal x).1 (bipartiteGlobal x).2
  rw [bipartite_global_exact]
  simp only [not_exists,violates,not_lt,CutPays,(bipartite_global_valid x).1,(bipartite_global_valid x).2,true_and]

theorem P_eq_NP_of_bipartite_cut_solver (solve : Network → Bool)
    (cost : ComputableInPolyTime solve encNetwork encBool)
    (exactly : ∀ q, UnitSparseData q → Bipartite q → (solve q = true ↔ ∃ s : Nat → Bool, violates q s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Clique_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ bipartiteGlobal,cost.comp bipartite_global_poly,fun x =>
    (bipartite_global_exact x).trans
      (exactly _ (bipartite_global_valid x).1 (bipartite_global_valid x).2).symm⟩

#print axioms split_bipartite
#print axioms bipartite_global_valid
#print axioms bipartite_global_exact
#print axioms bipartite_global_poly
#print axioms bipartite_sparse_unit_violating_hard
#print axioms bipartite_sparse_unit_safe_hard
#print axioms P_eq_NP_of_bipartite_cut_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid
