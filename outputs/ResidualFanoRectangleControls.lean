import ResidualFanoRectangleNative
import ResidualFanoCatalogSharedRowsControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open scoped Finset

set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

private theorem columnPorts_size (idx : Index) (o : Opposite) :
    (columnPorts (idx,o)).length ≤ idx.length := by
  unfold columnPorts completions
  exact (List.length_filter_le ..).trans
    ((List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using
      (List.length_filter_le (p := fun e : Entry => e.1 == o.1) (l := idx))))

theorem preprocess_size (q : Input) : (preprocess q).length ≤ 12 + 37*q.1.length := by
  let idx := index (GlobalCut.recover q.1)
  let ports := (rawBank q).2
  have recovered : (GlobalCut.recover q.1).length ≤ q.1.length := by
    unfold GlobalCut.recover
    rw [List.length_map]
    exact List.length_filter_le ..
  have tags : idx.length ≤ 6*q.1.length := by
    rw [show idx.length = 6*(GlobalCut.recover q.1).length from
      index_count (GlobalCut.recover_width q.1)]
    omega
  have a : ports.1.length ≤ idx.length := columnPorts_size idx (firstEdges q.2)
  have b : ports.2.1.length ≤ idx.length := columnPorts_size idx (secondEdges q.2)
  have c : ports.2.2.length ≤ idx.length := columnPorts_size idx (thirdEdges q.2)
  have contracted := folded_size q.2 ports
  have remaining : (leftover (q.1,region (rawBank q))).length ≤ q.1.length :=
    List.length_filter_le ..
  by_cases h : active ports = true
  · have found : active (rawBank q).2 = true := h
    rw [preprocess,applyBank,ite_eq_left found,List.length_append]
    change (leftover (q.1,region (rawBank q))).length + (folded (q.2,ports)).length ≤ _
    omega
  · have inactive : active (rawBank q).2 ≠ true := h
    simp [preprocess,applyBank,inactive]
    omega

theorem catalog_size_lower {base : CNF Nat} (binary : LocalBinary.Binary base) (k : Core) (p : Ports)
    (sorted : increasingSeed k.1 = true) (last : k.1.2.2 < k.2) :
    p.1.toFinset.card * (p.2.1.toFinset.card * p.2.2.toFinset.card) ≤
      (catalog (source base k p)).length := by
  let mapping : Triple ↪ Site := ⟨site k,fun _ _ same => congrArg Prod.snd (congrArg Prod.snd same)⟩
  let triples : Finset Triple := p.1.toFinset ×ˢ (p.2.1.toFinset ×ˢ p.2.2.toFinset)
  have used : triples.map mapping ⊆ (catalog (source base k p)).toFinset := by
    intro s hs
    obtain ⟨⟨u,v,w⟩,inTriple,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨hu,rest⟩ := Finset.mem_product.mp inTriple
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp rest
    apply List.mem_toFinset.mpr
    apply catalog_complete sorted last
    apply recognized_packet.mpr
    have grows := original_ports binary k p
    exact ⟨grows.1 (List.mem_toFinset.mp hu),grows.2.1 (List.mem_toFinset.mp hv),
      grows.2.2 (List.mem_toFinset.mp hw)⟩
  have bound := (Finset.card_le_card used).trans (List.toFinset_card_le _)
  simpa only [Finset.card_map,triples,Finset.card_product] using bound

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Controls

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Separator.Controls (input)
open Separator.SharedRows.Controls (privatePortPackets)

set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

def k : Core := ((0,1,2),3)

def columns (n : Nat) : Ports :=
  ((List.range n).map (fun i => 4+3*i),(List.range n).map (fun i => 5+3*i),
    (List.range n).map (fun i => 6+3*i))

private theorem column_sizes (n offset : Nat) :
    ((List.range n).map (fun i => offset+3*i)).toFinset.card = n := by
  have injective : Function.Injective (fun i : Nat => offset+3*i) := by
    intro x y h
    change offset+3*x = offset+3*y at h
    omega
  rw [List.toFinset_card_of_nodup (List.Nodup.map injective List.nodup_range)]
  simp

theorem uniform_cubic_catalog (n : Nat) :
    n^3 ≤ (catalog (source [] k (columns n))).length := by
  have narrow : LocalBinary.Binary [] := fun _ h => (List.not_mem_nil h).elim
  have lower := catalog_size_lower narrow k (columns n) (by decide +kernel) (by decide +kernel)
  simpa [columns,column_sizes,pow_succ,Nat.mul_assoc] using lower

def crossBlock : CNF Nat := input privatePortPackets

private def broken : CNF Nat := [[(0,false)],[(1,false)],[(4,false)]] ++ crossBlock

private theorem crossBlock_sat : crossBlock.Satisfiable :=
  ⟨fun v => decide (v < 4),by decide +kernel⟩

private theorem broken_unsat : ¬ broken.Satisfiable := by
  rintro ⟨a,model⟩
  have all := (CNF.eval_eq_true_iff ..).mp model
  have x : a 0 = false := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (all [(0,false)] (by decide +kernel))
  have y : a 1 = false := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (all [(1,false)] (by decide +kernel))
  have u : a 4 = false := by
    simpa [Clause.eval_cons,Clause.eval_nil] using (all [(4,false)] (by decide +kernel))
  have conflict := all [(4,true),(0,true),(1,true)] (by decide +kernel)
  simp [Clause.eval_cons,Clause.eval_nil,x,y,u] at conflict

theorem raw_cross_block_opposite_decisions :
    solve (crossBlock,k) = some true ∧ solve (broken,k) = some false := by
  have clean : leftover (crossBlock,region (rawBank (crossBlock,k))) = [] := by decide +kernel
  have keep : leftover (broken,region (rawBank (broken,k))) =
      [[(0,false)],[(1,false)],[(4,false)]] := by decide +kernel
  have narrowOne : LocalBinary.Binary (leftover (crossBlock,region (rawBank (crossBlock,k)))) := by
    rw [clean]
    exact fun _ h => (List.not_mem_nil h).elim
  have narrowTwo : LocalBinary.Binary (leftover (broken,region (rawBank (broken,k)))) := by
    rw [keep]
    change ∀ r ∈ ([[(0,false)],[(1,false)],[(4,false)]] : CNF Nat),r.length ≤ 2
    decide +kernel
  obtain ⟨b,yes,soundOne⟩ := decides_when_binary_leftover (q := (crossBlock,k)) (by decide +kernel) narrowOne
  obtain ⟨c,no,soundTwo⟩ := decides_when_binary_leftover (q := (broken,k)) (by decide +kernel) narrowTwo
  exact ⟨yes.trans (congrArg some (soundOne.mpr crossBlock_sat)),
    no.trans (congrArg some (Bool.eq_false_iff.mpr (fun pos => broken_unsat (soundTwo.mp pos))))⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Controls
