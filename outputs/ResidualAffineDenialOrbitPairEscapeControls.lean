import ResidualAffineDenialOrbitPairClosure
import ResidualAffineDenialOrbitSparseHullControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseLearning (pin)
open SparseHull.Controls (bank fixture)

set_option maxHeartbeats 4000000
set_option maxRecDepth 23000

private def certifiedAt (v : Nat) (b : Bool) : Bool :=
  fixture.all fun l => fixture.all fun r => certifies ([pin (v,b)],(l,r))

private theorem zero_certifiedAt (v : Fin 6) : certifiedAt v false = true := by
  fin_cases v <;> decide +kernel

private theorem same_labels {F H : Equations} (eq : XORSAT.labels F = XORSAT.labels H) (l r : Table) :
    certifies (F,(l,r)) = certifies (H,(l,r)) := by
  simp [certifies,available,eq]

private theorem guards (v : Fin 6) (b : Bool) (l r : Table) (hl : l ∈ fixture) (hr : r ∈ fixture) :
    certifies ([pin (v.val,b)],(l,r)) = true := by
  have equal : XORSAT.labels [pin (v.val,b)] = XORSAT.labels [pin (v.val,false)] := by
    simp [XORSAT.labels,pin]
  rw [same_labels equal]
  exact List.all_eq_true.mp (List.all_eq_true.mp (zero_certifiedAt v) l hl) r hr

theorem one_pin_no_fresh (ns : List Nat) (v : Fin 6) (b : Bool) :
    PairClosure.firstFresh (ns,fixture) [pin (v.val,b)] = none := by
  simp only [PairClosure.firstFresh,List.findSome?_eq_none_iff]
  intro l hl r hr
  simp [PairClosure.offer,PairClosure.skips,guards v b l r hl hr]

theorem one_pin_stops (ns : List Nat) (v : Fin 6) (b : Bool) (n : Nat) :
    (((PairClosure.tick (ns,fixture))^[n]) (false,[pin (v.val,b)])).2 = [pin (v.val,b)] := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Function.iterate_succ_apply]
    have stopped : PairClosure.tick (ns,fixture) (false,[pin (v.val,b)]) = (true,[pin (v.val,b)]) := by
      simp [PairClosure.tick,one_pin_no_fresh ns v b]
    have fixed : PairClosure.tick (ns,fixture) (true,[pin (v.val,b)]) = (true,[pin (v.val,b)]) := rfl
    rw [stopped,Function.iterate_fixed fixed]

private theorem canonical_pin {ns : List Nat} (nd : ns.Nodup) {v : Nat} (used : v ∈ ns) (b : Bool) :
    AffineRows.canonical ns (pin (v,b)) = pin (v,b) := by
  have one : (ns.filter (XORSAT.coefficient [v])) = [v] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (List.nodup_singleton _)).mpr
    intro w
    rw [List.mem_filter,AffineRows.coefficient_mem _ (List.nodup_singleton _),List.contains_iff_mem]
    simp only [List.mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ used,e⟩⟩
  change (⟨ns.filter (XORSAT.coefficient [v]),b⟩ : AffineRows.Eqn) = ⟨[v],b⟩
  rw [one]

theorem one_pin_close (v : Fin 6) (b : Bool) :
    (PairClosure.close (Feedback.bare [pin (v.val,b)],fixture)).2 = [pin (v.val,b)] := by
  let p : Feedback.Input := (Feedback.bare [pin (v.val,b)],fixture)
  have base : (Feedback.origin p).1 = [pin (v.val,b)] := PairHull.bare_conditioned _
  have used : v.val ∈ Feedback.names p := by
    apply List.mem_toFinset.mp
    apply Feedback.names_board p (pin (v.val,b))
    · rw [base]; exact List.mem_singleton_self _
    · simp [pin]
  have beginAt : PairClosure.start p = (false,[pin (v.val,b)]) := by
    change (false,Feedback.canonical (Feedback.names p) (Feedback.origin p).1) = _
    rw [base]
    exact congrArg (fun e : AffineRows.Eqn => (false,[e])) (canonical_pin (XORSAT.nodup_labels _) used b)
  change ((PairClosure.tick (PairClosure.program p))^[PairClosure.fuel p] (PairClosure.start p)).2 = _
  rw [beginAt]
  exact one_pin_stops (Feedback.names p) v b _

private def words (ns : List Nat) (denied : List Word) : Table :=
  (ns.map fun v => ⟨[v],false⟩,denied)

def first : Table := words [0,1,2] [[false,false,false],[false,false,true]]

def different : Table := words [1,2,3] [[true,false,false],[true,true,false]]

def sameCoordinates : Table := words [0,1,2] [[true,true,false],[true,true,true]]

theorem multi_word_gain :
    let p : PairHull.Input := ([],(first,different))
    SparseHull.light (SparseHull.pairCap p) (SparseHull.pairData p) = false ∧
      certifies p = true ∧ PairClosure.offer [0,1,2,3] [] first different = none := by
  decide +kernel

theorem overlap_control :
    let p : PairHull.Input := ([],(first,sameCoordinates))
    certifies p = false ∧ PairClosure.offer [0,1,2] [] first sameCoordinates = some ⟨[0,1],true⟩ := by
  decide +kernel

theorem duplicate_gain :
    let t := bank [0,3,5] [true,false,true]
    let p : PairHull.Input := ([pin (0,true)],(t,t))
    SparseHull.light (SparseHull.pairCap p) (SparseHull.pairData p) = false ∧
      certifies p = true ∧ PairClosure.offer [0,3,5] p.1 t t = none := by
  decide +kernel

theorem duplicate_mass_gain :
    let t := words [0,1,2] [[false,false,false],[true,true,true]]
    let p : PairHull.Input := ([],(t,t))
    SparseHull.light (SparseHull.pairCap p) (SparseHull.pairData p) = false ∧
      certifies p = false ∧ PairClosure.skips p = true := by
  decide +kernel

#print axioms one_pin_no_fresh
#print axioms one_pin_stops
#print axioms one_pin_close
#print axioms multi_word_gain
#print axioms overlap_control
#print axioms duplicate_gain
#print axioms duplicate_mass_gain

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape.Controls
