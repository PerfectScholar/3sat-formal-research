import ResidualColourNeighbourhoodBoundaryNAEGraphRecoveryRaw
import ResidualLinearPacketSyndromeWedgePairFusionNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredPhaseNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut
open WedgeContraction (Wedge RowHolds colour)
open WedgeContraction.PairFusion (Tag Code Pin normalize_exact newPin fuse fuse_exact)
open ColourApexFold (Graph Colourable)

local notation "TagAccepts" => WedgeContraction.PairFusion.Accepts

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

def readTriple (r : Clause Nat) : WedgeContraction.Row :=
  (r.getD 0 (0,false),r.getD 1 (0,false),r.getD 2 (0,false))

def tags (f : CNF Nat) : List Tag := f.map (fun r => WedgeContraction.PairFusion.normalize (readTriple r))

def scopes (ts : List Tag) : List Wedge := (ts.map Prod.fst).dedup

def codes (ts : List Tag) (scope : Wedge) : List Code :=
  ((ts.filter (fun t => t.1 == scope)).map Prod.snd).dedup

theorem mem_codes {ts : List Tag} {scope : Wedge} {code : Code} :
    code ∈ codes ts scope ↔ (scope,code) ∈ ts := by
  simp only [codes,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨w,j⟩,⟨used,rfl⟩,rfl⟩
    exact used
  · exact fun used => ⟨(scope,code),⟨used,rfl⟩,rfl⟩

private theorem literal_as_colour (a : Nat → Bool) (l : Literal Nat) :
    l.eval a = !(colour a l) := by
  obtain ⟨x,b⟩ := l
  cases b <;> cases h : a x <;> simp [Literal.eval,colour,h]

private theorem nae_bits : ∀ x y z : Bool,
    ((x ^^ y) = true ∨ (x ^^ z) = true) ↔
      ((!x || !y || !z) = true ∧ (x || y || z) = true) := by decide

private theorem tags_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) (a : Nat → Bool) :
    f.evalNAE a = true ↔ ∀ tag ∈ tags f, TagAccepts tag a := by
  have row (r : Clause Nat) (used : r ∈ f) :
      TagAccepts (WedgeContraction.PairFusion.normalize (readTriple r)) a ↔
      r.eval a = true ∧ r.eval (fun v => !(a v)) = true := by
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (width r used).1
    rw [normalize_exact]
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_complement]
    rw [literal_as_colour a x,literal_as_colour a y,literal_as_colour a z]
    simp only [Bool.not_not]
    exact (nae_bits ..).trans (by simp only [Bool.or_assoc,show readTriple [x,y,z] = (x,y,z) from rfl])
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨plus,minus⟩ t used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact (row r hr).mpr ⟨plus r hr,minus r hr⟩
  · intro all
    exact ⟨fun r hr => ((row r hr).mp (all _ (List.mem_map_of_mem hr))).1,
      fun r hr => ((row r hr).mp (all _ (List.mem_map_of_mem hr))).2⟩

def readCode (w : Wedge) (a : Nat → Bool) : Code :=
  (a w.1 ^^ a w.2.1,a w.1 ^^ a w.2.2)

theorem accepts_code (w : Wedge) (u : Code) (a : Nat → Bool) :
    TagAccepts (w,u) a ↔ readCode w a ≠ u := by
  rcases u with ⟨x,y⟩
  change ((a w.1 ^^ a w.2.1) ≠ x ∨ (a w.1 ^^ a w.2.2) ≠ y) ↔
    (a w.1 ^^ a w.2.1,a w.1 ^^ a w.2.2) ≠ (x,y)
  simp only [ne_eq,Prod.mk.injEq,not_and_or]

def codeRow (w : Wedge) (u : Code) : Clause Nat :=
  [(w.1,false),(w.2.1,u.1),(w.2.2,u.2)]

def parityRows (p : Pin) : CNF Nat :=
  [[(p.1.1,false),(p.1.2,!p.2)],[(p.1.1,true),(p.1.2,p.2)]]

private theorem parity_rows_exact (p : Pin) (a : Nat → Bool) :
    (parityRows p).eval a = true ↔ (a p.1.1 ^^ a p.1.2) = p.2 := by
  obtain ⟨⟨x,y⟩,b⟩ := p
  cases b <;> cases hx : a x <;> cases hy : a y <;>
    simp [parityRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Literal.eval,hx,hy]

private theorem row_for_code_exact (w : Wedge) (u : Code) (a : Nat → Bool) :
    (paired [codeRow w u]).eval a = true ↔ readCode w a ≠ u := by
  obtain ⟨x,y,z⟩ := w
  obtain ⟨b,c⟩ := u
  rw [paired_eval]
  cases b <;> cases c <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [codeRow,readCode,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Literal.eval,hx,hy,hz]

private theorem pin_for_two (w : Wedge) {u v : Code} (apart : u ≠ v) (a : Nat → Bool) :
    (parityRows (newPin w u v)).eval a = true ↔ readCode w a ≠ u ∧ readCode w a ≠ v := by
  have hit : fuse (w,u) (w,v) = some (newPin w u v) := by simp [fuse,apart]
  exact (parity_rows_exact _ a).trans
    ((fuse_exact hit a).symm.trans (and_congr (accepts_code w u a) (accepts_code w v a)))

def emit (w : Wedge) (cs : List Code) : CNF Nat :=
  let u := cs.getD 0 (false,false)
  let v := cs.getD 1 (false,false)
  let e := cs.getD 2 (false,false)
  if cs.isEmpty then []
  else if cs.length == 1 then paired [codeRow w u]
  else if cs.length == 2 then parityRows (newPin w u v)
  else if cs.length == 3 then parityRows (newPin w u v) ++ parityRows (newPin w u e)
  else [[]]

theorem four_codes_exhaust {cs : List Code} (unique : cs.Nodup) (big : 4 ≤ cs.length) (u : Code) :
    u ∈ cs := by
  classical
  have card : cs.toFinset.card = cs.length := List.toFinset_card_of_nodup unique
  have all : cs.toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [card]
    exact big
  exact List.mem_toFinset.mp (all ▸ Finset.mem_univ u)

theorem emit_exact (w : Wedge) {cs : List Code} (unique : cs.Nodup) (a : Nat → Bool) :
    (emit w cs).eval a = true ↔ readCode w a ∉ cs := by
  rcases cs with _ | ⟨u,_ | ⟨v,_ | ⟨e,_ | ⟨four,rest⟩⟩⟩⟩
  · simp [emit,CNF.eval_nil]
  · simpa [emit] using row_for_code_exact w u a
  · have apart : u ≠ v := by
      intro eq
      exact (List.nodup_cons.mp unique).1 (eq.symm ▸ List.mem_cons_self)
    simpa [emit] using pin_for_two w apart a
  · have uv : u ≠ v := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ List.mem_cons_self)
    have ue : u ≠ e := fun eq => (List.nodup_cons.mp unique).1
      (eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    change (parityRows (newPin w u v) ++ parityRows (newPin w u e)).eval a = true ↔ _
    rw [CNF.eval_append,Bool.and_eq_true_iff,pin_for_two w uv,pin_for_two w ue]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    tauto
  · have len : 4 ≤ (u::v::e::four::rest).length := by simp
    have rejected := four_codes_exhaust unique len (readCode w a)
    have out : emit w (u::v::e::four::rest) = [[]] := by
      have one : (u::v::e::four::rest).length ≠ 1 := by omega
      have two : (u::v::e::four::rest).length ≠ 2 := by omega
      have three : (u::v::e::four::rest).length ≠ 3 := by omega
      simp only [emit,List.isEmpty_cons,Bool.false_eq_true,ite_false,beq_iff_eq,one,two,three]
    simp [out,CNF.eval_cons,Clause.eval_nil,rejected]

def compile (f : CNF Nat) : CNF Nat :=
  let ts := tags f
  (scopes ts).flatMap (fun w => emit w (codes ts w))

theorem compile_exact {f : CNF Nat} (width : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (compile f).eval a = true ↔ f.evalNAE a = true := by
  rw [tags_exact width]
  simp only [compile,CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro all t used
    have included : t.1 ∈ scopes (tags f) := List.mem_dedup.mpr (List.mem_map_of_mem used)
    have safe := (emit_exact t.1 (List.nodup_dedup _) a).mp (all t.1 included)
    rcases t with ⟨w,u⟩
    exact (accepts_code w u a).mpr (fun eq => safe (eq.symm ▸ mem_codes.mpr used))
  · intro all scope _
    apply (emit_exact scope (List.nodup_dedup _) a).mpr
    intro impossible
    exact ((accepts_code scope (readCode scope a) a).mp (all _ (mem_codes.mp impossible))) rfl

theorem emit_binary (w : Wedge) (cs : List Code) (multi : cs.length ≠ 1) :
    ∀ r ∈ emit w cs, r.length ≤ 2 := by
  intro r used
  have bounds (p : Pin) (r : Clause Nat) (used : r ∈ parityRows p) : r.length ≤ 2 := by
    simp only [parityRows,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp
  unfold emit at used
  split at used
  · exact (List.not_mem_nil used).elim
  rw [ite_eq_right (fun h : (cs.length == 1) = true => multi (beq_iff_eq.mp h))] at used
  split at used
  · exact bounds _ _ used
  split at used
  · exact (List.mem_append.mp used).elim (bounds _ _) (bounds _ _)
  · obtain rfl := List.mem_singleton.mp used
    decide

theorem compile_binary {f : CNF Nat} (multi : ∀ w ∈ scopes (tags f), (codes (tags f) w).length ≠ 1) :
    ∀ r ∈ compile f, r.length ≤ 2 := by
  intro r used
  obtain ⟨w,listed,inside⟩ := List.mem_flatMap.mp used
  exact emit_binary w _ (multi w listed) r inside

#print axioms emit_exact
#print axioms compile_exact
#print axioms compile_binary

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups
