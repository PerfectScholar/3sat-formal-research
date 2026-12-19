import ResidualNonGrowingPivotLinearPacketResidual
import ResidualNonGrowingPivotDirectPacketProjectionNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket

open Cslib.Logic.PL
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Interfaces (edgeNames)
open ParityElimination (ParityCNF ParityLiteral parityEval)
open ParityElimination.WidthTwo (Shape)
open ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 2700000

def projectedSupports (e : Edge) : List (List Nat) :=
  [[e.1.2.1,e.2.1.1],[e.1.2.1,e.2.2.1]]

private theorem projectedSupports_mem {e : Edge} (can : Canonical e) {ns : List Nat}
    (used : ns ∈ projectedSupports e) :
    ∃ u v, ns = [u,v] ∧ u < v ∧ u ∈ edgeNames e ∧ v ∈ edgeNames e := by
  simp only [projectedSupports,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨_,_,rfl,can.2.2.1,by simp [edgeNames],by simp [edgeNames]⟩
  · exact ⟨_,_,rfl,can.2.2.1.trans can.2.2.2,by simp [edgeNames],by simp [edgeNames]⟩

private theorem projectedSupports_nodup {b : Bank} (shape : ∀ e ∈ b, Canonical e)
    (linear : PairUnique b) (nd : b.Nodup) : (b.flatMap projectedSupports).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro e he
    have apart := (shape e he).2.2.2.ne
    simp [projectedSupports,apart]
  · apply nd.imp_of_mem
    intro e q he hq different
    rw [Function.onFun,List.disjoint_left]
    intro ns ha hb
    obtain ⟨u,v,rfl,order,eu,ev⟩ := projectedSupports_mem (shape e he) ha
    obtain ⟨x,y,eq,_,qx,qy⟩ := projectedSupports_mem (shape q hq) hb
    simp only [List.cons.injEq,and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact different (linear e he q hq u v order.ne eu ev qx qy)

private theorem flatten_projected (b : Bank) :
    ((b.flatMap Direct.projected).flatten.map Prod.fst) = b.flatMap projectedSupports := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    simp [List.flatMap_cons,Direct.projected,Direct.test,parity,lits,projectedSupports,ih]

theorem direct_readOnce {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    (((Direct.compileRaw (PacketBarrier.raw f)).flatten).map Prod.fst).Nodup := by
  have transfer := ((direct_projected shape linear).flatten.map Prod.fst).nodup_iff
  apply transfer.mpr
  rw [flatten_projected]
  have plantDistinct : (PacketBarrier.plant f).Nodup :=
    (exact_recovery shape linear).nodup_iff.mp (List.nodup_dedup _)
  exact projectedSupports_nodup (plant_canonical shape) (plant_pairUnique shape linear) plantDistinct

theorem direct_support_order {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f)
    {r : List ParityLiteral} (row : r ∈ Direct.compileRaw (PacketBarrier.raw f))
    {l : ParityLiteral} (test : l ∈ r) : ∃ u v : Nat,l.1 = [u,v] ∧ u < v := by
  have live : l.1 ∈ ((Direct.compileRaw (PacketBarrier.raw f)).flatten).map Prod.fst :=
    List.mem_map_of_mem (List.mem_flatten.mpr ⟨r,row,test⟩)
  have goalSet := ((direct_projected shape linear).flatten.map Prod.fst).mem_iff.mp live
  rw [flatten_projected] at goalSet
  obtain ⟨e,he,used⟩ := List.mem_flatMap.mp goalSet
  obtain ⟨u,v,eq,order,_,_⟩ := projectedSupports_mem (plant_canonical shape e he) used
  exact ⟨u,v,eq,order⟩

private def independentLabel (ns : List Nat) : Nat := edgeId ((edgeOf ns).getD (0,0))

private theorem ordered_key {u v x y : Nat} (uv : u < v) (xy : x < y)
    (key : independentLabel [u,v] = independentLabel [x,y]) : [u,v] = [x,y] := by
  simpa [edgeOf,independentLabel,edgeId,Nat.pair_eq_pair,min_eq_left uv.le,max_eq_right uv.le,
    min_eq_left xy.le,max_eq_right xy.le] using key

private theorem readOnce_sat (f : CNF Nat) (once : (f.flatten.map Prod.fst).Nodup)
    (nonempty : ∀ r ∈ f,r ≠ []) : f.Satisfiable := by
  let a (v : Nat) : Bool := f.flatten.contains (v,true)
  have distinct := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst once)).mp once
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨⟨v,b⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil (nonempty r hr)
  have used : (v,b) ∈ f.flatten := List.mem_flatten.mpr ⟨_,hr,List.mem_cons_self⟩
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨(v,b),List.mem_cons_self,?_⟩
  cases b
  · have absent : (v,true) ∉ f.flatten := fun both =>
      Bool.false_ne_true (congrArg Prod.snd (distinct _ used _ both rfl))
    simp [a]
    exact fun s hs seen => absent (List.mem_flatten.mpr ⟨s,hs,seen⟩)
  · simpa [a] using List.mem_flatten.mp used

private def nameTest (l : ParityLiteral) : Literal Nat := (independentLabel l.1,l.2)

private theorem independent_frame_map {c : ParityCNF}
    (sorted : ∀ r ∈ c, ∀ l ∈ r, ∃ u v : Nat, l.1 = [u,v] ∧ u < v) :
    toTwoCNF c = c.map (List.map nameTest) := by
  have active : activeRows c = c := by
    apply List.filter_eq_self.mpr
    intro r hr
    simp only [Bool.not_eq_true',List.any_eq_false]
    intro l hl
    obtain ⟨u,v,eq,_⟩ := sorted r hr l hl
    simp [constantTrue,eq]
  rw [toTwoCNF,active]
  apply List.map_congr_left
  intro r hr
  calc
    r.flatMap emitLiteral = r.flatMap (fun l => [nameTest l]) := by
      apply List.flatMap_congr
      intro l hl
      obtain ⟨u,v,eq,_⟩ := sorted r hr l hl
      simp [emitLiteral,nameTest,independentLabel,edgeOf,eq]
    _ = r.map nameTest := by rw [← List.flatMap_singleton' (r.map nameTest),List.flatMap_map]

private theorem independent_frame_nodup {c : ParityCNF}
    (once : (c.flatten.map Prod.fst).Nodup)
    (sorted : ∀ r ∈ c, ∀ l ∈ r, ∃ u v : Nat, l.1 = [u,v] ∧ u < v) :
    ((toTwoCNF c).flatten.map Prod.fst).Nodup := by
  rw [independent_frame_map sorted,← List.map_flatten,List.map_map]
  change (c.flatten.map (independentLabel ∘ Prod.fst)).Nodup
  rw [← List.map_map]
  apply once.map_on
  intro x hx y hy same
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
  obtain ⟨r,hr,lr⟩ := List.mem_flatten.mp hl
  obtain ⟨s,hs,ks⟩ := List.mem_flatten.mp hk
  obtain ⟨u,v,leftKey,uv⟩ := sorted r hr l lr
  obtain ⟨a,b,rightKey,ab⟩ := sorted s hs k ks
  rw [leftKey,rightKey] at same ⊢
  exact ordered_key uv ab same

private theorem direct_frame_nodup {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    ((toTwoCNF (Direct.compileRaw (PacketBarrier.raw f))).flatten.map Prod.fst).Nodup :=
  independent_frame_nodup (direct_readOnce shape linear) (fun _ hr _ hl => direct_support_order shape linear hr hl)

private theorem direct_frame_binary {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    ∀ r ∈ toTwoCNF (Direct.compileRaw (PacketBarrier.raw f)),r.length = 2 := by
  rw [independent_frame_map (fun _ hr _ hl => direct_support_order shape linear hr hl)]
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  simpa using (Direct.compile_shape (extract (PacketBarrier.raw f)) s hs).1

theorem independent_satisfiable {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    (toTwoCNF (Direct.compileRaw (PacketBarrier.raw f))).Satisfiable := by
  refine readOnce_sat _ (direct_frame_nodup shape linear) (fun r hr empty => ?_)
  have width := direct_frame_binary shape linear r hr
  simp [empty] at width

theorem labelFrame_regular {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    let c := Cycles.labelFrame (Direct.compileRaw (PacketBarrier.raw f))
    (c.flatten.map Prod.fst).Nodup ∧ ∀ r ∈ c,r.length = 2 := by
  unfold Cycles.labelFrame CNF.relabel Clause.relabel
  constructor
  · rw [← List.map_flatten,List.map_map]
    change ((toTwoCNF (Direct.compileRaw (PacketBarrier.raw f))).flatten.map
      (Cycles.port ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    exact (direct_frame_nodup shape linear).map (by
      intro a b eq
      unfold Cycles.port at eq
      omega)
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa using direct_frame_binary shape linear s hs

theorem raw_compile_shape (f : CNF Nat) : Shape (Direct.compileRaw f) := by
  intro r hr
  have count := Direct.compile_shape (extract f) r hr
  refine ⟨count.1.le,fun l hl => ⟨(count.2 l hl).le,?_⟩⟩
  obtain ⟨e,he,localRow⟩ := List.mem_flatMap.mp hr
  obtain ⟨_,ux,xy,yz⟩ := extracted_canonical he
  by_cases privateCase : Direct.privatePivot (extract f) e = true
  · rw [Direct.emit,ite_eq_left privateCase,Direct.projected,List.mem_singleton] at localRow
    subst r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> simp [Direct.test,parity,lits,xy.ne,(xy.trans yz).ne]
  · rw [Direct.emit,ite_eq_right privateCase,Direct.full] at localRow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at localRow
    rcases localRow with rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
      rcases hl with rfl | rfl <;> simp [Direct.test,parity,lits,ux.ne,yz.ne,(ux.trans xy).ne]

theorem cycle_equations_alone (edges : List ParityElimination.WidthTwo.SupportForest.Edge) :
    (Cycles.cycleBoard edges).Holds (fun _ => false) := by
  apply (Cycles.cycleBoard_exact _ _).mpr
  exact ⟨fun _ => false,fun _ _ => rfl⟩

theorem raw_cycles_exact {f : CNF Nat} (cover : PacketBarrier.recognized f = true) :
    let c := Direct.compileRaw f
    (∃ a, (Cycles.cycleBoard (supportEdges c)).Holds a ∧ (Cycles.labelFrame c).eval a = true) ↔
      f.Satisfiable :=
  (Cycles.prepare_sat (raw_compile_shape f)).trans (Direct.compileRaw_exact f cover)

theorem direct_cycles_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    let c := Direct.compileRaw (PacketBarrier.raw f)
    (∃ a, (Cycles.cycleBoard (supportEdges c)).Holds a ∧ (Cycles.labelFrame c).eval a = true) ↔
      f.NAESatisfiable :=
  (raw_cycles_exact (PacketBarrier.raw_recognized f shape)).trans (PacketBarrier.raw_sat f shape)

theorem raw_cycles_poly :
    ComputableInPolyTime (Cycles.prepare ∘ Direct.compileRaw) encCNF (encPair XORSAT.encoding encCNF) :=
  Cycles.prepare_poly.comp Direct.compileRaw_poly

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket
