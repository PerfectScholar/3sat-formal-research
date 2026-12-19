import ResidualLinearPacketSyndromeNonzeroSpanBarrier

/-! A prescribed set of rows can be checked against the relaxed remainder on
its own labelled edges. No sum table for the other rows is required. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open NonzeroReflection

set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

namespace PartialCut

def reflectedLeft (m : Nat) (rs : List MarkedRow) : Blocks :=
  rs.map (fun r => reflectRow m r.pair.1)

private theorem span_intro {m : Nat} {vs : Options} {S : Submodule Bool (BitString m)}
    (each : ∀ w ∈ vs, ofList m w ∈ S) : span m vs ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact each _ (List.getElem_mem i.isLt)

private theorem read_in_edge_span {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (tracks : ∀ r ∈ rs, tracksRow t cols r) {r : MarkedRow} (hr : r ∈ rs)
    {w : Bits} (hw : w ∈ r.pair.1) : ofList t.length w ∈ span t.length ((support rs).map cols) := by
  have source := ((tracks r hr).1 w).mp hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with rfl | rfl | rfl
  · rw [read_zero]
    exact (span _ _).zero_mem
  · exact own_span _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩))
  · exact own_span _ (List.mem_map_of_mem (List.mem_flatMap.mpr
      ⟨r,hr,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))

theorem reflected_left_span {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (tracks : ∀ r ∈ rs, tracksRow t cols r) :
    span t.length (reflectedLeft t.length rs).flatten = span t.length ((support rs).map cols) := by
  let S := span t.length ((support rs).map cols)
  apply le_antisymm
  · apply span_intro
    intro w hw
    obtain ⟨row,hrow,chosen⟩ := List.mem_flatten.mp hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp chosen
    have batch (ws : Options) (sub : ws ⊆ r.pair.1) : (ws.map (ofList t.length)).sum ∈ S := by
      induction ws with
      | nil => exact S.zero_mem
      | cons x ws ih =>
        exact S.add_mem (read_in_edge_span tracks hr (sub List.mem_cons_self))
          (ih fun _ h => sub (List.mem_cons_of_mem x h))
    rw [ofList_listXor_pair,DensePair.xor_list_read]
    exact S.add_mem (read_in_edge_span tracks hr hv) (batch _ (fun _ h => h))
  · apply span_intro
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp he
    have belongs : cols e ∈ r.pair.1 :=
      ((tracks r hr).1 _).mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
    exact original_in_reflected_span ((tracks r hr).1 _ |>.mpr List.mem_cons_self) belongs
      (List.mem_map_of_mem (f := fun s => reflectRow t.length s.pair.1) hr)

private theorem append_total {m : Nat} (a b : List Edge) (cols : Edge → BitString m)
    (label : Labels) : total (a ++ b) cols label = total a cols label + total b cols label := by
  simp only [total,List.map_append,List.sum_append]

private theorem eq_of_add_zero {m : Nat} {x y : BitString m} (h : x + y = 0) : x = y := by
  calc
    x = (x + y) + y := by rw [add_assoc,FiberMass.vector_double,add_zero]
    _ = y := by rw [h,zero_add]

theorem partial_span_exact {m : Nat} {fixed free : List Edge} {cols : Edge → Bits}
    (distinct : (fixed ++ free).Nodup)
    (presents : Presents (fixed ++ free) (fun e => ofList m (cols e))) (label : Labels) :
    total fixed (fun e => ofList m (cols e)) label ∈ span m (free.map cols) ↔
      ∃ p, Realizes fixed label p := by
  classical
  let read := fun e => ofList m (cols e)
  have nd := List.nodup_append.mp distinct
  rw [lspan_total nd.2.1]
  constructor
  · rintro ⟨rest,agrees⟩
    let joined : Labels := fun e => if e ∈ fixed then label e else rest e
    have first : ∀ e ∈ fixed, joined e = label e := fun e he => ite_eq_left he
    have last : ∀ e ∈ free, joined e = rest e := fun e he =>
      ite_eq_right (fun both => nd.2.2 e both e he rfl)
    have zero : total (fixed ++ free) read joined = 0 := by
      rw [append_total,total_congr first,total_congr last,agrees,FiberMass.vector_double]
    obtain ⟨p,hp⟩ := (presents joined).mp zero
    exact ⟨p,fun e he => (hp e (List.mem_append_left _ he)).trans (first e he)⟩
  · rintro ⟨p,hp⟩
    let all := edgeBit p
    have zero := (presents all).mpr ⟨p,fun _ _ => rfl⟩
    rw [append_total,total_congr hp] at zero
    exact ⟨all,(eq_of_add_zero zero).symm⟩

theorem reserved_rows_span_exact {t : Bits} {fixed free : List MarkedRow} {cols : Edge → Bits}
    (tracks : Tracks t (fixed ++ free) cols) (label : Labels) :
    total (support fixed) (fun e => ofList t.length (cols e)) label ∈
        span t.length (reflectedLeft t.length free).flatten ↔
      ∃ p, Realizes (support fixed) label p := by
  have eq : support (fixed ++ free) = support fixed ++ support free := List.flatMap_append ..
  have each : ∀ r ∈ free, tracksRow t cols r :=
    fun r hr => tracks.rows r (List.mem_append_right _ hr)
  rw [reflected_left_span each]
  exact partial_span_exact (eq ▸ tracks.distinct) (eq ▸ tracks.cut) label

abbrev Board := List (Edge × Bool)
abbrev encBoard := encList (encPair (encPair encNat encNat) encBool)

def equations (board : Board) : XORSAT.System :=
  board.map (fun b => ⟨[b.1.1,b.1.2],b.2⟩)

def check (board : Board) : Bool := XORSAT.solve (equations board)

theorem check_exact (board : Board) :
    check board = true ↔ ∃ p : Potential, ∀ b ∈ board, edgeBit p b.1 = b.2 := by
  simp only [check,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,equations,AffineSystem.Holds,
    List.forall_mem_map,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Bool.add_eq_xor,edgeBit]

theorem check_poly : ComputableInPolyTime check encBoard encBool := by
  let E := encPair encNat encNat
  let ed := fst E encBool
  let flag := snd E encBool
  let names := cons' ed.fst' (cons' ed.snd' (const ([] : List Nat)))
  exact XORSAT.computableInPolyTime_solve.comp (map (encAffineEquation_mk_polyTime encNat names flag))

theorem check_support (edges : List Edge) (label : Labels) :
    check (edges.map (fun e => (e,label e))) = true ↔ ∃ p, Realizes edges label p := by
  simp only [check_exact,List.forall_mem_map,Realizes]

theorem check_reserved_rows {t : Bits} {fixed free : List MarkedRow} {cols : Edge → Bits}
    (tracks : Tracks t (fixed ++ free) cols) (label : Labels) :
    check ((support fixed).map (fun e => (e,label e))) = true ↔
      total (support fixed) (fun e => ofList t.length (cols e)) label ∈
        span t.length (reflectedLeft t.length free).flatten :=
  (check_support _ _).trans (reserved_rows_span_exact tracks label).symm

theorem check_forest {edges : List Edge} (forest : Forest edges) (label : Labels) :
    check (edges.map (fun e => (e,label e))) = true :=
  (check_support edges label).mpr (forest_realizes forest label)

end PartialCut

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
