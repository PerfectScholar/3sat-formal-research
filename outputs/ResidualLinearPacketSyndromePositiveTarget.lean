import ResidualLinearPacketSyndromeCutKernel
import ResidualLinearPacketSyndromePositiveMenus
import ResidualLinearPacketSyndromeFanoCompile

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open SpanQuotient

set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

private theorem project_left_nodup (m : Nat) (code : Program) (ps : List DensePair.Pair) :
    ∀ p ∈ PairClosure.projectPairs m code ps,p.1.Nodup := by
  intro p used
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
  exact List.nodup_eraseDupsBy_eq _

private theorem close_left_nodup (q : Mixed) : ∀ p ∈ (PairClosure.close q).2.1,p.1.Nodup := by
  have iterated (n : Nat) : ∀ p ∈ ((PairClosure.step^[n]) (PairClosure.regularize q)).2.1,p.1.Nodup := by
    induction n with
    | zero => exact project_left_nodup _ _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply',PairClosure.step]
      split
      · exact ih
      · exact project_left_nodup _ _ _
  exact iterated _

theorem quiet_row_perm {t : Bits} {cols : Edge → Bits} {r : MarkedRow}
    (track : tracksRow t cols r) (unique : r.pair.1.Nodup) (quiet : DensePair.dense t.length r.pair = false) :
    r.pair.1.Perm [zeroWord t,cols r.menu.1.1,cols r.menu.2.1] := by
  let triple := [zeroWord t,cols r.menu.1.1,cols r.menu.2.1]
  have inside : r.pair.1 ⊆ triple := fun w hw => (track.1 w).mp hw
  obtain ⟨xs,perm,subset⟩ := List.subperm_of_subset unique inside
  have nonempty : r.pair.1 ≠ [] := by
    intro empty
    have here := (track.1 (zeroWord t)).mpr List.mem_cons_self
    rw [empty] at here
    exact List.not_mem_nil here
  have long : 3 ≤ r.pair.1.length := by
    by_contra! short
    have upper : r.pair.1.length ≤ 2 := by omega
    have test := DensePair.dense_short_neutral t.length nonempty upper (zeroWord t)
    have pairEq : r.pair = (r.pair.1,[zeroWord t]) := Prod.ext (by rfl) track.2
    rw [← pairEq,quiet] at test
    contradiction
  have count : xs.length = triple.length := by
    apply Nat.le_antisymm subset.length_le
    rw [perm.length_eq]
    exact long
  rw [subset.eq_of_length count] at perm
  exact perm.symm

private theorem options_read {t : Bits} {rs : List MarkedRow} {cols : Edge → Bits}
    (tracks : ∀ r ∈ rs, tracksRow t cols r)
    (pairs : ∀ r ∈ rs,r.pair.1.Perm [zeroWord t,cols r.menu.1.1,cols r.menu.2.1]) :
    (((DensePair.unpack (rs.map MarkedRow.pair)).flatten).map (ofList t.length)).sum =
      total (support rs) (fun e => ofList t.length (cols e)) (fun _ => true) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have right := (tracks r List.mem_cons_self).2
    have tails := ih
      (fun a ha => tracks a (List.mem_cons_of_mem _ ha))
      (fun a ha => pairs a (List.mem_cons_of_mem _ ha))
    have left : (r.pair.1.map (ofList t.length)).sum =
        ofList t.length (cols r.menu.1.1) + ofList t.length (cols r.menu.2.1) := by
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,read_zero,zero_add,add_zero]
        using ((pairs r List.mem_cons_self).map (ofList t.length)).sum_eq
    change ((r.pair.1 ++ (r.pair.2 ++ (DensePair.unpack (rs.map MarkedRow.pair)).flatten)).map
      (ofList t.length)).sum = _
    simp only [List.map_append,List.sum_append,left,right,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,read_zero,zero_add,tails]
    change (ofList t.length (cols r.menu.1.1) + ofList t.length (cols r.menu.2.1)) +
      total (support rs) _ _ =
        (true : Bool) • ofList t.length (cols r.menu.1.1) +
          ((true : Bool) • ofList t.length (cols r.menu.2.1) + total (support rs) _ _)
    simp only [← Bool.one_eq_true,one_smul,add_assoc]

def targetFromBlocks (m : Nat) (bs : Blocks) : Bits := listXor m bs.flatten

theorem targetFromBlocks_poly :
    ComputableInPolyTime (fun p : Nat × Blocks => targetFromBlocks p.1 p.2)
      (encPair encUnary encBlocks) encBits :=
  bitsXorWithInput (fst encUnary encBlocks) ((flatten encBits).comp (snd encUnary encBlocks))

theorem positive_target_from_blocks {ms : Menus} (distinct : (allEdges ms).Nodup)
    (positive : PositiveMenus ms) :
    let q := Closure.closed ms
    q.1 = targetFromBlocks q.1.length q.2 := by
  let out := PairClosure.close (Closure.staged ms)
  obtain ⟨rs,cols,eq,_,tracks,withSum⟩ := close_tracks_with_sum distinct
  have out_eq : out = unmark out.1 rs := eq
  have stable := (PairClosure.quiet_iff out).mp (PairClosure.close_quiet (Closure.staged ms))
  have unique := close_left_nodup (Closure.staged ms)
  have shape (r : MarkedRow) (hr : r ∈ rs) :
      r.pair.1.Perm [zeroWord out.1,cols r.menu.1.1,cols r.menu.2.1] := by
    have used : r.pair ∈ out.2.1 := by
      rw [out_eq]
      exact List.mem_map_of_mem hr
    exact quiet_row_perm (tracks.rows r hr) (unique _ used) (stable _ used)
  have eqSum := options_read tracks.rows shape
  let unpacked := DensePair.unpack (rs.map MarkedRow.pair)
  have bits : (Closure.closed ms).2 = unpacked := by
    change (PairClosure.asInstance out).2 = unpacked
    rw [out_eq]
    simp only [PairClosure.asInstance,unmark,List.append_nil,unpacked]
  change out.1 = targetFromBlocks out.1.length (Closure.closed ms).2
  rw [bits]
  have total : ofList out.1.length out.1 =
      ofList out.1.length (targetFromBlocks out.1.length unpacked) := by
    calc
      _ = _ := withSum positive
      _ = _ := eqSum.symm
      _ = _ := (DensePair.xor_list_read _ _).symm
  exact (ofFn_ofList rfl).symm.trans
    ((congrArg List.ofFn total).trans (ofFn_ofList (length_listXor ..)))

theorem cnf_target_from_blocks (f : CNF Nat) :
    let q := Closure.closed (menusFor f)
    q.1 = targetFromBlocks q.1.length q.2 := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact positive_target_from_blocks nd (menusFor_positive f)

theorem cnf_equal_blocks_equal_output {f g : CNF Nat}
    (width : (Closure.closed (menusFor f)).1.length = (Closure.closed (menusFor g)).1.length)
    (blocks : (Closure.closed (menusFor f)).2 = (Closure.closed (menusFor g)).2) :
    Closure.closed (menusFor f) = Closure.closed (menusFor g) := by
  apply Prod.ext _ blocks
  calc
    _ = _ := cnf_target_from_blocks f
    _ = _ := by rw [width,blocks]
    _ = _ := (cnf_target_from_blocks g).symm

theorem cnf_equal_upper_and_blocks_equal_output {f g : CNF Nat}
    (upper : DemandEnvelope.upper (Closure.closed (menusFor f)) =
      DemandEnvelope.upper (Closure.closed (menusFor g)))
    (blocks : (Closure.closed (menusFor f)).2 = (Closure.closed (menusFor g)).2) :
    Closure.closed (menusFor f) = Closure.closed (menusFor g) := by
  have width := congrArg List.length upper
  simp only [DemandEnvelope.upper_length] at width
  exact cnf_equal_blocks_equal_output width blocks

theorem cnf_image_excludes_fano_menus (f : CNF Nat) (flip : Bool) :
    Closure.closed (menusFor f) ≠ Closure.closed (FanoMenus.menus flip) := by
  intro same
  have recovered := cnf_target_from_blocks f
  have missing : (Closure.closed (FanoMenus.menus flip)).1 ≠
      targetFromBlocks (Closure.closed (FanoMenus.menus flip)).1.length
        (Closure.closed (FanoMenus.menus flip)).2 := by
    rw [FanoMenus.closed_tables]
    cases flip <;> decide +kernel
  rw [same] at recovered
  exact missing recovered

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
