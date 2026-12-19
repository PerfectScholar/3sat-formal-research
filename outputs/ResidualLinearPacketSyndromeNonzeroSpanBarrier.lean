import ResidualLinearPacketSyndromeNonzeroReflection

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open NonzeroReflection

set_option maxHeartbeats 2200000

theorem original_in_reflected_span {t : Bits} {row : Options} {others : Blocks}
    {w : Bits} (neutral : zeroWord t ∈ row) (used : w ∈ row)
    (inside : reflectRow t.length row ∈ others) : ofList t.length w ∈ span t.length others.flatten := by
  let offset := listXor t.length row
  have contains (x : Bits) (hx : x ∈ row) :
      ofList t.length (listXor t.length [x,offset]) ∈ span t.length others.flatten :=
    own_span _ (List.mem_flatten.mpr ⟨_,inside,List.mem_map_of_mem hx⟩)
  have sum := (span t.length others.flatten).add_mem (contains w used) (contains (zeroWord t) neutral)
  rw [ofList_listXor_pair,ofList_listXor_pair,read_zero,zero_add,add_assoc,FiberMass.vector_double,
    add_zero] at sum
  exact sum

private theorem total_in_span {m : Nat} {edges : List Edge} {cols : Edge → BitString m}
    {vs : Options} (each : ∀ e ∈ edges, cols e ∈ span m vs) (label : Labels) :
    total edges cols label ∈ span m vs := by
  unfold total
  induction edges with
  | nil => exact (span m vs).zero_mem
  | cons e es ih =>
    exact (span m vs).add_mem ((span m vs).smul_mem _ (each e List.mem_cons_self))
      (ih fun d hd => each d (List.mem_cons_of_mem e hd))

private theorem wedge_span {t : Bits} {left right : List MarkedRow} {r : MarkedRow}
    {cols : Edge → Bits} (tracks : Tracks t (left ++ r :: right) cols)
    {i j k : Nat} (ij : i < j) (jk : j < k) (menu : r.menu = (((i,j),true),((i,k),true)))
    {others : Blocks} (contains : ∀ s ∈ left ++ right, reflectRow t.length s.pair.1 ∈ others)
    (sb tb : Bool) :
    sb • ofList t.length (cols (i,j)) + tb • ofList t.length (cols (i,k)) ∈
      span t.length others.flatten := by
  let p : Potential := fun v => if v = j then sb else if v = k then tb else false
  let label : Labels := edgeBit p
  let read := fun e => ofList t.length (cols e)
  have ij' : i ≠ j := Nat.ne_of_lt ij
  have ik : i ≠ k := Nat.ne_of_lt (ij.trans jk)
  have kj : k ≠ j := (Nat.ne_of_lt jk).symm
  have first : label (i,j) = sb := by simp [label,edgeBit,p,ij',ik]
  have second : label (i,k) = tb := by simp [label,edgeBit,p,ij',ik,kj]
  have zero := (tracks.cut label).mpr ⟨p,fun _ _ => rfl⟩
  have split : total (support (left ++ r :: right)) read label =
      (sb • read (i,j) + tb • read (i,k)) + total (support (left ++ right)) read label := by
    simp only [support,List.flatMap_append,List.flatMap_cons,endpoints,menu,total,List.map_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.sum_append,add_zero,first,second]
    abel
  have rest : total (support (left ++ right)) read label ∈ span t.length others.flatten := by
    apply total_in_span _ label
    intro e he
    obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp he
    have here : s ∈ left ++ r :: right := by
      rcases List.mem_append.mp hs with hl | hr
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    have opts := (tracks.rows s here).1
    have used : cols e ∈ s.pair.1 := by
      apply (opts _).mpr
      rcases List.mem_cons.mp he with e₁ | e₂
      · simp [e₁]
      · have eq : e = s.menu.2.1 := List.mem_singleton.mp e₂
        simp [eq]
    exact original_in_reflected_span ((opts _).mpr List.mem_cons_self) used (contains s hs)
  rw [split] at zero
  have same : sb • read (i,j) + tb • read (i,k) = total (support (left ++ right)) read label := by
    calc
      _ = ((sb • read (i,j) + tb • read (i,k)) + total (support (left ++ right)) read label) +
          total (support (left ++ right)) read label := by
        rw [add_assoc,FiberMass.vector_double,add_zero]
      _ = _ := by rw [zero,zero_add]
  exact same.symm ▸ rest

private theorem wedge_filter_identity {t : Bits} {left right : List MarkedRow} {r : MarkedRow}
    {cols : Edge → Bits} (tracks : Tracks t (left ++ r :: right) cols)
    {i j k : Nat} (ij : i < j) (jk : j < k) (menu : r.menu = (((i,j),true),((i,k),true)))
    {others : Blocks} (contains : ∀ s ∈ left ++ right, reflectRow t.length s.pair.1 ∈ others) :
    restrictRow (listXor t.length []) others (reflectRow t.length r.pair.1) =
      reflectRow t.length r.pair.1 := by
  have here : r ∈ left ++ r :: right := List.mem_append_right _ List.mem_cons_self
  let S := span t.length others.flatten
  have a : ofList t.length (cols (i,j)) ∈ S := by
    simpa only [← Bool.one_eq_true,← Bool.zero_eq_false,one_smul,zero_smul,add_zero] using
      wedge_span tracks ij jk menu contains true false
  have b : ofList t.length (cols (i,k)) ∈ S := by
    simpa only [← Bool.one_eq_true,← Bool.zero_eq_false,one_smul,zero_smul,zero_add] using
      wedge_span tracks ij jk menu contains false true
  have originals (w : Bits) (hw : w ∈ r.pair.1) : ofList t.length w ∈ S := by
    have mem := ((tracks.rows r here).1 w).mp hw
    simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h | h | h
    · rw [h,read_zero]
      exact S.zero_mem
    · rw [h]
      exact a
    · rw [h]
      exact b
  have batch (ws : Options) (sub : ws ⊆ r.pair.1) : (ws.map (ofList t.length)).sum ∈ S := by
    induction ws with
    | nil => exact S.zero_mem
    | cons w ws ih =>
      exact S.add_mem (originals w (sub List.mem_cons_self))
        (ih fun _ h => sub (List.mem_cons_of_mem w h))
  have offset : ofList t.length (listXor t.length r.pair.1) ∈ S := by
    rw [DensePair.xor_list_read]
    exact batch _ (fun _ h => h)
  have empty : ofList t.length (listXor t.length []) = 0 := by
    rw [DensePair.xor_list_read]
    rfl
  apply List.filter_eq_self.mpr
  intro w hw
  rw [inSpan_exact,length_listXor,length_listXor,ofList_listXor_pair,empty,add_zero]
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  rw [ofList_listXor_pair]
  exact S.add_mem (originals v hv) offset

theorem reflectCNF_span_test_inert (f : CNF Nat) :
    let q := reflectCNF f
    ∃ rs : List MarkedRow, q.2 =
      (DensePair.unpack (rs.map MarkedRow.pair)).map (reflectRow q.1.length) ∧
      ∀ left r right, rs = left ++ r :: right →
        ∀ others : Blocks, (∀ s ∈ left ++ right, reflectRow q.1.length s.pair.1 ∈ others) →
        restrictRow q.1 others (reflectRow q.1.length r.pair.1) = reflectRow q.1.length r.pair.1 := by
  dsimp only [reflectCNF,reflect,Closure.closed,PairClosure.asInstance]
  set out := PairClosure.close (Closure.staged (menusFor f))
  simp only [length_listXor]
  obtain ⟨rs,cols,inst,origin,tracks⟩ := cnf_closed_cut_kernel f
  refine ⟨rs,?_,?_⟩
  · have bits := congrArg Prod.snd inst
    dsimp only [Closure.closed,PairClosure.asInstance,unmark] at bits
    rw [bits,List.append_nil]
  · intro left r right eq others contains
    rw [eq] at tracks origin
    have present : r.menu ∈ menusFor f :=
      origin.subset (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨i,j,k,ij,jk,menu⟩ := menusFor_positive_wedges f r.menu present
    exact wedge_filter_identity tracks ij jk menu contains

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
