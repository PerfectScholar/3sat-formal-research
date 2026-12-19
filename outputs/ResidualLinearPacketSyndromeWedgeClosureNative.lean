import ResidualLinearPacketSyndromeWedgeClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Contraction (Table)

set_option maxHeartbeats 2500000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Pin := encPair E B
private abbrev W := encPair N E
private abbrev Ws := encList W
private abbrev Q := encPair encBoard Ws
private abbrev O := encOption encBool
private abbrev T := encList (encPair N (encPair N B))
private abbrev A := encPair W (encOption encBoard)
private abbrev As := encList A

theorem inspect_poly : ComputableInPolyTime inspect Q As := by
  let env := encPair T Ws
  let w := snd env W
  let result := collapse_poly.comp (signature_poly.comp ((fst env W).fst'.prod w))
  have walk : ComputableInPolyTime
      (fun p : Table × List Wedge => p.2.map (fun w => (w,collapse (signature p.1 w)))) env As :=
    mapWithInput (f := fun (p : Table × List Wedge) w => (w,collapse (signature p.1 w)))
      (snd T Ws) (w.prod result)
  let frame := Contraction.table_poly.comp (names_poly.prod (fst encBoard Ws))
  exact walk.comp (frame.prod (snd encBoard Ws))

private theorem gather_poly : ComputableInPolyTime gather As encBoard :=
  CanonicalResidual.NAE.listFlatMap_poly
    (optionGetDWithInput (snd W (encOption encBoard)) (const []))

private theorem keep_poly : ComputableInPolyTime keep As Ws := by
  let pr := snd As A
  have isNone : ComputableInPolyTime (fun a : Wedge × Option Board => a.2.isNone) A B :=
    (beq (snd W (encOption encBoard)) (const (encOut := encOption encBoard) none)).of_enc_eq
      (fun a => by cases a.2 <;> rfl)
  let survivors := filterWithInput (test := fun (_ : Inspected) a => a.2.isNone)
    (id' (encIn := As)) (isNone.comp pr)
  exact (map (fst W (encOption encBoard))).comp survivors

attribute [local irreducible] inspect gather keep in
theorem step_poly : ComputableInPolyTime step Q Q := by
  let inout := encPair encBoard As
  let tagged := snd encBoard As
  have apply : ComputableInPolyTime
      (fun p : Board × Inspected => (p.1 ++ gather p.2,keep p.2)) inout Q :=
    (listAppend' (fst encBoard As) (gather_poly.comp tagged)).prod (keep_poly.comp tagged)
  exact apply.comp ((fst encBoard Ws).prod inspect_poly)

theorem lookup_supported {ns : List Nat} {pins : Board} {v : Nat} (used : v ∈ ns) :
    (Contraction.lookup (Contraction.table ns pins) v).1 ∈ ns := by
  rw [Contraction.table_read used,Contraction.data]
  unfold Contraction.rep
  cases h : Contraction.candidates ns (Contraction.graph pins) v with
  | nil => simpa only [h,List.headD_nil] using used
  | cons root rest =>
    have present : root ∈ Contraction.candidates ns (Contraction.graph pins) v := by
      rw [h]
      exact List.mem_cons_self
    exact (List.mem_filter.mp present).1

private theorem added_supported (q : Query) {e : Edge × Bool} (used : e ∈ gather (inspect q)) :
    e.1.1 ∈ names q ∧ e.1.2 ∈ names q := by
  obtain ⟨⟨w,b⟩,tag,he⟩ := List.mem_flatMap.mp used
  obtain ⟨hu,rfl⟩ := inspect_mem.mp tag
  let ps := Contraction.table (names q) q.1
  cases h : collapse (signature ps w) with
  | none =>
    change e ∈ (collapse (signature ps w)).getD [] at he
    simp [h] at he
  | some out =>
    change e ∈ (collapse (signature ps w)).getD [] at he
    rw [h,Option.getD_some] at he
    have inNames {v : Nat} (inside : v ∈ wedgeNames w) : v ∈ names q :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hu,inside⟩)
    have first := lookup_supported (pins := q.1) (inNames (v := w.1) (by simp [wedgeNames]))
    have second := lookup_supported (pins := q.1) (inNames (v := w.2.1) (by simp [wedgeNames]))
    have third := lookup_supported (pins := q.1) (inNames (v := w.2.2) (by simp [wedgeNames]))
    rcases collapse_shape h with empty | xy | xz
    · simp [empty] at he
    · rw [xy,need,List.mem_singleton] at he
      rw [he]
      exact ⟨first,second⟩
    · rw [xz,need,List.mem_singleton] at he
      rw [he]
      exact ⟨first,third⟩

theorem step_names (q : Query) : names (step q) ⊆ names q := by
  intro v hv
  rcases List.mem_append.mp hv with pin | row
  · obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp pin
    rcases List.mem_append.mp he with old | added
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,old,hv⟩)
    · have ends := added_supported q added
      simp only [edgeNames,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact ends.1
      · exact ends.2
  · obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp row
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,(keep_sublist q).subset hw,hv⟩)

theorem rounds_geometry (q : Query) (n : Nat) :
    let out := (step^[n]) q
    out.2.Sublist q.2 ∧ out.1.length + out.2.length ≤ q.1.length + q.2.length ∧
      names out ⊆ names q := by
  induction n with
  | zero => exact ⟨List.Sublist.refl _,le_rfl,fun _ h => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(keep_sublist _).trans ih.1,(step_count _).trans ih.2.1,
      fun _ hv => ih.2.2 (step_names _ hv)⟩

private theorem original_name_bits {q : Query} {v : Nat} (vUsed : v ∈ names q) :
    (N v).length ≤ (Q q).length := by
  rcases List.mem_append.mp vUsed with pin | wedge
  · obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp pin
    have localSize := (length_le_encList_of_mem Pin he).trans (length_le_encPair_left encBoard Ws q)
    simp only [length_encPair] at localSize ⊢
    simp only [edgeNames,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> omega
  · obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp wedge
    have localSize := (length_le_encList_of_mem W hw).trans (length_le_encPair_right encBoard Ws q)
    simp only [length_encPair] at localSize ⊢
    simp only [wedgeNames,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega

theorem query_bits {q st : Query} (sub : st.2.Sublist q.2)
    (supported : names st ⊆ names q) {count : Nat} (bound : st.1.length ≤ count) :
    (Q st).length ≤ 2 * (count * (2 * (6*(Q q).length+4) + 1)) + 1 + (Q q).length := by
  let l := (Q q).length
  have pending := (length_encList_sublist W sub).trans (length_le_encPair_right encBoard Ws q)
  have entry (e : Edge × Bool) (he : e ∈ st.1) : (Pin e).length ≤ 6*l+4 := by
    have contains (v : Nat) (hv : v ∈ edgeNames e.1) : v ∈ names q :=
      supported (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hv⟩))
    have x := original_name_bits (contains e.1.1 (by simp [edgeNames]))
    have y := original_name_bits (contains e.1.2 (by simp [edgeNames]))
    change (N e.1.1).length ≤ l at x
    change (N e.1.2).length ≤ l at y
    simp only [length_encPair,encBool_apply,List.length_singleton]
    omega
  have board := (length_encList_le Pin st.1 entry).trans (Nat.mul_le_mul_right _ bound)
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 board) 1) pending

theorem count_le_bits (q : Query) : q.1.length + q.2.length ≤ (Q q).length := by
  have initialPins := length_le_length_encList Pin q.1
  have initialWedges := length_le_length_encList W q.2
  change q.1.length ≤ (encBoard q.1).length at initialPins
  change q.2.length ≤ (Ws q.2).length at initialWedges
  rw [length_encPair]
  omega

private def capacity (n : Nat) : Nat := 2 * (n * (2 * (6*n+4) + 1)) + 1 + n

theorem rounds_bits (q : Query) (n : Nat) :
    (Q ((step^[n]) q)).length ≤ capacity (Q q).length := by
  have inv := rounds_geometry q n
  exact query_bits inv.1 inv.2.2 ((Nat.le_add_right _ _).trans (inv.2.1.trans (count_le_bits q)))

theorem close_poly : ComputableInPolyTime close Q Q := by
  let input : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length) := PolyBounded.self
  have entry := ((PolyBounded.const 6).mul input).add (.const 4)
  have frame := ((PolyBounded.const 2).mul entry).add (.const 1)
  have bound : PolyBounded (fun q : Query => (Q q).length) (fun q => capacity (Q q).length) :=
    (((PolyBounded.const 2).mul (input.mul frame)).add (.const 1)).add input
  exact iterate ((length_list W).comp (snd encBoard Ws)) id' step_poly bound
    (fun q n _ => rounds_bits q n)

theorem solve_poly : ComputableInPolyTime solve Q O :=
  attempt_poly.comp close_poly

attribute [local irreducible] solve menusFor in
theorem solveCNF_poly : ComputableInPolyTime solveCNF (encPair encCNF encBoard) O := by
  unfold solveCNF fromCNF
  let rows := (map fromMenu_poly).comp (menusFor_poly.comp (fst encCNF encBoard))
  exact solve_poly.comp ((snd encCNF encBoard).prod rows)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback
