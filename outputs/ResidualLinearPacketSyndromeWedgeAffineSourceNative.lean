import ResidualLinearPacketSyndromeWedgeAffineSource

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin.AffineRows (encEqn)

set_option maxHeartbeats 3000000
set_option maxRecDepth 13500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encClause N
private abbrev E := encPair N N
private abbrev W := encPair N E
private abbrev Ws := encList W
private abbrev Q := encPair encBoard Ws
private abbrev G := XORSAT.encoding
private abbrev T := encPair G Q
private abbrev V := encPair G W
private abbrev K := encOption encBoard
private abbrev I := encPair W K
private abbrev Is := encList I
private abbrev O := encOption B

private theorem xy_poly : ComputableInPolyTime xy W E :=
  (fst N E).prod (snd N E).fst'

private theorem xz_poly : ComputableInPolyTime xz W E :=
  (fst N E).prod (snd N E).snd'

private theorem yz_poly : ComputableInPolyTime yz W E := snd N E

private theorem trial_poly (b c : Bool) :
    ComputableInPolyTime (fun p : XORSAT.System × Wedge => trial p.1 p.2 b c) V B := by
  let w := snd G W
  let row (f : Wedge → Edge) (hf : ComputableInPolyTime f W E) (label : Bool) :=
    let pair := hf.comp w
    encAffineEquation_mk_polyTime N (cons' pair.fst' (cons' pair.snd' (const []))) (const label)
  exact XORSAT.computableInPolyTime_solve.comp
    (cons' (row xy xy_poly b) (cons' (row xz xz_poly c) (fst G W)))

theorem inspectOne_poly : ComputableInPolyTime inspectOne V K := by
  let w := snd G W
  let base := fst G W
  let check (f : Wedge → Edge) (hf : ComputableInPolyTime f W E) :=
    SourceSeeds.tests_poly.comp (base.prod (hf.comp w))
  let emit (f : Wedge → Edge) (hf : ComputableInPolyTime f W E) :=
    (optionSome encBoard).comp (cons' ((hf.comp w).prod (const (encOut := B) true)) (const []))
  exact (bool_not.comp (trial_poly false false)).ite' (const (some []))
    ((check xy xy_poly).ite' (emit xz xz_poly)
      ((check xz xz_poly).ite' (emit xy xy_poly) ((check yz yz_poly).ite' (emit xy xy_poly) (const none))))

theorem active_poly : ComputableInPolyTime active T G :=
  listAppend' (Contraction.equations_poly.comp (snd G Q).fst') (fst G Q)

private theorem inspected_poly : ComputableInPolyTime inspected T Is := by
  let env := encPair G Ws
  let w := snd env W
  let yes := inspectOne_poly.comp ((fst env W).fst'.prod w)
  let run := mapWithInput (f := fun (p : XORSAT.System × List Wedge) w => (w,inspectOne (p.1,w)))
    (snd G Ws) (w.prod yes)
  exact run.comp (active_poly.prod (snd G Q).snd')

private theorem gather_poly : ComputableInPolyTime Feedback.gather Is encBoard :=
  NAE.listFlatMap_poly (optionGetDWithInput (snd W K) (const []))

private theorem keep_poly : ComputableInPolyTime Feedback.keep Is Ws := by
  let no := (beq (snd W K) (const (encOut := K) none)).of_enc_eq
    (g := fun e : Wedge × Option Board => e.2.isNone) (fun e => by cases e.2 <;> rfl)
  exact (map (fst W K)).comp (filterWithInput (test := fun (_ : Feedback.Inspected) e => e.2.isNone)
    (id' (encIn := Is)) (no.comp (snd Is I)))

attribute [local irreducible] inspected Feedback.gather Feedback.keep in
theorem step_poly : ComputableInPolyTime step T T := by
  let out := snd T Is
  let ctx := fst T Is
  let added := listAppend' ctx.snd'.fst' (gather_poly.comp out)
  exact (ctx.fst'.prod (added.prod (keep_poly.comp out))).comp (id'.prod inspected_poly)

private theorem round_count (s : State) :
    (step s).2.1.length + (step s).2.2.length ≤ s.2.1.length + s.2.2.length := by
  have count (rs : Feedback.Inspected)
      (small : ∀ r ∈ rs, (r.2.getD []).length ≤ 1) :
      (Feedback.gather rs).length + (Feedback.keep rs).length ≤ rs.length := by
    induction rs with
    | nil => simp [Feedback.gather,Feedback.keep]
    | cons r rs ih =>
      rcases r with ⟨w,b⟩
      have tail := ih (fun row hr => small row (List.mem_cons_of_mem _ hr))
      have head := small (w,b) List.mem_cons_self
      cases b with
      | none =>
        simpa [Feedback.gather,Feedback.keep,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using Nat.succ_le_succ tail
      | some out =>
        simp only [Feedback.gather,Feedback.keep,List.flatMap_cons,List.filter_cons,List.length_cons,
          Option.getD_some,Option.isNone_some,Bool.false_eq_true,ite_false,List.length_append]
        change out.length ≤ 1 at head
        change (Feedback.gather rs).length + (Feedback.keep rs).length ≤ rs.length at tail
        change (out.length + (Feedback.gather rs).length) + (Feedback.keep rs).length ≤ rs.length + 1
        omega
  have pieces := count (inspected s) (by
    rintro ⟨w,b⟩ h
    cases b with
    | none => simp
    | some out =>
      rcases inspectOne_shape (inspected_mem.mp h).2 with rfl | rfl | rfl <;> simp)
  have hl : (inspected s).length = s.2.2.length := List.length_map _
  simp only [step,List.length_append]
  omega

private theorem step_names (s : State) : names (step s).2 ⊆ names s.2 := by
  intro v hv
  rcases List.mem_append.mp hv with hp | hw
  · obtain ⟨pin,used,inPin⟩ := List.mem_flatMap.mp hp
    rcases List.mem_append.mp used with prior | added
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨pin,prior,inPin⟩)
    · obtain ⟨⟨w,o⟩,hw,spent⟩ := List.mem_flatMap.mp added
      have read := inspected_mem.mp hw
      cases o with
      | none => simp at spent
      | some out =>
        change pin ∈ out at spent
        have source : v ∈ wedgeNames w := by
          rcases inspectOne_shape read.2 with empty | first | second
          · simp [empty] at spent
          · rw [first,List.mem_singleton] at spent
            subst pin
            simp only [edgeNames,xy,List.mem_cons,List.not_mem_nil,or_false] at inPin
            simp [wedgeNames,inPin.elim Or.inl (Or.inr ∘ Or.inl)]
          · rw [second,List.mem_singleton] at spent
            subst pin
            simp only [edgeNames,xz,List.mem_cons,List.not_mem_nil,or_false] at inPin
            simp [wedgeNames,inPin.elim Or.inl (Or.inr ∘ Or.inr)]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,read.1,source⟩)
  · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp hw
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,(step_sublist s).subset hw,used⟩)

theorem iterate_geometry (s : State) (n : Nat) :
    let t := (step^[n]) s
    t.1 = s.1 ∧ t.2.2.Sublist s.2.2 ∧
      t.2.1.length + t.2.2.length ≤ s.2.1.length + s.2.2.length ∧ names t.2 ⊆ names s.2 := by
  induction n with
  | zero => exact ⟨rfl,List.Sublist.refl _,le_rfl,fun _ h => h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1,(step_sublist _).trans ih.2.1,(round_count _).trans ih.2.2.1,
      fun _ hv => ih.2.2.2 (step_names _ hv)⟩

private def capacity (n : Nat) : Nat := 2*n+1 + (2*(n*(2*(6*n+4)+1))+1+n)

theorem iterate_bits (s : State) (n : Nat) : (T ((step^[n]) s)).length ≤ capacity (T s).length := by
  let t := (step^[n]) s
  let size := (T s).length
  have inv := iterate_geometry s n
  have head : (G t.1).length ≤ size := inv.1 ▸ length_le_encPair_left G Q s
  have orig : (Q s.2).length ≤ size := length_le_encPair_right G Q s
  have count : t.2.1.length ≤ size :=
    (Nat.le_add_right _ _).trans (inv.2.2.1.trans ((Feedback.count_le_bits _).trans orig))
  have pending := Feedback.query_bits inv.2.1 inv.2.2.2 count
  have bridge : 2 * (size * (2*(6*(Q s.2).length+4)+1)) + 1 + (Q s.2).length ≤
      2 * (size * (2*(6*size+4)+1)) + 1 + size := by gcongr
  rw [length_encPair,capacity]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ head) _) (pending.trans bridge)

theorem close_poly : ComputableInPolyTime close T T := by
  let base : PolyBounded (fun s : State => (T s).length) (fun s => (T s).length) := PolyBounded.self
  have frame := ((PolyBounded.const 2).mul (((PolyBounded.const 6).mul base).add (.const 4))).add (.const 1)
  have bound : PolyBounded (fun s : State => (T s).length) (fun s => capacity (T s).length) :=
    (((PolyBounded.const 2).mul base).add (.const 1)).add
      ((((PolyBounded.const 2).mul (base.mul frame)).add (.const 1)).add base)
  let fuel := (length_list W).comp (snd G Q).snd'
  exact iterate fuel id' step_poly bound (fun s n _ => iterate_bits s n)

private theorem decideClosed_poly : ComputableInPolyTime decideClosed T O := by
  let ws := (snd G Q).snd'
  have empty : ComputableInPolyTime (fun s : State => s.2.2.isEmpty) T B :=
    (beq ws (const (encOut := Ws) [])).of_enc_eq (fun s => by cases s.2.2 <;> rfl)
  exact (XORSAT.computableInPolyTime_solve.comp active_poly).ite'
    (empty.ite' (const (some true)) (const none)) (const (some false))

theorem solve_poly : ComputableInPolyTime solve T O := decideClosed_poly.comp close_poly

private theorem readClause_poly : ComputableInPolyTime readClause L W := by
  let read (i : Nat) := (EUThreeSAT.computableInPolyTime_literalAt i).fst'
  exact (read 0).prod ((read 1).prod (read 2))

private theorem parityRow_poly : ComputableInPolyTime parityRow W encEqn := by
  let ys := snd N E
  exact encAffineEquation_mk_polyTime N
    (cons' (fst N E) (cons' ys.fst' (cons' ys.snd' (const [])))) (const true)

theorem fromPositive_poly : ComputableInPolyTime fromPositive encCNF T :=
  ((map parityRow_poly).prod ((const (encOut := encBoard) []).prod id')).comp (map readClause_poly)

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_poly.comp (fromPositive_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource
