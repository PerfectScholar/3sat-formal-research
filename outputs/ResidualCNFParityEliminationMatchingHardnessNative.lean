import ResidualCNFParityEliminationMatchingHardness

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryBankHull.Barrier (prepare_shape)

set_option maxHeartbeats 3000000
set_option maxRecDepth 9500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair U U
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R U
private abbrev W := encPair L U
private abbrev O := encPair E L
private abbrev Os := encList O
private abbrev Q := encParityRow
private abbrev P := encParityCNF

theorem support_poly : ComputableInPolyTime support E encSupportNames := by
  let index := unary_to_binary.comp (fst U U)
  let base := binary_mul' (const 3) index
  let one := binary_add' base (const 1)
  let two := binary_add' base (const 2)
  let left := cons' base (cons' one (const ([] : List Nat)))
  let mid := cons' base (cons' two (const ([] : List Nat)))
  let right := cons' one (cons' two (const ([] : List Nat)))
  let low := decide_eq' (snd U U) (const 0)
  let high := decide_eq' (snd U U) (const 1)
  have compute := low.ite left (high.ite mid right)
  exact compute.of_enc_eq (fun p => by
    by_cases a : p.2 = 0 <;> by_cases b : p.2 = 1 <;> simp [support,Function.comp_apply,a,b])

theorem row_poly : ComputableInPolyTime (fun p : Slot × Slot => row p.1 p.2) (encPair E E) Q := by
  let left := (support_poly.comp (fst E E)).prod (const (encOut := B) true)
  let right := (support_poly.comp (snd E E)).prod (const (encOut := B) true)
  exact cons' left (cons' right (const ([] : List ParityLiteral)))

private theorem triangle_poly : ComputableInPolyTime triangleRows U P := by
  let pair (c d : Nat) :=
    row_poly.comp ((id'.prod (const (encOut := U) c)).prod (id'.prod (const (encOut := U) d)))
  exact cons' (pair 0 1) (cons' (pair 0 2) (cons' (pair 1 2) (const ([] : ParityCNF))))

theorem occurrences_poly : ComputableInPolyTime occurrences C Os := by
  let ctx := fst D W
  let l := snd D W
  let put := (ctx.snd'.prod l.snd').prod l.fst'
  have rowOptions := mapWithInput (f := fun (d : Clause Nat × Nat) l => ((d.2,l.2),l.1))
    ((zipIdx L).comp (fst R U)) put
  have compute := flatMapWithInput (f := fun (_ : CNF Nat) (d : Clause Nat × Nat) =>
    d.1.zipIdx.map (fun (l : Literal Nat × Nat) => ((d.2,l.2),l.1))) (zipIdx R) (rowOptions.comp (snd C D))
  exact compute.of_enc_eq (fun _ => by unfold occurrences; rfl)

private theorem opposite_poly :
    ComputableInPolyTime (fun p : Occurrence × Occurrence => opposite p.1 p.2) (encPair O O) B := by
  let a := fst O O
  let b := snd O O
  let order := unary_lt' a.fst'.fst' b.fst'.fst'
  let same := beq a.snd'.fst' b.snd'.fst'
  let diff := bool_not.comp (beq a.snd'.snd' b.snd'.snd')
  exact bool_and' (bool_and' order same) diff

private theorem cross_poly : ComputableInPolyTime cross C P := by
  let data := encPair Os O
  let ctx := fst data O
  let atPos := snd data O
  have filterOpp := filterWithInput (test := fun (p : List Occurrence × Occurrence) q => opposite p.2 q)
    (fst Os O) (opposite_poly.comp (ctx.snd'.prod atPos))
  have per := mapWithInput (f := fun (p : List Occurrence × Occurrence) (q : Occurrence) => row p.2.1 q.1)
    filterOpp (row_poly.comp (ctx.snd'.fst'.prod atPos.fst'))
  have compute := (flatMapWithInput
    (f := fun (ps : List Occurrence) p => (ps.filter (opposite p)).map fun q => row p.1 q.1)
    id' per).comp occurrences_poly
  exact compute.of_enc_eq (fun _ => by unfold cross; rfl)

theorem emit_poly : ComputableInPolyTime emit C P := by
  have triangleList := CanonicalResidual.NAE.listFlatMap_poly (triangle_poly.comp (snd R U))
  have compute := listAppend' cross_poly (triangleList.comp (zipIdx R))
  exact compute.of_enc_eq (fun _ => by unfold emit; rfl)

def padding : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],[(0,true),(5,true),(6,true)]]

def padded (f : CNF Nat) : CNF Nat := padding ++ f.relabel (·+7)

theorem padded_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (padded f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with preRows | rest
  · exact of_decide_eq_true (List.all_eq_true.mp
      (show padding.all (fun x => decide x.IsExactThreeDistinct) = true by decide +kernel) r preRows)
  · obtain ⟨src,seen,rfl⟩ := List.mem_map.mp rest
    have prop := shape src seen
    refine ⟨by simpa [Clause.relabel] using prop.1,?_⟩
    simp only [Clause.relabel,List.map_map,Function.comp_def]
    have renamed := prop.2.map (f := fun v : Nat => v+7) (fun _ _ same => Nat.add_right_cancel same)
    simpa [List.map_map,Function.comp_def] using renamed

theorem padded_sat (f : CNF Nat) : (padded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have tail := (Bool.and_eq_true_iff.mp (show (padding.eval a && (f.relabel (·+7)).eval a) = true by
      simpa [padded,CNF.eval_append] using model)).2
    exact ⟨a ∘ (·+7),by simpa [CNF.eval_relabel] using tail⟩
  · rintro ⟨a,model⟩
    let b (v : Nat) : Bool := if v < 7 then true else a (v-7)
    have pre : padding.eval b = true := by
      simp [padding,b,CNF.eval_cons,Clause.eval_cons,Literal.eval]
    have eq : b ∘ (·+7) = a := by
      funext v
      change (if v+7 < 7 then true else a (v+7-7)) = a v
      rw [ite_eq_right (by omega),Nat.add_sub_cancel]
    exact ⟨b,by simp [padded,CNF.eval_append,CNF.eval_relabel,pre,eq,model]⟩

theorem padded_poly : ComputableInPolyTime padded C C := by
  let shift := binary_add' (id' (encIn := N)) (const 7)
  let literal := (shift.comp (fst N B)).prod (snd N B)
  have relabeled := map (map literal)
  have compute := listAppend' (const (encOut := C) padding) relabeled
  exact compute.of_enc_eq (fun _ => by unfold padded; rfl)

abbrev source (f : CNF Nat) : CNF Nat := padded (CanonicalResidual.BinaryBankHull.Barrier.prepare f)

def image (f : CNF Nat) : ParityCNF := emit (source f)

theorem image_poly : ComputableInPolyTime image C P := by
  have pre : ComputableInPolyTime CanonicalResidual.BinaryBankHull.Barrier.prepare C C :=
    EUThreeSAT.computableInPolyTime_syntaxCheck.ite id'
      (const CanonicalResidual.PairEraseSemantic.emptyCube)
  exact emit_poly.comp (padded_poly.comp pre)

theorem image_shape (f : CNF Nat) : Shape (image f) := emit_shape _

theorem image_exact (f : CNF Nat) :
    (∃ a,parityEval (image f) a = true) ↔ f ∈ EUThreeSAT :=
  (emit_exact (padded_shape (prepare_shape f))).trans
    ((padded_sat _).trans (CanonicalResidual.BinaryBankHull.Barrier.prepare_sat f))

theorem P_eq_NP_if_decides_images (solve : ParityCNF → Bool) (time : ComputableInPolyTime solve P B)
    (correct : ∀ f,solve (image f) = true ↔ ∃ a,parityEval (image f) a = true)
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  EUThreeSAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨solve ∘ image,time.comp image_poly,fun f => ((correct f).trans (image_exact f)).symm⟩) enc

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness
