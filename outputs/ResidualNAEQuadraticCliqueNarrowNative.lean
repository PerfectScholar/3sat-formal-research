import ResidualNAEQuadraticCliqueNarrowTable
import ResidualNAEQuadraticCliqueNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encPair N N
private abbrev Cs := encList C
private abbrev Q := encPair N Ns
private abbrev E := encEnergy

theorem grid_poly : ComputableInPolyTime (fun p : Nat × Nat => grid p.1 p.2) (encPair U U) Cs := by
  let ar := encPair U U
  let ks := unary_range' (unary_add' (fst U U) (const 1))
  let env := fst ar U
  let vals := unary_range' (unary_add' env.snd' (const 1))
  let pick := (unary_to_binary.comp (fst (encPair ar U) U).snd').prod
    (unary_to_binary.comp (snd (encPair ar U) U))
  have row := mapWithInput (f := fun (p : (Nat × Nat) × Nat) (s : Nat) => (p.2,s)) vals pick
  exact flatMapWithInput (f := fun (p : Nat × Nat) k => (List.range (p.2+1)).map (k,·)) ks row

private theorem step_poly : ComputableInPolyTime (fun p : (List Cell × List Cell) × Nat =>
    step p.1.1 p.1.2 p.2) (encPair (encPair Cs Cs) N) Cs := by
  let W := encPair Cs Cs
  let D := encPair W N
  let state := fst D C
  let old := state.fst'.snd'
  let d := state.snd'
  let p := snd D C
  let retain := contains old p
  let back := (binary_sub' p.fst' (const 1)).prod (binary_sub' p.snd' d)
  let legal := bool_and' (binary_le' (const 1) p.fst') (binary_le' d p.snd')
  let test := bool_or' retain (bool_and' legal (contains old back))
  exact filterWithInput (test := fun (q : (List Cell × List Cell) × Nat) p => enabled q.1.2 q.2 p)
    (fst W N).fst' test

theorem table_poly : ComputableInPolyTime (fun q : List Cell × List Nat => table q.1 q.2)
    (encPair Cs Ns) Cs := by
  let In := encPair Cs Ns
  let board := fst Cs Ns
  let scan := (listReverse N).comp (snd Cs Ns)
  let invariant (q : List Cell × List Nat) (_ : List Nat) (status : List Cell) :=
    status = [(0,0)] ∨ status.Sublist q.1
  have loop := foldlWith_spec (step := step) board scan (const (encIn := In) (encOut := Cs) [(0,0)])
    step_poly invariant (fun _ => Or.inl rfl)
    (by intro q used status d _ _; exact Or.inr List.filter_sublist)
    (size := fun q => (Cs [(0,0)]).length + (Cs q.1).length)
    ((PolyBounded.const _).add board.polyBounded_length)
    (by
      intro q used status _ good
      rcases good with rfl | sub
      · exact Nat.le_add_right ..
      · exact (length_encList_sublist C sub).trans (Nat.le_add_left ..))
  exact loop.1

private theorem half_poly : ComputableInPolyTime (fun q : List Nat × Nat => decideHalf q.1 q.2)
    (encPair Ns U) B := by
  let D := encPair Ns U
  let ds := fst Ns U
  let box := grid_poly.comp (((length_list N).comp ds).prod (snd Ns U))
  let ready := table_poly.comp (box.prod ds)
  let vals := (fst D C).fst'
  let p := snd D C
  let count := beq (binary_mul' (const 2) p.fst') ((length_list_binary N).comp vals)
  let mass := beq (binary_mul' (const 2) p.snd') (binary_sum.comp vals)
  exact anyWithInput (test := fun (q : List Nat × Nat) p => isHalf q.1 p) ready (bool_and' count mass)

theorem prepare_poly : ComputableInPolyTime prepare Ns Q := by
  have base : ComputableInPolyTime baseOf Ns N :=
    foldl_of_bounded_growth id' binary_sum (binary_min' (fst N N) (snd N N)) (growth := 0)
      (fun before next => by simpa only [Nat.add_zero] using length_encNat_mono (min_le_left before next))
  have delta := mapWithInput (f := fun xs w => w-baseOf xs) id'
    (binary_sub' (snd Ns N) (base.comp (fst Ns N)))
  exact base.prod delta

theorem mass_limit_poly (degree : Nat) :
    ComputableInPolyTime (fun ds : List Nat => (ds.length+1)^degree) Ns U :=
  (unary_pow degree).comp (unary_add' (length_list N) (const 1))

theorem bounded_mass_poly (degree : Nat) : ComputableInPolyTime (boundedMass degree) Ns U :=
  (binary_min_unary' (mass_limit_poly degree) binary_sum).of_enc_eq (fun ds => by simp [boundedMass,min_comm])

theorem decide_weights_poly (degree : Nat) : ComputableInPolyTime (decideWeights degree) Ns (encOption B) := by
  let ds := snd N Ns
  let base := fst N Ns
  let sum := binary_sum.comp ds
  let power := (mass_limit_poly degree).comp ds
  let ok := bool_and' (binary_lt' sum base) (binary_le' sum (unary_to_binary.comp power))
  let bound := (bounded_mass_poly degree).comp ds
  let answer := (optionSome B).comp (half_poly.comp (ds.prod bound))
  exact (ok.ite answer (const none)).comp prepare_poly

private theorem packed_poly (factor : Nat) : ComputableInPolyTime (packed factor) Ns Ns := by
  have zeros := ComputableInPolyTime.replicate (length_list N) (const (encOut := N) 0)
  let shifted := listAppend' (id' (encIn := Ns)) zeros
  let base := binary_mul' (const (factor+1)) (binary_add' binary_sum (const 1))
  exact mapWithInput (f := fun xs d => paddedBase factor xs+d) shifted
    (binary_add' (base.comp (fst Ns N)) (snd Ns N))

theorem narrow_energy_poly (factor : Nat) : ComputableInPolyTime (narrowEnergy factor) Ns E :=
  partitionEnergy_poly.comp (packed_poly factor)

theorem narrow_npHard (factor : Nat) : NPHard E {e | Promised factor e ∧ Feasible e} :=
  Partition_npHard.trans ⟨narrowEnergy factor,narrow_energy_poly factor,fun xs =>
    (narrow_energy_iff factor xs).symm.trans ⟨fun h => ⟨narrow_in_promise factor xs,h⟩,And.right⟩⟩

theorem P_eq_NP_of_narrow_solver (factor : Nat) (answer : Energy → Bool)
    (cost : ComputableInPolyTime answer E B)
    (correct : ∀ e, Promised factor e → (answer e = true ↔ Feasible e))
    {α : Type} (encoding : α ↪ List Bool) : P encoding = NP encoding := by
  have part : Partition ∈ P Ns := ⟨answer ∘ narrowEnergy factor,cost.comp (narrow_energy_poly factor),
    fun xs => ((correct _ (narrow_in_promise factor xs)).trans (narrow_energy_iff factor xs)).symm⟩
  exact Partition_npComplete.P_eq_NP_of_mem_P part encoding

#print axioms decide_weights_poly
#print axioms narrow_energy_poly
#print axioms narrow_npHard
#print axioms P_eq_NP_of_narrow_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand
