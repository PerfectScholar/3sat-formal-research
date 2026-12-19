import ResidualNAEQuadraticCliqueSymmetricPairActivationImage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible evalInteger)

set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev S := encPair N I
private abbrev Ss := encList S
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev E := encEnergy
abbrev encFrame := encPair encEnergy (encList encKey)

private theorem items_poly : ComputableInPolyTime items Ns Ks := by
  let pad := cons' (const 0) (cons' (const 0) (id' (encIn := Ns)))
  let tag := (unary_to_binary.comp (snd N U)).prod (fst N U)
  exact ((map tag).comp (zipIdx N)).comp pad

theorem value_vertex_poly : ComputableInPolyTime valueVertex N N :=
  binary_add' (binary_mul' (const 3) id') (const 1)

private theorem plus_vertex_poly : ComputableInPolyTime plusVertex N N :=
  binary_add' (binary_mul' (const 3) id') (const 2)

private theorem minus_vertex_poly : ComputableInPolyTime minusVertex N N :=
  binary_add' (binary_mul' (const 3) id') (const 3)

private theorem pair_poly : ComputableInPolyTime pairOf N K := by
  let left := binary_mul' (const 2) (id' (encIn := N))
  exact left.prod (binary_add' left (const 1))

private theorem roster_poly : ComputableInPolyTime roster Ks Ks := by
  let amount := unary_add' (unary_mul' (const 3) (length_list K)) (const 1)
  exact (map (pair_poly.comp unary_to_binary)).comp (unary_range' amount)

theorem unary_items_poly : ComputableInPolyTime unaryItems K Ss := by
  let v := fst N N
  let w := intBin_natCast.comp (snd N N)
  have c : ComputableInPolyTime (fun p : VertexWeight => (p.2 : Int)^2+1) K I :=
    (intBin_add' (intBin_mul' w w) (const 1)).of_enc_eq (fun p => by simp [pow_two])
  exact cons' ((value_vertex_poly.comp v).prod c)
    (cons' ((plus_vertex_poly.comp v).prod (const 2))
      (cons' ((minus_vertex_poly.comp v).prod (const 2)) (const [])))

private theorem unary_poly : ComputableInPolyTime unaryCoefficients Ks Ss := by
  let n := intBin_natCast.comp (length_list_binary K)
  let base := (const (encOut := N) 0).prod (intBin_sub' n (const 1))
  exact cons' base (flatMapWithInput (f := fun (_ : List VertexWeight) p => unaryItems p)
    (id' (encIn := Ks)) (unary_items_poly.comp (snd Ks K)))

private theorem rank_bond_poly : ComputableInPolyTime rankBond (encPair K K) W := by
  let p := fst K K
  let q := snd K K
  let u := value_vertex_poly.comp p.fst'
  let v := value_vertex_poly.comp q.fst'
  let c := intBin_mul' (intBin_mul' (const 2) (intBin_natCast.comp p.snd')) (intBin_natCast.comp q.snd')
  exact (u.prod v).prod c

theorem local_bonds_poly : ComputableInPolyTime localBonds K Ws := by
  let v := fst N N
  let x := value_vertex_poly.comp v
  let y := plus_vertex_poly.comp v
  let z := minus_vertex_poly.comp v
  exact cons' (((const 0).prod y).prod (const (-2)))
    (cons' (((const 0).prod z).prod (const (-2)))
      (cons' ((x.prod y).prod (const (-2))) (cons' ((x.prod z).prod (const 2)) (const []))))

private theorem bond_poly : ComputableInPolyTime bondCoefficients Ks Ws :=
  listAppend' ((map rank_bond_poly).comp (pairs_poly K))
    (flatMapWithInput (f := fun (_ : List VertexWeight) p => localBonds p)
      (id' (encIn := Ks)) (local_bonds_poly.comp (snd Ks K)))

private theorem lock_row_poly : ComputableInPolyTime lockRow S W := by
  let xy := pair_poly.comp (fst N I)
  exact (edge_poly.comp xy).prod (intBin_mul' (const (-2)) (snd N I))

private theorem bond_rows_poly : ComputableInPolyTime bondRows W Ws := by
  let p := pair_poly.comp (fst K I).fst'
  let q := pair_poly.comp (fst K I).snd'
  let w := snd K I
  let neg := intBin_neg.comp w
  exact cons' ((edge_poly.comp (p.fst'.prod q.fst')).prod w)
    (cons' ((edge_poly.comp (p.fst'.prod q.snd')).prod neg)
      (cons' ((edge_poly.comp (p.snd'.prod q.fst')).prod neg)
        (cons' ((edge_poly.comp (p.snd'.prod q.snd')).prod w) (const []))))

private theorem rows_poly : ComputableInPolyTime rows Ks Ws :=
  listAppend' ((map lock_row_poly).comp unary_poly)
    (flatMapWithInput (f := fun (_ : List VertexWeight) r => bondRows r)
      bond_poly (bond_rows_poly.comp (snd Ks W)))

theorem coefficient_lists_poly : ComputableInPolyTime
    (fun xs => (unaryCoefficients (items xs),bondCoefficients (items xs))) Ns (encPair Ss Ws) :=
  (unary_poly.prod bond_poly).comp items_poly

theorem compile_coefficients_poly : ComputableInPolyTime
    (fun p : List (Nat × Int) × List Coupling => p.1.map lockRow ++ p.2.flatMap bondRows)
    (encPair Ss Ws) Ws :=
  listAppend' ((map lock_row_poly).comp (fst Ss Ws))
    (flatMapWithInput (f := fun (_ : List (Nat × Int) × List Coupling) r => bondRows r)
      (snd Ss Ws) (bond_rows_poly.comp (snd (encPair Ss Ws) W)))

private theorem equal_cost_poly : ComputableInPolyTime equalCost Ks I :=
  intBin_sum.comp ((map (intBin_mul' (const (-2)) (snd N I))).comp unary_poly)

theorem image_poly : ComputableInPolyTime image Ns encFrame := by
  let threshold := intBin_sub' equal_cost_poly (const 1)
  exact (((threshold.prod rows_poly).prod roster_poly).comp items_poly)

theorem pure_difference_contraction_coNP_hard :
    coNPHard encFrame {q | PureDifferenceFrame q ∧ SoundContraction q} :=
  Partition_npHard.compl.trans ⟨image,image_poly,fun xs =>
    (image_sound_iff xs).symm.trans ⟨fun h => ⟨image_pure_difference xs,h⟩,And.right⟩⟩

def PreservesThreshold (q : Energy × List Key) : Prop :=
  Feasible q.1 ↔ ∃ b : Nat → Bool, (∀ p ∈ q.2, b p.1 = b p.2) ∧ evalInteger q.1.2 b ≤ q.1.1

theorem image_fixed_threshold_iff (xs : List Nat) : PreservesThreshold (image xs) ↔ xs ∉ Partition := by
  have impossible : ¬∃ b : Nat → Bool, (∀ p ∈ (image xs).2, b p.1 = b p.2) ∧
      evalInteger (image xs).1.2 b ≤ (image xs).1.1 := by
    rintro ⟨b,agree,low⟩
    rw [all_equal_energy xs b agree] at low
    change equalCost (items xs) ≤ equalCost (items xs) - 1 at low
    omega
  unfold PreservesThreshold
  rw [image_feasible_iff,iff_false_intro impossible,iff_false]

theorem pure_difference_threshold_coNP_hard :
    coNPHard encFrame {q | PureDifferenceFrame q ∧ PreservesThreshold q} :=
  Partition_npHard.compl.trans ⟨image,image_poly,fun xs =>
    (image_fixed_threshold_iff xs).symm.trans ⟨fun h => ⟨image_pure_difference xs,h⟩,And.right⟩⟩

theorem P_eq_NP_of_exact_contraction (check : (Energy × List Key) → Bool)
    (native : ComputableInPolyTime check encFrame encBool)
    (correct : ∀ xs, check (image xs) = true ↔ SoundContraction (image xs))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have part : Partition ∈ P Ns := by
    refine ⟨fun xs => !(check (image xs)),bool_not.comp (native.comp image_poly),?_⟩
    intro xs
    have eq := (correct xs).trans (image_sound_iff xs)
    change xs ∈ Partition ↔ !(check (image xs)) = true
    rw [Bool.not_eq_true']
    cases h : check (image xs) <;> simp [h] at eq ⊢ <;> tauto
  exact Partition_npComplete.P_eq_NP_of_mem_P part enc

#print axioms image_poly
#print axioms coefficient_lists_poly
#print axioms compile_coefficients_poly
#print axioms pure_difference_contraction_coNP_hard
#print axioms image_fixed_threshold_iff
#print axioms pure_difference_threshold_coNP_hard
#print axioms P_eq_NP_of_exact_contraction

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation
