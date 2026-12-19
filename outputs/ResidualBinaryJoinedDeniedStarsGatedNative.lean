import ResidualBinaryJoinedDeniedStarsGatedBoundary

namespace CanonicalResidual.BinaryJoinedDeniedStars.GatedImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev I := encPair R U

private theorem lifted_poly : ComputableInPolyTime lifted L L :=
  (binary_add' (binary_mul' (const 2) (fst N B)) (const 2)).prod (snd N B)

private theorem guard_row_poly : ComputableInPolyTime guardRow I F := by
  let row := fst R U
  let get (i : Nat) := listGetDWithInput row (const (encOut := U) i) (0,false)
  let a := lifted_poly.comp (get 0)
  let b := lifted_poly.comp (get 1)
  let c := lifted_poly.comp (get 2)
  let g := binary_add' (binary_mul' (const 2) (unary_to_binary.comp (snd R U))) (const 1)
  let on := g.prod (const (encOut := B) true)
  let off := g.prod (const (encOut := B) false)
  let gate := const (encIn := I) (encOut := L) (0,false)
  let emptyRow := const (encIn := I) (encOut := R) []
  let emptyRows := const (encIn := I) (encOut := F) []
  let one := cons' (cons' gate (cons' a (cons' a emptyRow))) emptyRows
  let two := cons' (cons' gate (cons' a (cons' b emptyRow))) emptyRows
  let three := cons' (cons' gate (cons' a (cons' on emptyRow)))
    (cons' (cons' off (cons' b (cons' c emptyRow))) emptyRows)
  let reject := const (encIn := I) (encOut := F) [[(0,false),(0,false),(0,false)]]
  let count := (length_list L).comp row
  let size (n : Nat) := decide_eq' count (const (encOut := U) n)
  exact ((size 1).ite one ((size 2).ite two ((size 3).ite three reject))).of_enc_eq (fun ⟨r,i⟩ => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> rfl)

theorem guarded_poly : ComputableInPolyTime guarded F F :=
  flatMapWithInput (f := fun (_ : Rows) p => guardRow p) (zipIdx R) (guard_row_poly.comp (snd F I))

attribute [local irreducible] guarded LinearEncoding.encode in
theorem image_poly : ComputableInPolyTime image F F := by
  let shift := (binary_add' (fst N B) (const 2)).prod (snd N B)
  have relabel : ComputableInPolyTime (fun f : Rows => f.relabel (·+2)) F F :=
    map (map shift)
  unfold image payload
  exact cons' (const marker) (relabel.comp (LinearEncoding.encode_poly.comp guarded_poly))

theorem image_rows_le (f : Rows) : (image f).length ≤ 98 * f.length + 1 := by
  have emitBound (p : Row × Nat) : (guardRow p).length ≤ 2 := by
    obtain ⟨r,i⟩ := p
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [guardRow]
  have flatBound (rs : List (Row × Nat)) : (rs.flatMap guardRow).length ≤ 2 * rs.length := by
    induction rs with
    | nil => exact le_rfl
    | cons p rt ih =>
      have top := emitBound p
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have first : (guarded f).length ≤ 2 * f.length := by
    simpa only [guarded,List.length_zipIdx] using flatBound f.zipIdx
  change (((LinearEncoding.encode (guarded f)).map (fun r => r.relabel (·+2))).length + 1) ≤ _
  rw [List.length_map,LinearEncoding.encode_rows]
  omega

def HeadCountermodel : Set Rows := {f |
  HornPair.LinearThree f ∧ f.Satisfiable ∧ marker ∈ f ∧ ¬ ImpliesHead f}

theorem head_countermodel_npHard : NPHard F HeadCountermodel :=
  ThreeSAT_npHard.trans ⟨image,image_poly,fun f => by
    have hit : marker ∈ image f := List.mem_cons_self
    change f ∈ ThreeSAT ↔ HornPair.LinearThree (image f) ∧ (image f).Satisfiable ∧
      marker ∈ image f ∧ ¬ ImpliesHead (image f)
    simp only [image_linear f,image_sat f,hit,true_and,image_head_iff,not_not]⟩

theorem P_eq_NP_of_exact_marked_head (test : Rows → Bool)
    (fast : ComputableInPolyTime test F B)
    (exactHead : ∀ f, HornPair.LinearThree f → f.Satisfiable → marker ∈ f →
      (test f = true ↔ ImpliesHead f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !test (image f))
    (bool_not.comp (fast.comp image_poly)) _ enc
  intro f
  have hit : marker ∈ image f := List.mem_cons_self
  have answer := (exactHead (image f) (image_linear f) (image_sat f) hit).trans (image_head_iff f)
  by_cases sat : f ∈ ThreeSAT
  · have off := Bool.eq_false_of_not_eq_true (fun h => answer.mp h sat)
    simp [off,sat]
  · simp [answer.mpr sat,sat]

#print axioms guarded_poly
#print axioms image_poly
#print axioms image_rows_le
#print axioms head_countermodel_npHard
#print axioms P_eq_NP_of_exact_marked_head

end CanonicalResidual.BinaryJoinedDeniedStars.GatedImage
