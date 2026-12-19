import AffineConditionalSyndromeSharedTernary

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTernary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedChoice (Groups encGroups)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev G := encPair R R
private abbrev C := encCNF
private abbrev T := encPair N (encPair N N)
private abbrev H := encPair T (encPair L R)
private abbrev J := encPair R U
private abbrev S := encPair N J

private theorem literal_poly {D : Type} {I : D ↪ List Bool} {f : D → Nat}
    (name : ComputableInPolyTime f I N) (b : Bool) : ComputableInPolyTime (fun x => (f x,b)) I L :=
  name.prod (const b)

private theorem singleton_poly {D : Type} {I : D ↪ List Bool} {f : D → Nat}
    (name : ComputableInPolyTime f I N) (b : Bool) : ComputableInPolyTime (fun x => [(f x,b)]) I R :=
  cons' (literal_poly name b) (const [])

private theorem anchors_poly : ComputableInPolyTime anchors N encGroups := by
  let y := singleton_poly (id' (encIn := N)) true
  let s := binary_add' (id' (encIn := N)) (const 1)
  let w := binary_add' (id' (encIn := N)) (const 2)
  let pad := singleton_poly (binary_add' (id' (encIn := N)) (const 3)) false
  exact cons' (y.prod y) (cons' (pad.prod pad)
    (cons' ((singleton_poly s true).prod y)
      (cons' (y.prod (singleton_poly w true))
        (cons' ((singleton_poly w false).prod (singleton_poly s false)) (const [])))))

private theorem block_poly :
    ComputableInPolyTime (fun p : (Nat × Nat × Nat) × (Literal Nat × Clause Nat) =>
      block p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) H encGroups := by
  let names := fst T (encPair L R)
  let data := snd T (encPair L R)
  let s := names.fst'
  let w := names.snd'.fst'
  let u := names.snd'.snd'
  let posU := singleton_poly u true
  let negU := singleton_poly u false
  exact cons' ((singleton_poly s true).prod (cons' data.fst' posU))
    (cons' (negU.prod data.snd') (cons' (negU.prod (singleton_poly s false))
      (cons' ((singleton_poly w false).prod posU) (const []))))

private theorem field_poly (j : Nat) :
    ComputableInPolyTime (fun p : Nat × Clause Nat => field p.1 p.2 j) (encPair N R) L := by
  let xs := snd N R
  let idx := const (encIn := encPair N R) (encOut := U) j
  let real := unary_lt' idx ((length_list L).comp xs)
  let read := listGetDWithInput xs idx ((0,false) : Literal Nat)
  let absent := literal_poly (binary_add' (fst N R) (const 3)) true
  apply (real.ite read absent).of_enc_eq
  rintro ⟨b,c⟩
  by_cases h : j < c.length
  · simp [field,h,List.getD_eq_getElem?_getD]
  · simp [field,h,List.getD_eq_getElem?_getD]

attribute [local irreducible] field block

private theorem group_poly :
    ComputableInPolyTime (fun p : Nat × (Clause Nat × Nat) => group p.1 p.2) S encGroups := by
  unfold group
  let base := fst N J
  let source := snd N J
  let i := unary_to_binary.comp source.snd'
  let a := binary_add' (binary_add' base (const 4)) (binary_mul' (const 3) i)
  let u := binary_add' a (const 1)
  let v := binary_add' a (const 2)
  let bit := binary_add' a (const 0)
  let s := binary_add' base (const 1)
  let w := binary_add' base (const 2)
  let end1 := cons' (literal_poly w true) (singleton_poly bit true)
  let end2 := cons' (literal_poly bit false) (cons' ((field_poly 2).comp (base.prod source.fst')) (const []))
  let first := (field_poly 0).comp (base.prod source.fst')
  let second := (field_poly 1).comp (base.prod source.fst')
  let aBlock := block_poly.comp ((s.prod (w.prod u)).prod (first.prod end1))
  let bBlock := block_poly.comp ((s.prod (w.prod v)).prod (second.prod end2))
  let remainder := cons' ((singleton_poly w false).prod (singleton_poly bit false)) (const [])
  exact listAppend' (listAppend' aBlock bBlock) remainder

private theorem initial_poly : ComputableInPolyTime initial C N :=
  WideGrid.opening_poly.comp (flatten L)

attribute [local irreducible] group anchors initial

theorem challenge_poly : ComputableInPolyTime challenge C encGroups := by
  unfold challenge
  let K := encPair N C
  let ctx := fst K J
  have rows : ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.zipIdx) K (encList J) :=
    (zipIdx R).comp (snd N C)
  have localRows := flatMapWithInput (f := fun (p : Nat × CNF Nat) r => group p.1 r)
    rows (group_poly.comp (ctx.fst'.prod (snd K J)))
  have result := listAppend' (anchors_poly.comp (fst N C)) localRows
  exact result.comp (initial_poly.prod id')

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthTest_poly : ComputableInPolyTime widthTest C B :=
  allWithInput id' ((unary_le' (length_list L) (const 3)).comp (snd C R))

theorem P_eq_NP_if_ternary_safe_decider {d : Groups → Bool} (cost : ComputableInPolyTime d encGroups B)
    (exact : ∀ gs, (∀ g ∈ gs, g.1.length = 1 ∧ g.2.length ≤ 2) →
      (SharedChoice.independent gs).Satisfiable → (∀ mode, (SharedChoice.panel gs mode).Satisfiable) →
        (d gs = true ↔ SharedChoice.Safe gs))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let solve (f : CNF Nat) : Bool := if widthTest f then !(d (challenge f)) else false
  have runtime : ComputableInPolyTime solve C B :=
    widthTest_poly.ite (bool_not.comp (cost.comp challenge_poly)) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve runtime _ enc
  intro f
  have fits : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [widthTest,List.all_eq_true]
  cases test : widthTest f with
  | false =>
    have lack : f ∉ ThreeSAT := fun yes => Bool.false_ne_true (test.symm.trans (fits.mpr yes.1))
    simp [solve,test,lack]
  | true =>
    have width := fits.mp test
    have accurate := exact (challenge f) (sides_small f) (baseline_live f) (both_live f)
    change (if widthTest f then !(d (challenge f)) else false) = true ↔
      (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    simp only [test,ite_true,Bool.not_eq_true']
    rw [← Bool.not_eq_true,accurate,unsafe_iff_sat width]
    exact ⟨fun sat => ⟨width,sat⟩,And.right⟩

theorem ternary_safe_poly_iff_P_eq_NP :
    (∃ d : Groups → Bool, ComputableInPolyTime d encGroups B ∧
      ∀ gs, (∀ g ∈ gs, g.1.length = 1 ∧ g.2.length ≤ 2) →
        (SharedChoice.independent gs).Satisfiable → (∀ mode, (SharedChoice.panel gs mode).Satisfiable) →
        (d gs = true ↔ SharedChoice.Safe gs)) ↔ P encCNF = NP encCNF := by
  constructor
  · rintro ⟨d,poly,exact⟩
    exact P_eq_NP_if_ternary_safe_decider poly exact encCNF
  · intro equality
    obtain ⟨d,poly,exact⟩ := SharedChoice.poly_safe_iff_P_eq_NP.mpr equality
    exact ⟨d,poly,fun gs _ _ _ => exact gs⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTernary
