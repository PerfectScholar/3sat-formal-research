import AffineConditionalSyndromeSharedChoice

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev G := encPair R R
abbrev encGroups := encList G
private abbrev Q := encList C

theorem panel_poly (b : Bool) : ComputableInPolyTime (fun gs => panel gs b) encGroups C := by
  cases b
  · exact map (fst R R)
  · exact map (snd R R)

theorem independent_poly : ComputableInPolyTime independent encGroups C :=
  map (listAppend' (fst R R) (snd R R))

theorem commonEncode_poly :
    ComputableInPolyTime (fun p : (Nat × Clause Nat) × CNF Nat => commonEncode p.1.1 p.1.2 p.2)
      (encPair (encPair N R) C) C := by
  let A := encPair (encPair N R) C
  let current := fst (encPair N R) C
  let head := cons' (current.fst'.prod (const true)) current.snd'
  let tag := (fst A R).fst'.fst'.prod (const (encOut := B) false)
  have tails := mapWithInput (f := fun (p : (Nat × Clause Nat) × CNF Nat) r => (p.1.1,false)::r)
    (snd (encPair N R) C) (cons' tag (snd A R))
  exact cons' head tails

private abbrev Tags := encPair N (encPair N N)
private abbrev K := encPair C Tags

private theorem challengeWith_poly : ComputableInPolyTime challengeWith K encGroups := by
  unfold challengeWith
  let data := snd C Tags
  let y := data.fst'
  let z := data.snd'.fst'
  let w := data.snd'.snd'
  let yy := cons' (y.prod (const (encOut := B) true)) (const (encOut := R) [])
  let zz := cons' (z.prod (const (encOut := B) true)) (const (encOut := R) [])
  let ww := cons' (w.prod (const (encOut := B) true)) (const (encOut := R) [])
  let ctx := fst K R
  let c := snd K R
  have entries : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat × Nat) =>
      p.1.map (fun r => ([(p.2.2.1,true)],(p.2.2.2,true)::r))) K encGroups :=
    mapWithInput (f := fun (p : CNF Nat × (Nat × Nat × Nat)) (r : Clause Nat) =>
      ([(p.2.2.1,true)],(p.2.2.2,true)::r)) (fst C Tags)
      ((zz.comp ctx).prod (cons' ((w.comp ctx).prod (const (encOut := B) true)) c))
  exact cons' (yy.prod yy) (cons' (yy.prod ww) (cons' (zz.prod yy) entries))

attribute [local irreducible] WideGrid.opening challengeWith

theorem challenge_poly : ComputableInPolyTime challenge C encGroups := by
  have fresh : ComputableInPolyTime guardName C N := WideGrid.opening_poly.comp (flatten L)
  have bind : ComputableInPolyTime (fun f : CNF Nat => (f,guardName f,activation f,alternate f)) C K :=
    id'.prod (fresh.prod ((binary_add' fresh (const 1)).prod (binary_add' fresh (const 2))))
  exact challengeWith_poly.comp bind

private theorem deny_poly : ComputableInPolyTime deny R C :=
  map (cons' ((fst N B).prod (bool_not.comp (snd N B))) (const []))

private theorem countercheck_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat => countercheck p.1.1 p.1.2 p.2)
      (encPair (encPair C R) R) C := by
  let base := fst (encPair C R) R
  let left := deny_poly.comp base.snd'
  let right := deny_poly.comp (snd (encPair C R) R)
  exact listAppend' (listAppend' base.fst' left) right

theorem counterchecks_poly : ComputableInPolyTime counterchecks encGroups Q := by
  let S := encPair C (encPair C C)
  let K := encPair S R
  let data := (fst S R).snd'
  let ctx := fst K R
  have pair := countercheck_poly.comp ((ctx.fst'.snd'.fst'.prod ctx.snd').prod (snd K R))
  have overRight := mapWithInput
    (f := fun (p : (CNF Nat × (CNF Nat × CNF Nat)) × Clause Nat) r => countercheck p.1.2.1 p.2 r)
    data.snd' pair
  have overLeft := flatMapWithInput (f := fun (p : CNF Nat × (CNF Nat × CNF Nat)) l =>
    p.2.2.map (countercheck p.2.1 l)) (fst C (encPair C C)) overRight
  exact overLeft.comp ((panel_poly false).prod (independent_poly.prod (panel_poly true)))

def solveWithSAT (decider : CNF Nat → Bool) (gs : Groups) : Bool :=
  !((counterchecks gs).any decider)

theorem solveWithSAT_exact (decider : CNF Nat → Bool) (correct : ∀ f, decider f = true ↔ f.Satisfiable)
    (gs : Groups) : solveWithSAT decider gs = true ↔ Safe gs := by
  rw [solveWithSAT,Bool.not_eq_true']
  have yes : (counterchecks gs).any decider = true ↔ ¬ Safe gs := by
    rw [counterchecks_exact]
    simp only [List.any_eq_true,correct]
  rw [← Bool.not_eq_true,yes]
  exact not_not

theorem solveWithSAT_poly {decider : CNF Nat → Bool} (cost : ComputableInPolyTime decider C B) :
    ComputableInPolyTime (solveWithSAT decider) encGroups B :=
  bool_not.comp (anyWithInput (test := fun (_ : Groups) f => decider f) counterchecks_poly
    (cost.comp (snd encGroups C)))

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthTest_poly : ComputableInPolyTime widthTest C B :=
  allWithInput id' ((unary_le' (length_list L) (const 3)).comp (snd C R))

theorem P_eq_NP_if_safe_decider {d : Groups → Bool} (cost : ComputableInPolyTime d encGroups B)
    (correct : ∀ gs, (∀ g ∈ gs, g.1.length ≤ 1 ∧ g.2.length ≤ 4) →
      (independent gs).Satisfiable → (∀ b, (panel gs b).Satisfiable) →
        (d gs = true ↔ Safe gs))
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
    have accurate := correct (challenge f) (challenge_width width) (challenge_baseline_live f)
      (challenge_both_live f)
    change (if widthTest f then !(d (challenge f)) else false) = true ↔
      (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    simp only [test,ite_true,Bool.not_eq_true']
    rw [← Bool.not_eq_true,accurate,sharing_unsafe_iff_sat]
    exact ⟨fun sat => ⟨width,sat⟩,And.right⟩

theorem poly_safe_iff_P_eq_NP :
    (∃ d : Groups → Bool, ComputableInPolyTime d encGroups B ∧ (∀ gs, d gs = true ↔ Safe gs)) ↔
      P encCNF = NP encCNF := by
  constructor
  · rintro ⟨d,cost,means⟩
    exact P_eq_NP_if_safe_decider cost (fun gs _ _ _ => means gs) encCNF
  · intro equality
    have poly : SAT ∈ P encCNF := by rw [equality]; exact SAT.mem_NP
    obtain ⟨decideSAT,runtime,correct⟩ := mem_P.mp poly
    exact ⟨solveWithSAT decideSAT,solveWithSAT_poly runtime,
      solveWithSAT_exact decideSAT (fun f => (correct f).symm)⟩

private theorem sharedHead_poly : ComputableInPolyTime sharedHead encGroups R :=
  (listHeadDWithInput id' (const (encOut := G) ([],[]))).fst'

theorem commonTest_poly : ComputableInPolyTime commonTest encGroups B := by
  let q := fst encGroups G
  let p := snd encGroups G
  let h := sharedHead_poly.comp q
  let narrow := unary_le' ((length_list L).comp p.snd') (const 2)
  have checks := allWithInput (test := fun (gs : Groups) g => (g.1 == sharedHead gs) && decide (g.2.length ≤ 2))
    id' (bool_and' (beq p.fst' h) narrow)
  exact bool_and' (unary_le' ((length_list L).comp sharedHead_poly) (const 2)) checks

private theorem commonName_poly : ComputableInPolyTime commonName encGroups N :=
  WideGrid.opening_poly.comp (listAppend' sharedHead_poly ((flatten L).comp (panel_poly true)))

attribute [local irreducible] commonTest commonName sharedHead commonEncode panel

theorem tryCommon_poly : ComputableInPolyTime tryCommon encGroups (encOption (encPair N C)) := by
  let lines := commonEncode_poly.comp ((commonName_poly.prod sharedHead_poly).prod (panel_poly true))
  exact commonTest_poly.ite ((optionSome (encPair N C)).comp (commonName_poly.prod lines)) (const none)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice
