import ResidualFourChoiceCofactorFeedback

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime cofactor LocalBinary.start TwoSAT.solve

private abbrev C := encCNF
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encPair L L
private abbrev E := encPair K (encPair C B)
private abbrev S := encList E
private abbrev T := encPair S B
private abbrev O := encOption B

theorem seed_poly : ComputableInPolyTime (fun p : CNF Nat × Key => seed p.1 p.2)
    (encPair C K) E := by
  let Fr := LocalBinary.encState
  let input := encPair K Fr
  let state := LocalBinary.start_poly.comp cofactor_poly
  have empty : ComputableInPolyTime (fun s : LocalBinary.State => s.2.isEmpty) Fr B := by
    fun_prop
  let board := snd K Fr
  exact ((fst K Fr).prod (board.fst'.prod (empty.comp board))).comp ((snd C K).prod state)

theorem prepare_poly : ComputableInPolyTime prepare C S := by
  exact mapWithInput (f := seed) keys_poly seed_poly

theorem denial_poly : ComputableInPolyTime denial K R := by
  let left := fst L L
  let right := snd L L
  let neg : ComputableInPolyTime opposite L L :=
    (fst encNat B).prod (bool_not.comp (snd encNat B))
  let a := neg.comp left
  let b := neg.comp right
  let empty := const (encIn := K) (encOut := R) []
  exact (beq left right).ite (cons' a empty) (cons' a (cons' b empty))

private theorem trim_poly : ComputableInPolyTime trim C C := by
  let Q := encPair C R
  let env := fst Q L
  let l := snd Q L
  let unit := cons' l (const (encOut := R) [])
  have shadows : ComputableInPolyTime
      (fun p : CNF Nat × Clause Nat => p.2.any (fun l => p.1.contains [l])) Q B :=
    anyWithInput (test := fun (p : CNF Nat × Clause Nat) l => p.1.contains [l])
    (snd C R) (contains env.fst' unit)
  let small := unary_le' ((length_list L).comp (snd C R)) (const 1)
  have keep : ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
      decide (p.2.length ≤ 1) || !(p.2.any fun l => p.1.contains [l])) Q B :=
    bool_or' small (bool_not.comp shadows)
  exact filterWithInput (test := fun (rows : CNF Nat) (c : Clause Nat) =>
    decide (c.length ≤ 1) || !(c.any fun l => rows.contains [l])) (id' (encIn := C)) keep

theorem denials_poly : ComputableInPolyTime denials S C :=
  trim_poly.comp (ComputableInPolyTime.map (denial_poly.comp (fst K (encPair C B))))

theorem reply_poly : ComputableInPolyTime (fun p : Entry × CNF Nat => reply p.1 p.2)
    (encPair E C) O := by
  let old := fst E C
  let changed := cofactor_poly.comp ((snd E C).prod old.fst')
  let model := TwoSAT.computableInPolyTime_solve.comp (listAppend' old.snd'.fst' changed)
  exact model.ite (old.snd'.snd'.ite (const (some true)) (const none)) (const (some false))

theorem step_poly : ComputableInPolyTime (fun p : Stock × Stock => step p.1 p.2)
    (encPair S S) S := by
  let q := encPair (encPair S S) C
  let source := (fst (encPair S S) C).fst'
  let env := fst q E
  let e := snd q E
  let known := contains env.fst'.snd' e
  let checked := reply_poly.comp (e.prod env.snd')
  let accept := bool_or' known (beq checked (const (encOut := O) (some false)))
  have pass := filterWithInput (test := fun (u : (Stock × Stock) × CNF Nat) e =>
    u.1.2.contains e || reply e u.2 == some false) source accept
  let solved := TwoSAT.computableInPolyTime_solve.comp (snd (encPair S S) C)
  exact (solved.ite pass source).comp (id'.prod (denials_poly.comp (snd S S)))

theorem tick_poly : ComputableInPolyTime (fun p : Stock × (Stock × Bool) => tick p.1 p.2)
    (encPair S T) T := by
  let q := encPair S T
  let current := snd S T
  let future := step_poly.comp ((fst S T).prod current.fst')
  let packed := future.prod current.fst'
  let count := length_list E
  let flag := beq (count.comp (fst S S)) (count.comp (snd S S))
  let whenLive := ((fst S S).prod flag).comp packed
  exact current.snd'.ite current whenLive

theorem close_poly : ComputableInPolyTime close S S := by
  have traced : ComputableInPolyTime (fun stock => trace stock stock.length) S T := by
    have bound : PolyBounded (fun stock : Stock => (S stock).length)
        (fun stock => 2*(S stock).length+2) := ((PolyBounded.const 2).mul PolyBounded.self).add (.const 2)
    apply iterateWith (par := id) (step := tick) id' (length_list E)
      (const (encOut := T) ([],false)) tick_poly bound
    intro stock k _
    have short := length_encList_sublist E (trace_invariant stock k).2.1
    change (S (trace stock k).1).length ≤ (S stock).length at short
    have bit (b : Bool) : (B b).length = 1 := by cases b <;> rfl
    change (T (trace stock k)).length ≤ 2*(S stock).length+2
    simp only [T,length_encPair,bit]
    omega
  exact (fst S B).comp traced

theorem answer_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Stock × Stock) => answer p.1 p.2.1 p.2.2)
      (encPair C (encPair S S)) O := by
  let data := encPair C (encPair S S)
  let pack := encPair data C
  let f := (fst data C).fst'
  let stock := (fst data C).snd'.fst'
  let rows := snd data C
  let full := binary_poly.comp (listAppend' f rows)
  let e := snd pack E
  let accepted := beq (reply_poly.comp (e.prod (fst pack E).snd')) (const (encOut := O) (some true))
  let has := anyWithInput (test := fun (p : (CNF Nat × (Stock × Stock)) × CNF Nat) e =>
    reply e p.2 == some true) stock accepted
  let rest := has.ite (const (encOut := O) (some true)) (const none)
  have run := optionElimWithInput (body := fun (_ : (CNF Nat × (Stock × Stock)) × CNF Nat) b => some b)
    full rest ((optionSome B).comp (snd pack B))
  let input := id'.prod (denials_poly.comp (snd C (encPair S S)).snd')
  exact (run.comp input).of_enc_eq (fun p => by
    simp only [Function.comp_apply,answer]
    cases binary (p.1 ++ denials p.2.2) <;> rfl)

theorem fast_poly : ComputableInPolyTime fast C O := by
  let shape := id'.prod prepare_poly
  let stock := snd C S
  let phase := (fst C S).prod (stock.prod (close_poly.comp stock))
  exact widthCheck_poly.ite ((answer_poly.comp phase).comp shape) (const (some false))

def solve (f : CNF Nat) : Option Bool := (fast f).orElse (fun _ => CofactorLearning.solve f)

theorem solve_exact : Correct solve := by
  intro f b hit
  cases ran : fast f with
  | none => exact CofactorLearning.solve_exact f b (by simpa [solve,ran] using hit)
  | some a => exact fast_exact f b (ran.trans (by simpa [solve,ran] using hit))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback
