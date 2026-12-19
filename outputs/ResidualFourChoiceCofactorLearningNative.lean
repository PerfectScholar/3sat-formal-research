import ResidualFourChoiceCofactorLearning
import ResidualFourChoiceClauseInputNative
import ResidualBinarySaturationNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encPair L L
private abbrev O := encOption encBool
private abbrev EncReport := encPair K O
private abbrev Reports := encList EncReport

theorem cofactor_poly : ComputableInPolyTime (fun p : CNF Nat × Key => cofactor p.1 p.2)
    (encPair encCNF K) encCNF := by
  let key := snd encCNF K
  let l := key.fst'
  let r := key.snd'
  let allowed := bool_or' (bool_not.comp (beq l.fst' r.fst')) (beq l.snd' r.snd')
  let one := TwoTerminal.restrict_poly.comp ((fst encCNF K).prod l)
  exact allowed.ite (TwoTerminal.restrict_poly.comp (one.prod r)) (const (encOut := encCNF) [[]])

theorem catalogue_poly : ComputableInPolyTime catalogue encCNF R :=
  (AutarkyProfile.dedup_poly L).comp (flatten L)

theorem keys_poly : ComputableInPolyTime keys encCNF (encList K) := by
  let Q := encPair encCNF L
  let left := (fst Q L).snd'
  let right := snd Q L
  let valid := bool_or' (binary_lt' left.fst' right.fst') (beq left right)
  have candidates := filterWithInput (test := fun (p : CNF Nat × Literal Nat) m => canonical p.2 m)
    (catalogue_poly.comp (fst encCNF L)) valid
  have bits := mapWithInput (f := fun (p : CNF Nat × Literal Nat) m => (p.2,m)) candidates
    (left.prod right)
  exact flatMapWithInput (f := fun (f : CNF Nat) l =>
    ((catalogue f).filter (canonical l)).map (l,·)) catalogue_poly bits

theorem reports_poly {run : Oracle} (poly : ComputableInPolyTime run encCNF O) :
    ComputableInPolyTime (reports run) encCNF Reports := by
  let key := snd encCNF K
  exact mapWithInput (f := fun (f : CNF Nat) p => (p,run (cofactor f p))) keys_poly
    (key.prod (poly.comp cofactor_poly))

private theorem denial_poly : ComputableInPolyTime denial K R := by
  let first := fst L L
  let second := snd L L
  let flip : ComputableInPolyTime opposite L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  let head := flip.comp first
  let tail := cons' (flip.comp second) (const (encOut := R) [])
  exact (beq first second).ite (cons' head (const (encOut := R) [])) (cons' head tail)

theorem negRows_poly : ComputableInPolyTime negRows Reports encCNF := by
  let rejected := beq (snd K O) (const (encOut := O) (some false))
  exact (ComputableInPolyTime.map (denial_poly.comp (fst K O))).comp (filter rejected)

private theorem affirmed_poly : ComputableInPolyTime affirmed Reports encBool := by
  unfold affirmed
  exact anyWithInput (test := fun (_ : List Report) (r : Report) => r.2 == some true)
    (id' (encIn := Reports)) (beq ((snd Reports EncReport).snd') (const (encOut := O) (some true)))

theorem finish_poly {run : Oracle} (poly : ComputableInPolyTime run encCNF O) :
    ComputableInPolyTime (fun p : CNF Nat × List Report => finish run p.1 p.2)
      (encPair encCNF Reports) O := by
  let input := encPair encCNF Reports
  let prior := fst encCNF Reports
  let rs := snd encCNF Reports
  let enlarged := listAppend' prior (negRows_poly.comp rs)
  let ran := poly.comp enlarged
  have next : ComputableInPolyTime
      (fun p : CNF Nat × List Report => (run (p.1 ++ negRows p.2)).orElse (fun _ => run p.1)) input O := by
    have runEither := optionElimWithInput (body := fun (_ : CNF Nat × List Report) b => some b)
      ran (poly.comp prior) ((optionSome encBool).comp (snd input encBool))
    exact runEither.of_enc_eq (fun p => by
      simp only [Function.comp_apply]
      cases run (p.1 ++ negRows p.2) <;> rfl)
  have empty : ComputableInPolyTime (fun p : CNF Nat × List Report => (negRows p.2).isEmpty)
      input encBool :=
    (decide_eq' ((length_list R).comp (negRows_poly.comp rs)) (const 0)).of_enc_eq (fun p => by
      simp only [Function.comp_apply]
      apply congrArg encBool
      apply Bool.eq_iff_iff.mpr
      simp [List.isEmpty_iff])
  exact (affirmed_poly.comp rs).ite (const (encOut := O) (some true)) (empty.ite (poly.comp prior) next)

theorem solveWith_poly {run : Oracle} (poly : ComputableInPolyTime run encCNF O) :
    ComputableInPolyTime (solveWith run) encCNF O :=
  widthCheck_poly.ite ((finish_poly poly).comp (id'.prod (reports_poly poly))) (const (some false))

def inspect (s : LocalBinary.State) : Option Bool :=
  if TwoSAT.solve s.1 then
    if s.2.isEmpty then some true else none
  else some false

def binary (f : CNF Nat) : Option Bool :=
  if widthCheck f then inspect (LocalBinary.start f) else some false

theorem binary_exact : Correct binary := by
  intro f b ran
  by_cases yes : widthCheck f = true
  · let s := LocalBinary.start f
    have hit : inspect s = some b := by simpa [binary,yes,s] using ran
    have width := (widthCheck_exact f).mp yes
    have thin : ∀ c ∈ s.1,c.length ≤ 2 := LocalBinary.start_binary f
    cases base : TwoSAT.solve s.1 with
    | false =>
        have eq : false = b := by simpa [inspect,base] using hit
        refine iff_of_false (eq ▸ Bool.false_ne_true) ?_
        rintro ⟨_,a,model⟩
        have all := (LocalBinary.start_eval f a).trans model
        change (s.1 ++ s.2).eval a = true at all
        rw [CNF.eval_append,Bool.and_eq_true] at all
        have sat : s.1 ∈ TwoSAT := mem_TwoSAT.mpr ⟨thin,a,all.1⟩
        exact Bool.false_ne_true (base.symm.trans ((TwoSAT.solve_eq_true_iff_mem _).mpr sat))
    | true =>
        cases empty : s.2.isEmpty with
        | false => simp [inspect,base,empty] at hit
        | true =>
            have eq : true = b := by simpa [inspect,base,empty] using hit
            obtain ⟨_,a,model⟩ := mem_TwoSAT.mp ((TwoSAT.solve_eq_true_iff_mem _).mp base)
            have before : (s.1 ++ s.2).eval a = true := by
              simpa [List.isEmpty_iff.mp empty] using model
            exact ⟨fun _ => ⟨width,a,(LocalBinary.start_eval f a).symm.trans before⟩,fun _ => eq.symm⟩
  · have eq : false = b := by simpa [binary,yes] using ran
    exact iff_of_false (eq ▸ Bool.false_ne_true) (fun member => yes ((widthCheck_exact f).mpr member.1))

theorem binary_poly : ComputableInPolyTime binary encCNF O := by
  let states := LocalBinary.encState
  have empty : ComputableInPolyTime (fun s : LocalBinary.State => s.2.isEmpty) states encBool := by
    fun_prop
  have solved := TwoSAT.computableInPolyTime_solve.comp (fst encCNF encCNF)
  have check : ComputableInPolyTime inspect states O :=
    solved.ite (empty.ite (const (some true)) (const none)) (const (some false))
  exact widthCheck_poly.ite (check.comp LocalBinary.start_poly) (const (some false))

def fast (f : CNF Nat) : Option Bool := solveWith binary f

theorem fast_exact : Correct fast := solveWith_exact binary_exact

theorem fast_poly : ComputableInPolyTime fast encCNF O := solveWith_poly binary_poly

def solve (f : CNF Nat) : Option Bool := (fast f).orElse (fun _ => solveRaw f)

theorem solve_exact : Correct solve := by
  intro f b hit
  cases ans : fast f with
  | none => exact solveRaw_exact (by simpa [solve,ans] using hit)
  | some a => exact fast_exact f b (ans.trans (by simpa [solve,ans] using hit))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning
