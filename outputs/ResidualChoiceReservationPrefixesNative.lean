import ResidualChoiceReservationPrefixes
import ResidualChoiceReservationRankNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationPrefixes

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev M := encPair encUnary encOptionLabel
private abbrev E := encPair M M
private abbrev ES := encList E
private abbrev State := (Input × Plan) × Plan
private abbrev Board := encPair Q ES
private abbrev EncState := encPair Board ES

theorem passes_poly :
    ComputableInPolyTime (fun p : (Input × Plan) × Nat => passes p.1.1 p.1.2 p.2)
      (encPair Board encUnary) encBool := by
  let board := fst Board encUnary
  have verified := clean_poly.comp board.snd'
  exact (verified.ite ReservationRank.planProbe_poly (const false)).of_enc_eq
    (fun p => by cases h : clean p.1.2 <;> simp [passes,h])

theorem walk_poly (n : Nat) : ComputableInPolyTime (fun p : State => walk p.1.1 p.1.2 p.2 n)
    EncState encBool := by
  induction n with
  | zero => exact const true
  | succ n ih =>
    let state := fst EncState E
    let e := snd EncState E
    have chosen := cons' e state.snd'
    have good := passes_poly.comp ((state.fst'.fst'.prod chosen).prod (const n))
    have later := ih.comp (state.fst'.prod chosen)
    exact anyWithInput (test := fun (p : State) a =>
      if passes p.1.1 (a :: p.2) n then walk p.1.1 p.1.2 (a :: p.2) n else false)
      (fst Board ES).snd' (good.ite later (const false))

theorem searchWith_poly (d : Nat) :
    ComputableInPolyTime (fun p : Input × Plan => searchWith p.1 p.2 d) Board encBool := by
  let allowed := snd Q ES
  have short := unary_lt' ((length_list E).comp allowed) (const d)
  by_cases zero : d = 0
  · subst d
    have board := (fst Q ES).prod (const (encOut := ES) [])
    have run := passes_poly.comp (board.prod (const 0))
    exact run.of_enc_eq (fun p => by simp [searchWith])
  · have run := (walk_poly d).comp ((id' (encIn := Board)).prod (const (encOut := ES) []))
    exact (short.ite (const false) run).of_enc_eq (fun p => by simp [searchWith,zero,decide_eq_true_eq])

theorem search_poly (d : Nat) : ComputableInPolyTime (fun q => search q d) Q encBool :=
  (searchWith_poly d).comp (id'.prod (HallProbe.candidates_poly d))

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption encBool) :=
  measured_poly cap search_poly

def solveTrimmed (cap : Nat) (q : Input) : Option Bool := solve cap (HallProbe.Induced.trim q)

theorem solveTrimmed_same {q : Input} (shape : Shape q) (cap : Nat) :
    solveTrimmed cap q = Deficit.solve cap q :=
  (solve_same (HallProbe.Induced.trim_shape shape) cap).trans (HallProbe.Induced.solveTrim_same shape cap)

theorem solveTrimmed_poly (cap : Nat) : ComputableInPolyTime (solveTrimmed cap) Q (encOption encBool) :=
  (solve_poly cap).comp HallProbe.Induced.trim_poly

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationPrefixes
