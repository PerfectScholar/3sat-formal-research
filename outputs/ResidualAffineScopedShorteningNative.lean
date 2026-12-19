import ResidualAffineScopedShortening
import ResidualHornPairNative

/-! Native cost includes extraction, normalization, deduplication, queries and reconstruction. -/
namespace CanonicalResidual.AffineScopedShortening

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity

set_option maxHeartbeats 1200000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Sc := encPair N (encPair N N)
private abbrev J := encPair Sc B
private abbrev Js := encList J
private abbrev K := XORSAT.encoding

private theorem order2_poly : ComputableInPolyTime order2 (encPair N N) (encPair N N) :=
  ((binary_le' (fst N N) (snd N N)).ite id' ((snd N N).prod (fst N N))).of_enc_eq
    (fun p => by simp [order2])

private theorem order3_poly : ComputableInPolyTime order3 Sc Sc := by
  let head := fst N (encPair N N)
  let tail := snd N (encPair N N)
  let first := order2_poly.comp (head.prod tail.fst')
  let back := order2_poly.comp (first.snd'.prod tail.snd')
  let front := order2_poly.comp (first.fst'.prod back.fst')
  exact front.fst'.prod (front.snd'.prod back.snd')

private theorem slot_poly (i : Nat) :
    ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) R L := by
  rw [show (fun r : Clause Nat => r.getD i (0,false)) = fun r => r[i]?.getD (0,false)
    from funext fun _ => List.getD_eq_getElem?_getD]
  exact listGetDWithInput id' (const i) (0,false)

private theorem length3_poly : ComputableInPolyTime
    (fun r : Clause Nat => decide (r.length = 3)) R B :=
  decide_eq' (length_list L) (const (encOut := encUnary) 3)

private theorem scopeAt_poly : ComputableInPolyTime (fun r : Clause Nat =>
    order3 ((r.getD 0 (0,false)).1,(r.getD 1 (0,false)).1,(r.getD 2 (0,false)).1)) R Sc :=
  order3_poly.comp ((slot_poly 0).fst'.prod ((slot_poly 1).fst'.prod (slot_poly 2).fst'))

theorem support_poly : ComputableInPolyTime support R (encOption Sc) := by
  have machine := length3_poly.ite ((optionSome Sc).comp scopeAt_poly) (const none)
  exact machine.of_enc_eq (fun r => by rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> rfl)

theorem options_poly {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime (Option.toList (α := A)) (encOption e) (encList e) := by
  have one : ComputableInPolyTime (fun p : Option A × A => [p.2])
      (encPair (encOption e) e) (encList e) := cons' (snd (encOption e) e) (const [])
  have machine := optionElimWithInput (body := fun (_ : Option A) (a : A) => [a])
    (id' (encIn := encOption e)) (const []) one
  exact machine.of_enc_eq (fun p => by cases p <;> rfl)

theorem flatMap_options {A D : Type} (f : A → Option D) (xs : List A) :
    xs.flatMap (fun x => (f x).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : f a <;> simp [h,ih]

private theorem choices_poly : ComputableInPolyTime choices Sc Js :=
  cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))

theorem jobs_poly : ComputableInPolyTime jobs C Js := by
  let Ss := encList Sc
  have scopes := flatMapWithInput (f := fun (_ : CNF Nat) r => (support r).toList)
    (id' (encIn := C)) (((options_poly Sc).comp support_poly).comp (snd C R))
  have listJobs := flatMapWithInput (f := fun (_ : List Scope) => choices)
    (id' (encIn := Ss)) (choices_poly.comp (snd Ss Sc))
  have machine := listJobs.comp ((AutarkyProfile.dedup_poly Sc).comp scopes)
  exact machine.of_enc_eq (fun r => by simp only [jobs,Function.comp_apply,flatMap_options])

private theorem equation_poly : ComputableInPolyTime equation J (encAffineEquation N) := by
  unfold equation labels
  fun_prop

theorem batch_poly : ComputableInPolyTime batch (encPair K Js) (encPair B Js) := by
  let tags := snd K Js
  let request := AffineSharedElimination.run_poly.comp ((fst K Js).prod ((map equation_poly).comp tags))
  let replies := encPair B (encList B)
  let live := (snd Js replies).fst'
  let hits := (snd Js replies).snd'
  have select_poly : ComputableInPolyTime select (encPair Js (encList B)) Js :=
    (map (fst J B)).comp ((filter (snd J B)).comp (zip J B))
  exact (live.prod (select_poly.comp ((fst Js replies).prod hits))).comp (tags.prod request)

private theorem denial_poly : ComputableInPolyTime (fun r : Clause Nat =>
    denial (r.getD 0 (0,false)) (r.getD 1 (0,false)) (r.getD 2 (0,false))) R B := by
  let part := fun i : Nat => bool_not.comp (slot_poly i).snd'
  let first := bool_xor.comp ((part 0).prod (part 1))
  exact bool_xor.comp (first.prod (part 2))

theorem cut_poly : ComputableInPolyTime (fun p : List Job × Clause Nat => cut p.1 p.2)
    (encPair Js R) (encOption R) := by
  let row := snd Js R
  let tags := fst Js R
  let norm := scopeAt_poly.comp row
  let bit := denial_poly.comp row
  let delete := contains tags (norm.prod (bool_not.comp bit))
  let shorten := contains tags (norm.prod bit)
  let two := cons' ((slot_poly 0).comp row) (cons' ((slot_poly 1).comp row) (const []))
  let keep := (optionSome R).comp row
  let lower := delete.ite (const none) (shorten.ite ((optionSome R).comp two) keep)
  have machine := (HornPair.tautology_poly.comp row).ite (const none)
    ((length3_poly.comp row).ite lower keep)
  exact machine.of_enc_eq (fun ⟨qs,r⟩ => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> rfl)

private theorem body_poly : ComputableInPolyTime
    (fun p : List Job × CNF Nat => p.2.filterMap (cut p.1)) (encPair Js C) C := by
  have rowwork := ((options_poly R).comp cut_poly).comp ((fst (encPair Js C) R).fst'.prod (snd (encPair Js C) R))
  have machine := flatMapWithInput (f := fun p : List Job × CNF Nat => fun r => (cut p.1 r).toList)
    (snd Js C) rowwork
  exact machine.of_enc_eq (fun p => congrArg C ((flatMap_options (cut p.1) p.2).symm))

theorem prepare_poly : ComputableInPolyTime prepare C (encPair B (encPair K C)) := by
  let data := (AffineCertificate.extract_poly.prod (id'.prod jobs_poly))
  let k := fst K (encPair C Js)
  let input := (snd K (encPair C Js)).fst'
  let work := (snd K (encPair C Js)).snd'
  let batchResult := batch_poly.comp (k.prod work)
  let retain := k.prod input
  let Packet := encPair (encPair K C) (encPair B Js)
  let facts := snd (encPair K C) (encPair B Js)
  let source := fst (encPair K C) (encPair B Js)
  let lower := body_poly.comp (facts.snd'.prod source.snd')
  have build : ComputableInPolyTime
      (fun p : (XORSAT.System × CNF Nat) × (Bool × List Job) =>
        (p.2.1,(p.1.1,p.1.2.filterMap (cut p.2.2)))) Packet (encPair B (encPair K C)) :=
    facts.fst'.prod (source.fst'.prod lower)
  exact (build.comp ((retain.prod batchResult).comp data)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.AffineScopedShortening
