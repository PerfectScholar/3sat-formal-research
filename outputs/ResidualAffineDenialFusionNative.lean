import ResidualAffineDenialFusion
import ResidualAffineDisjointCoverNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encNames encSystem)
open AffineClauseVolume (deny_poly)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
abbrev encQuery := encPair encSystem encCNF
private abbrev encClauses := encPair encRow encRow
private abbrev encCut := encPair encRow encCNF
private abbrev encChoice := encPair encClauses encCNF
private abbrev encTry := encPair encQuery encClauses
private abbrev encStep := encPair encQuery encCNF

theorem pinOpp_poly : ComputableInPolyTime (fun l : Literal Nat => AffineClauseLearning.pin (AffineClauseVolume.opposite l))
    encLit encEqn :=
  AffineClauseLearning.pin_poly.comp ((fst encNat encBool).prod (bool_not.comp (snd encNat encBool)))

theorem containsDenial_poly : ComputableInPolyTime containsDenial (encPair encSystem encClauses) encBool := by
  let arg := encPair encSystem encClauses
  let ctx := fst arg encLit
  have base := listAppend' (deny_poly.comp ctx.snd'.fst') ctx.fst'
  have test := AffineWidthTwo.implies_poly.comp (base.prod (pinOpp_poly.comp (snd arg encLit)))
  exact allWithInput (snd encSystem encClauses).snd' test

attribute [local irreducible] containsDenial AffineClauseLearning.compatible

theorem fuses_poly : ComputableInPolyTime fuses (encPair (encPair encSystem encClauses) encRow) encBool := by
  let pair := encPair encSystem encClauses
  let c := fst pair encRow
  let t := snd pair encRow
  let u := containsDenial_poly.comp (c.fst'.prod (c.snd'.fst'.prod t))
  let v := containsDenial_poly.comp (c.fst'.prod (c.snd'.snd'.prod t))
  let fixed := listAppend' (deny_poly.comp t) c.fst'
  let test := AffineClauseLearning.compatible_poly.comp (fixed.prod c.snd')
  exact (bool_and' (bool_and' u v) (bool_not.comp test)).of_enc_eq (fun _ => rfl)

private theorem cuts_poly : ComputableInPolyTime cuts encCNF (encList encCut) := by
  let item := encPair encRow encUnary
  let a := fst encCNF item
  let p := snd encCNF item
  have left := listTakeWithInput a p.snd'
  have right := listDropWithInput a (unary_add' p.snd' (const 1))
  exact mapWithInput (zipIdx encRow) (p.fst'.prod (listAppend' left right))

private theorem pairs_poly : ComputableInPolyTime pairs encCNF (encList encChoice) := by
  let arg := encPair encCNF encCut
  let p := fst arg encCut
  let c := snd arg encCut
  have tail := cuts_poly.comp (snd encCNF encCut).snd'
  have rows : ComputableInPolyTime (fun p : CNF Nat × Cut => (cuts p.2.2).map fun d => ((p.2.1,d.1),d.2))
      arg (encList encChoice) := mapWithInput tail ((p.snd'.fst'.prod c.fst').prod c.snd')
  exact flatMapWithInput cuts_poly rows

private theorem shorts_poly (k : Nat) : ComputableInPolyTime (fun l => shorts l k) (encList encLit) encCNF := by
  induction k with
  | zero => exact const ([[]] : CNF Nat)
  | succ k ih =>
    let inList := encList encLit
    let arg := encPair inList encLit
    let q := fst arg encRow
    have prepend : ComputableInPolyTime (fun p : List (Literal Nat) × Literal Nat => (shorts p.1 k).map (p.2 :: ·))
        arg encCNF := mapWithInput (ih.comp (fst inList encLit)) (cons' q.snd' (snd arg encRow))
    exact cons' (const ([] : Clause Nat)) (flatMapWithInput (id' (encIn := inList)) prepend)

theorem pool_poly : ComputableInPolyTime pool encQuery encCNF := by
  have raw := listAppend' (AffineRows.labels_poly.comp (fst encSystem encCNF))
    ((CNF.computableInPolyTime_distinctVars encNat).comp (snd encSystem encCNF))
  have names := (AutarkyProfile.dedup_poly encNat).comp raw
  have lit (b : Bool) : ComputableInPolyTime (fun p : Query × Nat => (p.2,b)) (encPair encQuery encNat) encLit :=
    (snd encQuery encNat).prod (const b)
  have alpha := flatMapWithInput (f := fun (_ : Query) v => [(v,false),(v,true)]) names
    (cons' (lit false) (cons' (lit true) (const ([] : List (Literal Nat)))))
  exact (shorts_poly 3).comp alpha

private theorem tryPair_poly : ComputableInPolyTime tryPair encTry (encOption encRow) := by
  let p := fst encQuery encClauses
  let c := snd encQuery encClauses
  let arg := fst encTry encRow
  have check := fuses_poly.comp ((arg.fst'.fst'.prod arg.snd').prod (snd encTry encRow))
  exact findWithInput (cons' c.fst' (cons' c.snd' p.snd')) check

attribute [local irreducible] tryPair

private theorem pick_poly : ComputableInPolyTime pick encStep (encOption encChoice) := by
  let arg := fst encStep encChoice
  let choice := snd encStep encChoice
  have clause := tryPair_poly.comp (arg.fst'.prod choice.fst')
  have success := optionElimWithInput (encC := encBool) (body := fun (_ : (Context × CNF Nat) × Choice) (_ : Clause Nat) => true)
    clause (const false) (const true)
  have isSome : ComputableInPolyTime (fun p : (Context × CNF Nat) × Choice => (tryPair (p.1.1,p.2.1)).isSome)
      (encPair encStep encChoice) encBool := success.of_enc_eq (fun p => by
    simp only [Function.comp_apply]
    cases tryPair (p.1.1,p.2.1) <;> rfl)
  exact findWithInput (pairs_poly.comp (snd encQuery encCNF)) isSome

attribute [local irreducible] pick

private theorem step_poly : ComputableInPolyTime (fun p : Context × CNF Nat => step p.1 p.2)
    encStep encCNF := by
  let arg := encPair encStep encChoice
  let ctx := fst encStep encChoice
  let c := snd encStep encChoice
  have chosen := tryPair_poly.comp (ctx.fst'.prod c.fst')
  let deeper := fst arg encRow
  have tail := cons' (snd arg encRow) deeper.snd'.snd'
  have combine : ComputableInPolyTime (fun p : (Context × CNF Nat) × Choice =>
      (tryPair (p.1.1,p.2.1)).elim p.1.2 (· :: p.2.2)) arg encCNF :=
    optionElimWithInput (body := fun (p : (Context × CNF Nat) × Choice) t => t::p.2.2)
    chosen ctx.snd' tail
  have machine := optionElimWithInput (body := fun (p : Context × CNF Nat) cut =>
    (tryPair (p.1,cut.1)).elim p.2 (· :: cut.2)) pick_poly (snd encQuery encCNF) combine
  exact machine

private theorem count_bound (rs allowed : CNF Nat) (scope : rs ⊆ allowed) :
    (encCNF rs).length ≤ rs.length * (encCNF allowed).length := by
  induction rs with
  | nil => simp [encCNF]
  | cons c rest ih =>
    have hi := length_encList_sublist encRow (List.singleton_sublist.mpr (scope List.mem_cons_self))
    have ti := ih (fun _ h => scope (List.mem_cons_of_mem _ h))
    change ((encList encRow) rest).length ≤ rest.length * ((encList encRow) allowed).length at ti
    change ((encList encRow) (c::rest)).length ≤ (c::rest).length * ((encList encRow) allowed).length
    simp only [encList_cons,length_frame,List.length_append,encList_nil,List.length_nil,Nat.add_zero] at hi
    simp only [encList_cons,length_frame,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem normalize_poly : ComputableInPolyTime normalize encQuery encCNF := by
  let f := snd encSystem encCNF
  let count := (length_list encRow).comp f
  have allowed := listAppend' f pool_poly
  have ctx := (fst encSystem encCNF).prod pool_poly
  have fuel : PolyBounded (fun q : Query => (encQuery q).length) fun q => q.2.length := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using count.polyBounded_length
  refine iterateWith (par := setup) (step := step) ctx count f step_poly (fuel.mul allowed.polyBounded_length) ?_
  intro q i _
  let lim := q.2 ++ pool q
  have inv (j : Nat) : ((step (setup q))^[j] q.2).length ≤ q.2.length ∧ ((step (setup q))^[j] q.2) ⊆ lim := by
    induction j with
    | zero => exact ⟨le_rfl,fun _ h => List.mem_append_left _ h⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · by_cases eq : step (setup q) ((step (setup q))^[j] q.2) = ((step (setup q))^[j] q.2)
        · simpa only [eq] using ih.1
        · exact (step_decreases eq).le.trans ih.1
      · intro r hit
        exact (step_members hit).elim (fun prev => ih.2 prev) (List.mem_append_right _)
  exact (count_bound _ lim (inv i).2).trans (Nat.mul_le_mul_right _ (inv i).1)

end CanonicalResidual.PhaseJoin.AffineDenialFusion

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.fuses_poly
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.normalize_poly
