import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsSchedule

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev F := encForm
private abbrev T := encTriple
private abbrev K := encList N
private abbrev R := encPair E K
private abbrev X := encPair Q R
private abbrev O := encOption Q

private theorem orderedPoly : ComputableInPolyTime (fun p : Ends => (min p.1 p.2,max p.1 p.2)) E E := by
  let a := fst N N
  let b := snd N N
  refine ((binary_lt' b a).ite (b.prod a) (a.prod b)).of_enc_eq ?_
  rintro ⟨x,y⟩
  by_cases h : y < x
  · simp [h,min_eq_right h.le,max_eq_left h.le]
  · have order := Nat.le_of_not_gt h
    simp [h,min_eq_left order,max_eq_right order]

theorem coalesce_poly : ComputableInPolyTime (fun p : Ends × Nat => coalesce p.1 p.2) (encPair E N) N := by
  let ends := orderedPoly.comp (fst E N)
  let x := snd E N
  refine ((beq x ends.snd').ite ends.fst' x).of_enc_eq ?_
  rintro ⟨p,x⟩
  by_cases h : x = max p.1 p.2 <;> simp [coalesce,h]

private theorem renamedRow_poly : ComputableInPolyTime (fun p : Ends × Triple => Pivot.rename (coalesce p.1) p.2)
    (encPair E T) T := by
  let p := fst E T
  let r := snd E T
  have a := coalesce_poly.comp (p.prod r.fst')
  have b := coalesce_poly.comp (p.prod r.snd'.fst')
  have c := coalesce_poly.comp (p.prod r.snd'.snd')
  exact (a.prod (b.prod c)).of_enc_eq (fun _ => rfl)

theorem quotient_poly : ComputableInPolyTime (fun p : Query × Ends => quotient p.1 p.2) (encPair Q E) Q := by
  let q := fst Q E
  let p := snd Q E
  have rename := renamedRow_poly.comp ((fst (encPair Q E) T).snd'.prod (snd (encPair Q E) T))
  have rows := mapWithInput (f := fun (p : Query × Ends) r => Pivot.rename (coalesce p.2) r) q.fst' rename
  have s := coalesce_poly.comp (p.prod q.snd'.fst')
  have t := coalesce_poly.comp (p.prod q.snd'.snd')
  exact rows.prod (s.prod t)

theorem summarized_poly : ComputableInPolyTime (fun p : (Query × Region) × Bool =>
    summarized p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair X B) Q := by
  let q := (fst X B).fst'
  let r := (fst X B).snd'
  have reduced := (Ports.exterior_poly.comp (q.fst'.prod r.snd')).prod q.snd'
  exact (snd X B).ite reduced (quotient_poly.comp (reduced.prod r.fst'))

private theorem tautology_poly : ComputableInPolyTime tautology T B := by
  let r := snd N E
  let x := fst N E
  exact bool_or' (beq x r.fst') (beq x r.snd')

theorem cleaned_poly : ComputableInPolyTime cleaned F F :=
  filter (bool_not.comp tautology_poly)

private theorem equalityRow_poly : ComputableInPolyTime equalityRow T B := by
  let r := snd N E
  exact beq r.fst' r.snd'

private theorem withoutRow_poly : ComputableInPolyTime (fun p : Form × Triple => withoutRow p.1 p.2)
    (encPair F T) F := by
  let r := (fst (encPair F T) T).snd'
  let t := snd (encPair F T) T
  exact filterWithInput (test := fun (p : Form × Triple) t => t != p.2) (fst F T)
    (ComputableInPolyTime.bne t r)

theorem cleanStep_poly : ComputableInPolyTime cleanStep Q O := by
  let f := cleaned_poly.comp (fst F E)
  have found := findWithInput (test := fun (_ : Query) (r : Triple) => equalityRow r)
    f (equalityRow_poly.comp (snd Q T))
  let q := fst Q T
  let r := snd Q T
  have outRows := withoutRow_poly.comp ((f.comp q).prod r)
  have trimmed := outRows.prod q.snd'
  have quotientWith := quotient_poly.comp (trimmed.prod (r.fst'.prod r.snd'.fst'))
  have shrink := unary_lt' ((length_list T).comp f) ((length_list T).comp (fst F E))
  have cleanup := shrink.ite ((optionSome Q).comp (f.prod (snd F E))) (const none)
  have run := optionElimWithInput (body := fun (q : Query) r =>
    some (quotient (withoutRow (cleaned q.1) r,q.2) (r.1,r.2.1)))
    found cleanup ((optionSome Q).comp quotientWith)
  exact run.of_enc_eq (fun q => by cases h : (cleaned q.1).find? equalityRow <;> simp [cleanStep,h])

theorem keys_poly : ComputableInPolyTime keys Q K := by
  let p := snd F E
  have raw := cons' p.fst' (cons' p.snd' (Pivot.names_poly.comp (fst F E)))
  exact (AutarkyProfile.dedup_poly N).comp raw

theorem pairs_poly : ComputableInPolyTime pairs K (encList E) := by
  let p := encPair K N
  let a := (fst p N).snd'
  let b := snd p N
  have above := filterWithInput (test := fun (p : Names × Nat) b => p.2 < b)
    (fst K N) (binary_lt' a b)
  have make := mapWithInput (f := fun (p : Names × Nat) b => (p.2,b)) above (a.prod b)
  exact flatMapWithInput (f := fun (ns : Names) a => (ns.filter (fun b => a < b)).map (fun b => (a,b))) id' make

theorem regions_poly : ComputableInPolyTime regions Q (encList R) := by
  let k := encPair Q E
  let qs := fst Q E
  let e := snd Q E
  have inside := Ports.parts_poly.comp (qs.fst'.prod e)
  have each := mapWithInput (f := fun (p : Query × Ends) ns => (p.2,ns)) inside ((fst k K).snd'.prod (snd k K))
  exact flatMapWithInput (f := fun (q : Query) p => (parts q.1 p).map fun r => (p,r))
    (pairs_poly.comp keys_poly) each

theorem proposal_poly : ComputableInPolyTime (fun p : Query × Region => proposal p.1 p.2) X O := by
  let q := fst Q R
  let w := snd Q R
  have rows := Ports.body_poly.comp (q.fst'.prod w.snd')
  have empty : ComputableInPolyTime (List.isEmpty : Form → Bool) F B := by fun_prop
  have guard := bool_and' (bool_not.comp (empty.comp rows)) Ports.checkRegion_poly
  have asked := Branch.solve_poly.comp (rows.prod w.fst')
  have done := optionElimWithInput (body := fun (p : Query × Region) answer =>
    some (summarized p.1 p.2.1 p.2.2 answer)) asked (const none) ((optionSome Q).comp summarized_poly)
  refine (guard.ite done (const none)).of_enc_eq ?_
  rintro ⟨q,r⟩
  by_cases h : (!List.isEmpty (body q.1 r.2) && checkRegion q r.1 r.2) = true
  · cases h' : Branch.solve (body q.1 r.2,r.1) <;> simp [proposal,h,h']
  · simp [proposal,h]

theorem firstAvailable_poly : ComputableInPolyTime firstAvailable (encList O) O := by
  let L := encList O
  have active := optionElimWithInput (encC := B) (body := fun (_ : List (Option Query) × Option Query) (_ : Query) => true)
    (snd L O) (const false) (const true)
  have test : ComputableInPolyTime (fun p : List (Option Query) × Option Query => p.2.isSome) (encPair L O) B :=
    active.of_enc_eq (fun p => by cases p.2 <;> simp)
  have first := findWithInput (test := fun (_ : List (Option Query)) (x : Option Query) => x.isSome) id' test
  have out := optionElimWithInput (body := fun (_ : List (Option Query)) x => x) first (const none) (snd L O)
  exact out.of_enc_eq (fun xs => by cases h : xs.find? Option.isSome <;> simp [firstAvailable,h])

theorem select_poly : ComputableInPolyTime select Q O := by
  have all := mapWithInput (f := fun (q : Query) r => proposal q r) regions_poly proposal_poly
  have keep := (optionSome Q).comp (snd Q Q)
  have run := optionElimWithInput (body := fun (_ : Query) out => some out)
    cleanStep_poly (firstAvailable_poly.comp all) keep
  exact run.of_enc_eq (fun q => by cases h : cleanStep q <;> simp [select,h])

theorem step_poly : ComputableInPolyTime step Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) (q : Query) => q)
    select_poly id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select q <;> simp [step,h])

theorem quotient_bits (q : Query) (p : Ends) : (Q (quotient q p)).length ≤ (Q q).length := by
  have nat (x : Nat) := length_encNat_mono (coalesce_le p x)
  have rows : (F (q.1.map (Pivot.rename (coalesce p)))).length ≤ (F q.1).length := by
    apply length_encList_map_le T T
    intro r _
    simp only [T,encTriple,Pivot.rename,length_encPair]
    have a := nat r.1
    have b := nat r.2.1
    have c := nat r.2.2
    omega
  have s := nat q.2.1
  have t := nat q.2.2
  simp only [Q,E,N,quotient,length_encPair]
  change (encForm (q.1.map (Pivot.rename (coalesce p)))).length ≤ (encForm q.1).length at rows
  omega

private theorem retained_bits {q : Query} {f : Form} (sub : f.Sublist q.1) :
    (Q (f,q.2)).length ≤ (Q q).length := by
  have bits : (encForm f).length ≤ (encForm q.1).length := length_encList_sublist T sub
  simp only [Q,length_encPair]
  omega

theorem summarized_bits (q : Query) (ports : Ends) (inside : Names) (answer : Bool) :
    (Q (summarized q ports inside answer)).length ≤ (Q q).length := by
  have kept : (Q (exterior q.1 inside,q.2)).length ≤ (Q q).length :=
    retained_bits (exterior_sublist ..)
  cases answer
  · change (Q (quotient (exterior q.1 inside,q.2) ports)).length ≤ (Q q).length
    exact (quotient_bits ..).trans kept
  · exact kept

theorem cleanStep_bits {q out : Query} (result : cleanStep q = some out) :
    (Q out).length ≤ (Q q).length := by
  cases h : (cleaned q.1).find? equalityRow with
  | some r =>
    have eq : quotient (withoutRow (cleaned q.1) r,q.2) (r.1,r.2.1) = out := by
      simpa [cleanStep,h] using result
    rw [← eq]
    exact (quotient_bits ..).trans (retained_bits ((withoutRow_sublist ..).trans (cleaned_sublist _)))
  | none =>
    by_cases shorter : (cleaned q.1).length < q.1.length
    · have eq : (cleaned q.1,q.2) = out := by simpa [cleanStep,h,shorter] using result
      rw [← eq]
      exact retained_bits (cleaned_sublist _)
    · simp [cleanStep,h,shorter] at result

theorem step_bits (q : Query) : (Q (step q)).length ≤ (Q q).length := by
  cases h : select q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    rcases select_cases h with fromRows | ⟨r,_,fromRegion⟩
    · exact cleanStep_bits fromRows
    · obtain ⟨_,_,answer,_,rfl⟩ := proposal_known fromRegion
      exact summarized_bits q r.1 r.2 answer

theorem core_poly : ComputableInPolyTime core Q Q :=
  iterate_of_bounded_growth ((length_list T).comp (fst F E)) id' step_poly (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits q)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have first := Ports.solve_poly.comp core_poly
  have run := optionElimWithInput (body := fun (_ : Query) answer => some answer)
    first Ports.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : Ports.solve (core q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure
