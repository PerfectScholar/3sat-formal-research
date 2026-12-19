import ResidualPhaseAlias

/-! Binary-encoding cost of discovery and exact signed substitution. -/
namespace CanonicalResidual.PhaseJoin.Alias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Bucket (Query names encQuery)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encTarget := encPair encNat encBool
private abbrev encCheck := encPair encQuery encTarget

theorem frames_poly : ComputableInPolyTime frames encNetwork encCNF := by
  exact flatMapWithInput (f := fun (_ : Network) f => f.1)
    (id' (encIn := encNetwork)) (snd encNetwork encFactor).fst'

private theorem pairPresent_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Literal Nat × Literal Nat) => pairPresent p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encLit encLit)) encBool := by
  let pair := encPair encLit encLit
  let rows := fst encCNF pair
  let lits := snd encCNF pair
  let forward := cons' lits.fst' (cons' lits.snd' (const []))
  let backward := cons' lits.snd' (cons' lits.fst' (const []))
  exact bool_or' (contains rows forward) (contains rows backward)

theorem witnessed_poly :
    ComputableInPolyTime (fun p : Query × Target => witnessed p.1 p.2) encCheck encBool := by
  let query := fst encQuery encTarget
  let target := snd encQuery encTarget
  let f := frames_poly.comp query.fst'
  let v := query.snd'
  let w := target.fst'
  have first := pairPresent_poly.comp (f.prod ((v.prod (const false)).prod (w.prod (bool_not.comp target.snd'))))
  have second := pairPresent_poly.comp (f.prod ((v.prod (const true)).prod target))
  exact bool_and' (bool_and' (binary_lt' w v) first) second

private abbrev encCandidate := encPair encQuery encNat

private theorem checkedBit_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => witnessed p.1 (p.2,b)) encCandidate encBool :=
  witnessed_poly.comp' ((fst encQuery encNat).prod ((snd encQuery encNat).prod (const b)))

theorem find_poly : ComputableInPolyTime find encQuery (encOption encTarget) := by
  have check := bool_or' (checkedBit_poly false) (checkedBit_poly true)
  have picked := findWithInput (test := candidate) Bucket.boundary_poly check
  have mark : ComputableInPolyTime (fun p : Query × Nat => targetFor p.1 p.2) encCandidate encTarget :=
    (snd encQuery encNat).prod (bool_not.comp (checkedBit_poly false))
  refine (optionElimWithInput (body := fun q w => some (targetFor q w)) picked (const none)
    ((optionSome encTarget).comp mark)).of_enc_eq ?_
  intro q
  unfold find
  cases (Bucket.boundary q).find? (candidate q) <;> rfl

private abbrev Context := Nat × Target
private abbrev encContext := encPair encNat encTarget
private abbrev encPhases := encList encCNF

private theorem renameLit_poly :
    ComputableInPolyTime (fun p : Context × Literal Nat => renameLit p.1.1 p.1.2 p.2)
      (encPair encContext encLit) encLit := by
  let ctx := fst encContext encLit
  let lit := snd encContext encLit
  have out := ctx.snd'.fst'.prod (bool_xor.comp (lit.snd'.prod ctx.snd'.snd'))
  exact ite_decide (decide_eq' lit.fst' ctx.fst') out lit

set_option maxHeartbeats 1200000 in
private theorem renameRow_poly :
    ComputableInPolyTime (fun p : Context × Clause Nat => renameRow p.1.1 p.1.2 p.2)
      (encPair encContext encRow) encRow :=
  mapWithInput (f := fun (p : Context × Clause Nat) l => renameLit p.1.1 p.1.2 l)
    (snd encContext encRow) (renameLit_poly.comp ((fst (encPair encContext encRow) encLit).fst'.prod
      (snd (encPair encContext encRow) encLit)))

set_option maxHeartbeats 1200000 in
private theorem renameCNF_poly :
    ComputableInPolyTime (fun p : Context × CNF Nat => renameCNF p.1.1 p.1.2 p.2)
      (encPair encContext encCNF) encCNF :=
  mapWithInput (f := fun (p : Context × CNF Nat) r => renameRow p.1.1 p.1.2 r)
    (snd encContext encCNF) (renameRow_poly.comp ((fst (encPair encContext encCNF) encRow).fst'.prod
      (snd (encPair encContext encCNF) encRow)))

private theorem renameFactor_poly :
    ComputableInPolyTime (fun p : Context × Factor => renameFactor p.1.1 p.1.2 p.2)
      (encPair encContext encFactor) encFactor := by
  let inp := encPair encContext encFactor
  let ctx := fst encContext encFactor
  let f := snd encContext encFactor
  exact (renameCNF_poly.comp (ctx.prod f.fst')).prod
    (mapWithInput f.snd' (renameCNF_poly.comp ((fst inp encCNF).fst'.prod (snd inp encCNF))))

theorem substitute_poly : ComputableInPolyTime (fun p : Query × Target => substitute p.1 p.2)
    encCheck encNetwork := by
  let q := fst encQuery encTarget
  let context := q.snd'.prod (snd encQuery encTarget)
  exact mapWithInput q.fst'
    (renameFactor_poly.comp ((context.comp (fst encCheck encFactor)).prod (snd encCheck encFactor)))

private theorem renameLit_size {q : Query} {t : Target} (h : t.1 ≤ q.2) (l : Literal Nat) :
    (encLit (renameLit q.2 t l)).length ≤ (encLit l).length := by
  obtain ⟨v,b⟩ := l
  by_cases same : v = q.2
  · subst v
    have short := length_encNat_mono h
    unfold renameLit
    rw [ite_eq_left (show (q.2,b).1 = q.2 from rfl)]
    change (encPair encNat encBool (t.1,b ^^ t.2)).length ≤ (encPair encNat encBool (q.2,b)).length
    rw [length_encPair,length_encPair]
    change 2*(encNat t.1).length+1+(encBool (b ^^ t.2)).length ≤
      2*(encNat q.2).length+1+(encBool b).length
    simp only [encBool_apply,List.length_singleton]
    omega
  · simp [renameLit,same]

theorem substitute_size {q : Query} {t : Target} (seen : witnessed q t = true) :
    (encNetwork (substitute q t)).length ≤ (encNetwork q.1).length := by
  have row (r : Clause Nat) : (encRow (renameRow q.2 t r)).length ≤ (encRow r).length :=
    length_encList_map_le encLit encLit (fun l _ => renameLit_size (witnessed_lt seen).le l)
  have cnf (f : CNF Nat) : (encCNF (renameCNF q.2 t f)).length ≤ (encCNF f).length :=
    length_encList_map_le encRow encRow (fun r _ => row r)
  apply length_encList_map_le encFactor encFactor
  intro f _
  have hull := cnf f.1
  have phases := length_encList_map_le encCNF encCNF (l := f.2) (fun g _ => cnf g)
  change (encPair encCNF (encList encCNF) (renameCNF q.2 t f.1, f.2.map (renameCNF q.2 t))).length ≤
    (encPair encCNF (encList encCNF) f).length
  rw [length_encPair,length_encPair]
  change 2*(encCNF (renameCNF q.2 t f.1)).length+1+(encList encCNF (f.2.map (renameCNF q.2 t))).length ≤
    2*(encCNF f.1).length+1+(encList encCNF f.2).length
  omega

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) encQuery (encOption encNetwork) :=
  optionElimWithInput (body := fun q t => some (substitute q t)) find_poly (Bucket.step_poly k)
    ((optionSome encNetwork).comp substitute_poly)

theorem step_growth {k : Nat} {q : Query} {out seed : Network} (found : step k q = some out)
    (within : names q.1 ⊆ names seed) :
    (encNetwork out).length ≤ (encNetwork q.1).length + Bucket.growth k (Bucket.alphabetSize seed) := by
  cases h : find q with
  | none => exact Bucket.step_growth (by simpa [step,h] using found) within
  | some t =>
    have eq : substitute q t = out := by simpa [step,h] using found
    subst out
    exact (substitute_size (find_witnessed h)).trans (Nat.le_add_right ..)

end CanonicalResidual.PhaseJoin.Alias

#print axioms CanonicalResidual.PhaseJoin.Alias.find_poly
#print axioms CanonicalResidual.PhaseJoin.Alias.substitute_size
#print axioms CanonicalResidual.PhaseJoin.Alias.step_poly
#print axioms CanonicalResidual.PhaseJoin.Alias.step_growth
