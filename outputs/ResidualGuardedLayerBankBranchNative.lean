import ResidualGuardedLayerBankBranchSelection

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encodeBank
private abbrev Q := encodeQuery
private abbrev I := encPair Q V

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem eraseRow_poly : ComputableInPolyTime (fun p : Names × Clause Nat => eraseRow p.1 p.2) (encPair V R) R := by
  let arg := encPair V R
  let left := fst arg L
  let l := snd arg L
  exact filterWithInput (test := fun (p : Names × Clause Nat) z => !p.1.contains z.1) (snd V R)
    (bool_not.comp (contains left.fst' l.fst'))

private theorem eraseCNF_poly : ComputableInPolyTime (fun p : Names × CNF Nat => p.2.map (eraseRow p.1)) (encPair V C) C := by
  let arg := encPair V C
  have row := eraseRow_poly.comp ((fst arg R).fst'.prod (snd arg R))
  exact mapWithInput (f := fun (p : Names × CNF Nat) r => eraseRow p.1 r) (snd V C) row

theorem erase_poly : ComputableInPolyTime (fun p : Request => erase p.1 p.2) I Q := by
  let q := fst Q V
  let xs := snd Q V
  have clauses := eraseCNF_poly.comp (xs.prod q.fst')
  have plan := eraseCNF_poly.comp ((fst I C).snd'.prod (snd I C))
  have cuts := mapWithInput (f := fun (p : Request) cut => cut.map (eraseRow p.2)) q.snd' plan
  exact clauses.prod cuts

private theorem retain_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => retain p.1 p.2) (encPair C L) C := by
  let arg := encPair C L
  let drop := snd C L
  have keep : ComputableInPolyTime (fun p : (CNF Nat × Literal Nat) × Clause Nat => !(p.2.contains p.1.2))
      (encPair arg R) B := bool_not.comp (contains (snd arg R) (fst arg R).snd')
  let rows := filterWithInput (encA := R) (encIn := arg)
    (test := fun (p : CNF Nat × Literal Nat) (r : Clause Nat) => !(r.contains p.2)) (fst C L) keep
  let singleton := cons' drop.fst' (const ([] : Names) (encOut := V))
  exact eraseCNF_poly.comp (singleton.prod rows)

theorem cut_poly : ComputableInPolyTime (fun p : Query × Literal Nat => cut p.1 p.2) (encPair Q L) Q := by
  let arg := encPair Q L
  let orig := fst Q L
  let l := snd Q L
  have exterior := retain_poly.comp (orig.fst'.prod l)
  have trim := retain_poly.comp ((snd arg C).prod (opposite_poly.comp (fst arg C).snd'))
  have plans := mapWithInput (f := fun (p : Query × Literal Nat) r => retain r (opposite p.2)) orig.snd' trim
  exact exterior.prod plans

theorem impossible_poly : ComputableInPolyTime impossible Q B := by
  have exterior := anyWithInput (test := fun (_ : Query) r => r.isEmpty) (fst C P)
    ((listIsEmpty' L).comp (snd Q R))
  have plans := anyWithInput (test := fun (_ : Query) r => r.isEmpty) (snd C P)
    ((listIsEmpty' R).comp (snd Q C))
  exact bool_or' exterior plans

abbrev SearchInput := Query × (Names × Names)
abbrev encodeSearch := encPair encodeQuery (encPair (encList encNat) (encList encNat))

attribute [local irreducible] search test impossible cut erase board BinaryFrameMonomials.center

theorem search_poly (k : Nat) : ComputableInPolyTime (fun p : SearchInput => search k p.1 p.2.1 p.2.2)
    encodeSearch B := by
  let q := fst Q (encPair V V)
  let names := (snd Q (encPair V V)).fst'
  let mask := (snd Q (encPair V V)).snd'
  let empty := (listIsEmpty' N).comp names
  let model := test_poly.comp (q.prod mask)
  let blocked := impossible_poly.comp q
  induction k with
  | zero =>
    exact (blocked.ite (const false) (empty.ite model (const false))).of_enc_eq (by
      rintro ⟨q,(_ | ⟨v,rest⟩),ms⟩ <;> rw [search] <;> rfl)
  | succ k ih =>
    let top := (headD (encA := N) (encL := V) 0).comp names
    let rest := (listTail N).comp names
    let branch (b : Bool) := ih.comp ((cut_poly.comp (q.prod (top.prod (const b (encOut := B))))).prod (rest.prod mask))
    let descend := (branch false).ite (const true) (branch true)
    exact (blocked.ite (const false) (empty.ite model descend)).of_enc_eq (by
      rintro ⟨q,(_ | ⟨v,rest⟩),ms⟩ <;> rw [search] <;> rfl)

private theorem guardList_poly : ComputableInPolyTime guardList P R := by
  have flattening (ps : Plans) : ps.flatten.flatten = guardList ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa [guardList] using congrArg (p.flatten ++ ·) ih
  exact ((flatten L).comp (flatten R)).of_enc_eq (fun ps => congrArg R (flattening ps).symm)

private theorem mixedPool_poly : ComputableInPolyTime
    (fun pool : Clause Nat => ((pool.filter fun l => pool.contains (opposite l)).map Prod.fst).dedup) R V := by
  let witness := contains (fst R L) (opposite_poly.comp (snd R L))
  let both := filterWithInput (test := fun (p : Clause Nat) l => p.contains (opposite l)) (id' (encIn := R)) witness
  exact (AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp both)

theorem mixed_poly : ComputableInPolyTime mixed Q V := mixedPool_poly.comp (guardList_poly.comp (snd C P))

theorem requestBoard_poly : ComputableInPolyTime requestBoard I C := board_poly.comp erase_poly

theorem accept_poly (k : Nat) : ComputableInPolyTime (accept k) I (encOption B) := by
  let middle := encPair I C
  let data := encPair middle V
  have count := unary_le' ((length_list N).comp (snd Q V)) (const k)
  let b := (fst middle V).snd'
  let mask := snd middle V
  have lit := snd (encPair data R) L
  have look := ((fst (encPair data R) L).fst').snd'
  have yes := beq (contains look lit.fst') lit.snd'
  have row : ComputableInPolyTime (fun p : ((Request × CNF Nat) × Names) × Clause Nat => p.2.eval p.1.2.contains)
      (encPair data R) B := anyWithInput (snd data R) yes
  have validate := allWithInput (test := fun (p : (Request × CNF Nat) × Names) r => r.eval p.2.contains) b row
  let query := (fst middle V).fst'
  let run := (search_poly k).comp (query.fst'.prod (query.snd'.prod mask))
  let finish := validate.ite ((optionSome B).comp run) (const none)
  let start := (id' (encIn := I)).prod requestBoard_poly
  let choose := (id' (encIn := middle)).prod (BinaryFrameMonomials.center_poly.comp (snd I C))
  exact (count.ite ((finish.comp choose).comp start) (const none)).of_enc_eq (fun p => by
    apply congrArg (encOption B)
    by_cases few : p.2.length ≤ k <;> simp [accept,few,CNF.eval,Function.comp_def])

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q (encOption B) :=
  ((accept_poly k).comp ((id' (encIn := Q)).prod mixed_poly) |>.comp normalize_poly).of_enc_eq (fun _ => rfl)

theorem checked_poly (k : Nat) : ComputableInPolyTime (checked k) (encPair C Q) (encOption B) :=
  (beq (fst C Q) (source_poly.comp (snd C Q))).ite ((solve_poly k).comp (snd C Q)) (const none)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch
