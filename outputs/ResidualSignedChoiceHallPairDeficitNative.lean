import ResidualSignedChoiceHallPairDeficitScan

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev P := encSignQuery
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev T := encPair N N
private abbrev A := encPair P T

private theorem required_poly : ComputableInPolyTime (fun q : SignQuery => q.2.1) P V :=
  (snd V (encPair V Ms)).fst'

private theorem max_poly : ComputableInPolyTime (fun xs : List Nat => xs.foldl max 0) V N := by
  let acc := (fst (encPair V N) N).snd'
  let value := snd (encPair V N) N
  refine foldlWithInput_of_bounded_growth (encA := N) (encL := V) (encB := N)
    (list := id) (step := fun (_ : List Nat) current v => max current v) (const 0)
    ⟨id',binary_max' acc value,inferInstance,inferInstance⟩
    (growth := fun xs => (V xs).length) ⟨PolyBounded.self,?_⟩
  intro src current x used
  have bound : (N x).length ≤ (V src).length := length_le_encList_of_mem N used
  by_cases le : current ≤ x
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left (Nat.le_of_not_ge le)]
    omega

theorem freshSlot_poly : ComputableInPolyTime freshSlot P N :=
  binary_add' (max_poly.comp required_poly) (const 1)

theorem padded_poly : ComputableInPolyTime (fun p : SignQuery × (Nat × Nat) => padded p.1 p.2.1 p.2.2) A P := by
  let q := fst P T
  let indices := snd P T
  have source : ComputableInPolyTime (fun p : SignQuery × (Nat × Nat) => p.1.2.2) A Ms := q.snd'.snd'
  let size := (length_list M).comp source
  let index := binary_min_unary' size indices.fst'
  let fresh := freshSlot_poly.comp q
  let pair := cons' indices.snd' (cons' fresh (const (encOut := V) []))
  have replaced := listSetWithInput M source index (pair.prod pair)
  have edit : ComputableInPolyTime (fun p : SignQuery × (Nat × Nat) =>
      p.1.2.2.set p.2.1 ([p.2.2,freshSlot p.1],[p.2.2,freshSlot p.1])) A Ms := by
    apply replaced.of_enc_eq
    intro p
    change Ms (p.1.2.2.set p.2.1 _) = Ms (p.1.2.2.set (min p.1.2.2.length p.2.1) _)
    by_cases fits : p.2.1 < p.1.2.2.length
    · rw [Nat.min_eq_right fits.le]
      rfl
    · have off := Nat.le_of_not_lt fits
      rw [Nat.min_eq_left off]
      simp [List.set_eq_take_append_cons_drop,Nat.not_lt_of_ge off]
  let pool := q.fst'
  let available := (contains pool fresh).ite pool (cons' fresh pool)
  exact available.prod ((cons' fresh (required_poly.comp q)).prod edit)

theorem oneTrials_poly : ComputableInPolyTime oneTrials P (encList T) := by
  let args := encPair P L
  have need := required_poly.comp (fst P L)
  have narrowed := filterWithInput (test := fun (p : SignQuery × Literal Nat) k => p.1.2.1.contains k)
    ((AutarkyProfile.dedup_poly N).comp menu_poly)
    (contains (need.comp (fst args N)) (snd args N))
  have part := mapWithInput
    (f := fun (p : SignQuery × Literal Nat) (k : Nat) => (p.2.1,k)) narrowed
    ((fst args N).snd'.fst'.prod (snd args N))
  exact flatMapWithInput alphabet_poly part

theorem solveOne_poly : ComputableInPolyTime solveOne P B := by
  have yes := beq (solve_poly.comp padded_poly) (const (encOut := encOption B) (some true))
  exact anyWithInput (test := fun (q : SignQuery) (p : Nat × Nat) => solve (padded q p.1 p.2) == some true)
    oneTrials_poly yes

theorem oneGate_poly : ComputableInPolyTime oneGate P B := by
  let rows := (snd V (encPair V Ms)).snd'
  have count := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp required_poly)
  have plus := unary_add.comp (count.prod (const 1))
  have double := unary_mul' (const 2) ((length_list M).comp rows)
  let item := snd P M
  have narrow : ComputableInPolyTime (fun xs : List Nat => decide (xs.dedup.length ≤ 2)) V B :=
    unary_le' ((length_list N).comp (AutarkyProfile.dedup_poly N)) (const 2)
  exact bool_and' (beq plus double) (allWithInput (test := fun (_ : SignQuery) (p : List Nat × List Nat) =>
    decide (p.1.dedup.length ≤ 2) && decide (p.2.dedup.length ≤ 2)) rows
    (bool_and' (narrow.comp item.fst') (narrow.comp item.snd')))

theorem decideOne_poly : ComputableInPolyTime decideOne P (encOption B) :=
  oneGate_poly.ite ((optionSome B).comp solveOne_poly) (const none)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation
