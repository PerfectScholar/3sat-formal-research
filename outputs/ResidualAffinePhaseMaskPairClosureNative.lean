import ResidualAffinePhaseMaskPairClosureScope
import ResidualAffinePhaseMaskPairHalfNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)

set_option maxHeartbeats 600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev H := encPair (encPair R R) E
private abbrev S := encPair Q B
private abbrev O := encOption B

attribute [local irreducible] RankOneClosure.step select insert in
theorem advance_poly : ComputableInPolyTime advance Q (encOption Q) := by
  let left := fst Q Q
  let right := snd Q Q
  let count := (length_list R).comp (snd G C)
  have room := unary_lt' (count.comp right) (count.comp left)
  have first : ComputableInPolyTime (fun p : Query × Query => some p.2) (encPair Q Q) (encOption Q) :=
    (optionSome Q).comp right
  have choose : ComputableInPolyTime (fun p : Query × Query => select p.1) (encPair Q Q) (encOption H) :=
    select_poly.comp left
  have replacement : ComputableInPolyTime (fun p : (Query × Query) × Hit => insert p.1.1 p.2)
      (encPair (encPair Q Q) H) Q := insert_poly.comp (((fst (encPair Q Q) H).fst').prod (snd (encPair Q Q) H))
  have second := optionMapWithInput (f := fun (p : Query × Query) h => insert p.1 h) choose replacement
  have prepared := (id' (encIn := Q)).prod RankOneClosure.step_poly
  exact ((room.ite first second).comp prepared).of_enc_eq (fun _ => by simp [advance,decide_eq_true_eq])

attribute [local irreducible] advance in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let input := encPair S Q
  have moved : ComputableInPolyTime (fun p : State × Query => (p.2,false)) input S :=
    (snd S Q).prod (const false)
  have stopped : ComputableInPolyTime (fun s : State => (s.1,true)) S S := (fst Q B).prod (const true)
  have next : ComputableInPolyTime (fun s : State => advance s.1) S (encOption Q) :=
    advance_poly.comp (fst Q B)
  exact (snd Q B).ite id' (optionElimWithInput (body := fun (_ : State) q => (q,false)) next stopped moved)

private theorem linkRow_poly : ComputableInPolyTime linkRow (encPair L L) E := by
  let l := fst L L
  let k := snd L L
  have names := cons' l.fst' (cons' k.fst' (const ([] : List Nat)))
  have same := beq l.snd' k.snd'
  exact (encAffineEquation_mk_polyTime N names same).of_enc_eq (fun ⟨⟨_,b⟩,⟨_,d⟩⟩ => by
    cases b <;> cases d <;> rfl)

attribute [local irreducible] linkRow in
private theorem links_poly : ComputableInPolyTime links R G := by
  let r := fst R L
  let l := snd R L
  let j := fst (encPair R L) L
  let k := snd (encPair R L) L
  have linked : ComputableInPolyTime (fun p : (Row × Literal Nat) × Literal Nat => linkRow (p.1.2,p.2))
      (encPair (encPair R L) L) E := linkRow_poly.comp (j.snd'.prod k)
  have each := mapWithInput (f := fun (p : Row × Literal Nat) k => linkRow (p.2,k)) r linked
  have groups := mapWithInput (f := fun (ls : Row) l => ls.map fun k => linkRow (l,k))
    (id' (encIn := R)) each
  exact (flatten E).comp groups

theorem pool_poly : ComputableInPolyTime pool C G := by
  have literals : ComputableInPolyTime (fun (f : CNF Nat) => f.flatMap id) C R :=
    (flatten L).of_enc_eq (fun f => by simp [List.flatMap_id])
  have units := (map AffineClauseLearning.pin_poly).comp literals
  have singles := cons' (const (⟨[],false⟩ : Eqn)) (cons' (const (⟨[],true⟩ : Eqn)) units)
  exact (listAppend' singles (links_poly.comp literals)).of_enc_eq (fun _ => rfl)

private theorem board_bits (xs allowed : Equations) (sub : xs ⊆ allowed) :
    (G xs).length ≤ xs.length * (G allowed).length := by
  induction xs with
  | nil =>
    change ((encList E) []).length ≤ _
    simp
  | cons e es ih =>
    have head := length_encList_sublist E (List.singleton_sublist.mpr (sub List.mem_cons_self))
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    change ((encList E) es).length ≤ es.length * ((encList E) allowed).length at tail
    change ((encList E) (e::es)).length ≤ (e::es).length * ((encList E) allowed).length
    simp only [encList_cons,length_frame,List.length_append,encList_nil,List.length_nil,Nat.add_zero] at head
    simp only [encList_cons,length_frame,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem state_bits (q : Query) (i : Nat) :
    (S (tick^[i] (q,false))).length ≤
      4 * ((q.1.length + q.2.length) * (G (q.1 ++ pool q.2)).length) + 2 * (C q.2).length + 4 := by
  obtain ⟨affine,ordinary,count⟩ := rounds_scope q i
  let current := step^[i] q
  have amount : current.1.length ≤ q.1.length + q.2.length := by
    change current.1.length + current.2.length ≤ q.1.length + q.2.length at count
    omega
  have bits := (board_bits _ _ affine).trans (Nat.mul_le_mul_right _ amount)
  change (G current.1).length ≤ (q.1.length + q.2.length) * (G (q.1 ++ pool q.2)).length at bits
  have keep := length_encList_sublist R ordinary
  change (C current.2).length ≤ (C q.2).length at keep
  have project := (tick_rounds q i).1
  change ((encPair Q B) (tick^[i] (q,false))).length ≤ _
  rw [length_encPair,project]
  change 2 * ((encPair G C) current).length + 1 + (B (tick^[i] (q,false)).2).length ≤ _
  rw [length_encPair]
  have flag : (B (tick^[i] (q,false)).2).length = 1 := by
    cases (tick^[i] (q,false)).2 <;> rfl
  omega

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close Q Q := by
  let board := fst G C
  let formula := snd G C
  let count := (length_list R).comp formula
  let allowed := listAppend' board (pool_poly.comp formula)
  have tally := unary_add' ((length_list E).comp board) count
  have terms : PolyBounded (fun q : Query => (Q q).length) (fun q => q.1.length + q.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using tally.polyBounded_length
  have storage := terms.mul allowed.polyBounded_length
  have bound := (((PolyBounded.const 4).mul storage).add
    ((PolyBounded.const 2).mul formula.polyBounded_length)).add (PolyBounded.const 4)
  have start : ComputableInPolyTime (fun q : Query => (q,false)) Q S := (id' (encIn := Q)).prod (const false)
  have run := ComputableInPolyTime.iterate count start tick_poly bound (fun q i _ => state_bits q i)
  exact (fst Q B).comp run

theorem solve_poly : ComputableInPolyTime solve Q O := PlaneWords.solve_poly.comp close_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := by
  have program : ComputableInPolyTime (fun p : Probe => solve (compileMixed p)) encProbe O :=
    solve_poly.comp compileMixed_poly
  exact program.of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation
