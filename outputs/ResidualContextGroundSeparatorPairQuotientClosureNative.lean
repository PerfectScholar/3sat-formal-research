import ResidualContextGroundSeparatorPairQuotientClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function Finset
open PhaseJoin

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Js := ParityReach.encEdges
private abbrev E := encPair C Js
private abbrev O := encOption M
private abbrev T := encPair B M

set_option maxHeartbeats 1500000
attribute [local irreducible] step tick run Quotient.evidence Quotient.run Quotient.attempt Quotient.solveCNF
  Raw.decode

theorem step_poly (rank cap held width : Nat) : ComputableInPolyTime (step rank cap held width) M O := by
  let s := fst M E
  let d := snd M E
  let table := Quotient.table_poly.comp (s.prod d.snd')
  let augmented := s.fst'.prod (listAppend' s.snd' d.fst')
  let reduced := Quotient.apply_table_poly.comp (table.prod augmented)
  let noneFound := (listIsEmpty' ParityReach.encEdge).comp d.snd'
  have choose := noneFound.ite (const (encOut := O) none) ((optionSome M).comp reduced)
  exact (choose.comp ((id' (encIn := M)).prod (Quotient.evidence_poly rank cap held width))).of_enc_eq
    (fun _ => by rw [step]; rfl)

theorem tick_poly (rank cap held width : Nat) : ComputableInPolyTime (tick rank cap held width) T T := by
  let current := snd B M
  let absent := (const (encIn := T) (encOut := B) true).prod current
  let present := (const (encIn := encPair T M) (encOut := B) false).prod (snd T M)
  let update := optionElimWithInput (body := fun (_ : State) t => (false,t))
    ((step_poly rank cap held width).comp current) absent present
  apply ((fst B M).ite id' update).of_enc_eq
  intro s
  change T (tick rank cap held width s) = T
    (if s.1 then s else (step rank cap held width s.2).elim (true,s.2) (fun t => (false,t)))
  rw [tick]
  cases s.1 <;> cases step rank cap held width s.2 <;> rfl

theorem fuel_poly : ComputableInPolyTime fuel M encUnary := (length_list N).comp Split.candidates_poly

private def inputSize (s : Mixed) : Nat := (M s).length
private def nameBits (s : Mixed) : Nat := (Ns (Split.candidates s)).length
private def rowWidth (s : Mixed) : Nat := inputSize s + fuel s + 2
private def charge (s : Mixed) : Nat := fuel s * fuel s * 4
private def affineWord (s : Mixed) : Nat := 2 * (rowWidth s * (2*nameBits s+1)) + 2
private def frameWord (s : Mixed) : Nat := rowWidth s * (4*nameBits s+5)

def sizeLimit (s : Mixed) : Nat :=
  4 + (2 * (inputSize s * (2*affineWord s+1)) +
    (inputSize s + fuel s * charge s) * (2*frameWord s+1))

private structure Caps (seed : Mixed) (rounds : Nat) (current : Mixed) : Prop where
  names : Split.candidates current ⊆ Split.candidates seed
  affineRows : current.1.length ≤ inputSize seed
  frameRows : current.2.length ≤ inputSize seed + rounds * charge seed
  affineWidth : ∀ e ∈ current.1,e.vars.length ≤ rowWidth seed
  frameWidth : ∀ r ∈ current.2,r.length ≤ rowWidth seed

private theorem initial_caps (s : Mixed) : Caps s 0 s := by
  have board : (G s.1).length ≤ inputSize s := length_le_encPair_left G C s
  have frame : (C s.2).length ≤ inputSize s := length_le_encPair_right G C s
  have room : inputSize s ≤ rowWidth s := by unfold rowWidth; omega
  refine ⟨List.Subset.refl _,(length_le_length_encList F s.1).trans board,?_,?_,?_⟩
  · simpa only [Nat.zero_mul,Nat.add_zero] using (length_le_length_encList R s.2).trans frame
  · intro e he
    have inner : (Ns e.vars).length ≤ (F e).length := by
      change (Ns e.vars).length ≤ (encAffineEquation N e).length
      rw [encAffineEquation_apply,length_encPair]
      change (Ns e.vars).length ≤ 2 * (Ns e.vars).length + 1 + (B e.rhs).length
      omega
    exact (length_le_length_encList N e.vars).trans (inner.trans
      ((length_le_encList_of_mem F he).trans (board.trans room)))
  · intro r hr
    exact (length_le_length_encList L r).trans ((length_le_encList_of_mem R hr).trans (frame.trans room))

private theorem names_count {s t : Mixed} (within : Split.candidates t ⊆ Split.candidates s) : fuel t ≤ fuel s := by
  have inFinset : (Split.candidates t).toFinset ⊆ (Split.candidates s).toFinset := by
    intro v used
    exact List.mem_toFinset.mpr (within (List.mem_toFinset.mp used))
  have nodup (u : Mixed) : (Split.candidates u).Nodup := List.nodup_dedup _
  simpa only [fuel,List.toFinset_card_of_nodup (nodup t),List.toFinset_card_of_nodup (nodup s)] using
    Finset.card_le_card inFinset

private theorem advance_caps (rank cap held width : Nat) {s t : Mixed} {i : Nat} (bounds : Caps s i t) :
    Caps s (i+1) (advance rank cap held width t) := by
  have more : inputSize s + i * charge s ≤ inputSize s + (i+1)*charge s := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  cases h : step rank cap held width t with
  | none =>
    rw [advance,h,Option.getD_none]
    exact ⟨bounds.names,bounds.affineRows,bounds.frameRows.trans more,bounds.affineWidth,bounds.frameWidth⟩
  | some next =>
    rw [advance,h,Option.getD_some,(step_output h).1]
    have n := names_count bounds.names
    have w : fuel t ≤ rowWidth s := by unfold rowWidth; omega
    have two : 2 ≤ rowWidth s := by unfold rowWidth; omega
    have gain : fuel t * fuel t * 4 ≤ charge s := Nat.mul_le_mul_right 4 (Nat.mul_le_mul n n)
    refine ⟨List.Subset.trans (Quotient.run_names_subset ..) bounds.names,
      (board_rows ..).trans bounds.affineRows,?_,fun e he => (board_width rank cap held width t e he).trans w,
      frame_width rank cap held width t (rowWidth s) two bounds.frameWidth⟩
    have added := frame_rows rank cap held width t
    calc
      _ ≤ (inputSize s + i * charge s) + charge s := added.trans (Nat.add_le_add bounds.frameRows gain)
      _ = inputSize s + (i+1) * charge s := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]

private theorem iterate_caps (rank cap held width : Nat) (s : Mixed) (i : Nat) :
    Caps s i ((advance rank cap held width)^[i] s) := by
  induction i with
  | zero => exact initial_caps s
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact advance_caps rank cap held width ih

private theorem word_bits {s t : Mixed} {i v : Nat} (bounds : Caps s i t) (live : v ∈ Split.candidates t) :
    (N v).length ≤ nameBits s := length_le_encList_of_mem N (bounds.names live)

private theorem affine_bits {s t : Mixed} {i : Nat} (bounds : Caps s i t) (e : AffineEquation Nat) (he : e ∈ t.1) :
    (F e).length ≤ affineWord s := by
  have maxSupport : (Ns e.vars).length ≤ rowWidth s * (2*nameBits s+1) :=
    (length_encList_le N e.vars fun v hv => word_bits bounds (Split.mem_candidates.mpr
      (.inr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)))).trans (Nat.mul_le_mul_right _ (bounds.affineWidth e he))
  change (encAffineEquation N e).length ≤ _
  rw [encAffineEquation_apply,length_encPair]
  change 2 * (Ns e.vars).length + 2 ≤ affineWord s
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 maxSupport) 2

private theorem clause_bits {s t : Mixed} {i : Nat} (bounds : Caps s i t) (r : Clause Nat) (hr : r ∈ t.2) :
    (R r).length ≤ frameWord s := by
  have each (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2*nameBits s+2 := by
    have n := word_bits bounds (Split.mem_candidates.mpr (.inl (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)))
    change (encPair N B l).length ≤ _
    rw [length_encPair,encBool_apply,List.length_singleton]
    omega
  have budget := (length_encList_le L r each).trans (Nat.mul_le_mul_right _ (bounds.frameWidth r hr))
  change (R r).length ≤ rowWidth s * (2 * (2 * nameBits s + 2) + 1) at budget
  rw [show 2 * (2 * nameBits s + 2) + 1 = 4 * nameBits s + 5 by omega] at budget
  exact budget

private theorem caps_bits {s t : Mixed} {i : Nat} (bounds : Caps s i t) (enough : i ≤ fuel s) (done : Bool) :
    (T (done,t)).length ≤ sizeLimit s := by
  have board : (G t.1).length ≤ inputSize s * (2*affineWord s+1) :=
    (length_encList_le F t.1 (affine_bits bounds)).trans (Nat.mul_le_mul_right _ bounds.affineRows)
  have more := Nat.mul_le_mul_right (charge s) enough
  have slots : t.2.length ≤ inputSize s + fuel s * charge s :=
    bounds.frameRows.trans (Nat.add_le_add_left more _)
  have frame : (C t.2).length ≤ (inputSize s + fuel s * charge s) * (2*frameWord s+1) :=
    (length_encList_le R t.2 (clause_bits bounds)).trans (Nat.mul_le_mul_right _ slots)
  change (encPair B M (done,t)).length ≤ _
  rw [length_encPair]
  change 3 + (encPair G C t).length ≤ _
  rw [length_encPair]
  unfold sizeLimit
  omega

theorem round_bits (rank cap held width : Nat) (s : Mixed) (i : Nat) (enough : i ≤ fuel s) :
    (T ((tick rank cap held width)^[i] (false,s))).length ≤ sizeLimit s := by
  let st := (tick rank cap held width)^[i] (false,s)
  have shape : st.2 = (advance rank cap held width)^[i] s := (tick_iterate_projection rank cap held width i s).1
  have bounds : Caps s i st.2 := shape ▸ iterate_caps rank cap held width s i
  exact caps_bits bounds enough st.1

theorem run_frame_row_limit (rank cap held width : Nat) (s : Mixed) :
    (run rank cap held width s).2.length ≤ (M s).length + 4 * (fuel s)^3 := by
  rw [run_eq_close]
  have used := (iterate_caps rank cap held width s (fuel s)).frameRows
  have total : fuel s * charge s = 4 * (fuel s)^3 := by unfold charge; ring
  simpa only [close,inputSize,total] using used

private theorem limit_polynomial : PolyBounded (fun s : Mixed => (M s).length) sizeLimit := by
  have sz : PolyBounded (fun s : Mixed => (M s).length) inputSize := PolyBounded.self
  have rounds : PolyBounded (fun s : Mixed => (M s).length) fuel := fuel_poly.polyBounded
  have bits : PolyBounded (fun s : Mixed => (M s).length) nameBits := Split.candidates_poly.polyBounded_length
  have w : PolyBounded (fun s : Mixed => (M s).length) rowWidth := (sz.add rounds).add (.const 2)
  have q : PolyBounded (fun s : Mixed => (M s).length) charge := (rounds.mul rounds).mul (.const 4)
  have a : PolyBounded (fun s : Mixed => (M s).length) affineWord :=
    ((PolyBounded.const 2).mul (w.mul (((PolyBounded.const 2).mul bits).add (.const 1)))).add (.const 2)
  have c : PolyBounded (fun s : Mixed => (M s).length) frameWord :=
    w.mul (((PolyBounded.const 4).mul bits).add (.const 5))
  exact (PolyBounded.const 4).add (((PolyBounded.const 2).mul (sz.mul (((PolyBounded.const 2).mul a).add (.const 1)))).add
    ((sz.add (rounds.mul q)).mul (((PolyBounded.const 2).mul c).add (.const 1))))

theorem run_poly (rank cap held width : Nat) : ComputableInPolyTime (run rank cap held width) M M := by
  have loop := ComputableInPolyTime.iterate fuel_poly ((const (encOut := B) false).prod (id' (encIn := M)))
    (tick_poly rank cap held width) limit_polynomial (round_bits rank cap held width)
  exact loop.snd'.of_enc_eq (fun _ => by rw [run])

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M (encOption B) :=
  (Quotient.attempt_poly rank cap held width).comp (run_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C (encOption B) :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Quotient.solve_cnf_poly rank cap held width)
    ((attempt_poly rank cap held width).comp Raw.decode_poly)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient.Closure
