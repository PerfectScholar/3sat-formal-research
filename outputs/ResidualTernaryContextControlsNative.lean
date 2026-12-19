import ResidualTernaryContextControls

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.Unate (flip)
open PhaseJoin.AffinePropagationBarrier (pickLiteral_poly)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_poly legalize_valid legalize_exact)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev T := encPair L (encPair L L)
private abbrev R := encPair T (encPair N B)
private abbrev K := encPair R R
private abbrev A := encPair F K

private theorem cubes_poly (bit : Bool) :
    ComputableInPolyTime (fun r => cubes r bit) R F := by
  let input := fst T (encPair N B)
  let x := input.fst'
  let y := input.snd'.fst'
  let z := input.snd'.snd'
  let inv := (fst N B).prod (bool_not.comp (snd N B))
  let nx := inv.comp x
  let ny := inv.comp y
  let nz := inv.comp z
  let control := bool_xor.comp ((const (encOut := B) bit).prod (snd T (encPair N B)).snd')
  let stop := const (encIn := R) (encOut := C) ([] : Clause Nat)
  let empty := const (encIn := R) (encOut := F) ([] : CNF Nat)
  let left := cons' (cons' nx (cons' y (cons' nz stop))) empty
  let right := cons' (cons' ny (cons' z stop))
    (cons' (cons' ny (cons' x stop)) (cons' (cons' nz (cons' x stop)) empty))
  exact control.ite right left

private theorem pinned_poly : ComputableInPolyTime (fun p : CNF Nat × (Clause Nat × Clause Nat) =>
    pinned p.1 p.2.1 p.2.2) (encPair F (encPair C C)) F := by
  let pins := snd F (encPair C C)
  let unit := cons' (id' (encIn := L)) (const ([] : Clause Nat))
  exact listAppend' (fst F (encPair C C)) ((map unit).comp (listAppend' pins.fst' pins.snd'))

theorem risk_poly : ComputableInPolyTime (fun p : CNF Nat × (Row × Row) => risk p.1 p.2.1 p.2.2) A B := by
  let stage := encPair A C
  let p := fst stage C
  let blocks := p.snd'.prod (snd stage C)
  have test := TwoSAT.computableInPolyTime_solve.comp (pinned_poly.comp (p.fst'.fst'.prod blocks))
  have inner := anyWithInput (test := fun (p : (CNF Nat × (Row × Row)) × Clause Nat) d =>
      TwoSAT.solve (pinned p.1.1 p.2 d)) ((cubes_poly true).comp (fst A C).snd'.snd') test
  exact anyWithInput (test := fun (p : CNF Nat × (Row × Row)) c =>
    (cubes p.2.2 true).any fun d => TwoSAT.solve (pinned p.1 c d))
    ((cubes_poly false).comp (snd F K).fst') inner

theorem safeIn_poly : ComputableInPolyTime (fun p : CNF Nat × Input => safeIn p.1 p.2)
    (encPair F encInput) B := by
  let base := encPair F encInput
  let outer := encPair base R
  let head := fst outer R
  let r := head.snd'
  let s := snd outer R
  let board := head.fst'.fst'
  let clash := risk_poly.comp (board.prod (r.prod s))
  let test := bool_or' (bne r.snd'.fst' s.snd'.fst') (bool_not.comp clash)
  have each := allWithInput (test := fun (p : (CNF Nat × Input) × Row) s =>
    (p.2.2.1 != s.2.1) || !(risk p.1.1 p.2 s)) (fst base R).snd' test
  exact allWithInput (test := fun (p : CNF Nat × Input) r =>
    p.2.all fun s => (r.2.1 != s.2.1) || !(risk p.1 r s)) (snd F encInput) each

theorem source_poly : ComputableInPolyTime source encInput F := by
  let t := fst T (encPair N B)
  let stop := const (encIn := R) (encOut := C) ([] : Clause Nat)
  exact map (cons' t.fst' (cons' t.snd'.fst' (cons' t.snd'.snd' stop)))

theorem binary_poly : ComputableInPolyTime binary encInput F := by
  have short : ComputableInPolyTime (fun c : Clause Nat => decide (c.length ≤ 2)) C B :=
    unary_le' (length_list L) (const 2)
  exact (filter short).comp ((map (AutarkyProfile.dedup_poly L)).comp source_poly)

theorem decideUsing_poly (k : Nat) : ComputableInPolyTime (decideUsing k) encInput (encOption B) := by
  let test := binary_lt' (snd T (encPair N B)).fst' (const k)
  have bound : ComputableInPolyTime (within k) encInput B := by
    exact (allWithInput (test := fun (_ : Input) (r : Row) => decide (r.2.1 < k))
      (id' (encIn := encInput)) (test.comp (snd encInput R))).of_enc_eq (fun _ => rfl)
  let compatible := safeIn_poly.comp (binary_poly.prod id')
  exact (bool_and' compatible bound).ite ((optionSome B).comp (decideWords_poly k)) (const none)

def oneGroup (f : CNF Nat) : Input := f.map fun c => (tripleOf c,(0,false))

theorem oneGroup_eval (f : CNF Nat) (a : Nat → Bool) :
    (source (oneGroup f)).eval a = (source (attach f)).eval a := by
  have src : source (oneGroup f) = source (attach f) := by
    unfold source oneGroup attach
    simp only [List.map_map]
    rfl
  rw [src]

theorem oneGroup_poly : ComputableInPolyTime oneGroup F encInput := by
  have triple : ComputableInPolyTime tripleOf C T :=
    (pickLiteral_poly 0).prod ((pickLiteral_poly 1).prod (pickLiteral_poly 2))
  exact map (triple.prod (const (encOut := encPair N B) (0,false)))

def attempt (f : CNF Nat) : Option Bool := decideUsing 1 (oneGroup (legalize f))

theorem attempt_exact (f : CNF Nat) {b : Bool} (result : attempt f = some b) : b = true ↔ f ∈ ThreeSAT := by
  have exact' := decideUsing_exact 1 _ result
  have preserved : (source (oneGroup (legalize f))).Satisfiable ↔ (legalize f).Satisfiable :=
    exists_congr fun a => by rw [oneGroup_eval,attach_eval _ (legalize_valid f)]
  exact exact'.trans (preserved.trans (legalize_exact f))

theorem attempt_poly : ComputableInPolyTime attempt F (encOption B) :=
  (decideUsing_poly 1).comp (oneGroup_poly.comp legalize_poly)

def decideCNF (fallbackCap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt f).orElse fun _ => Shared.decideCNF fallbackCap f

theorem decideCNF_exact (fallbackCap : Nat) (f : CNF Nat) {b : Bool}
    (result : decideCNF fallbackCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none =>
    exact Shared.decideCNF_exact fallbackCap f (by simpa [decideCNF,h] using result)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using result
    subst c
    exact attempt_exact f h

theorem decideCNF_retains (fallbackCap : Nat) (f : CNF Nat) {b : Bool}
    (previous : Shared.decideCNF fallbackCap f = some b) : decideCNF fallbackCap f = some b := by
  cases h : attempt f with
  | none => simpa [decideCNF,h] using previous
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact f h).trans
      (Shared.decideCNF_exact fallbackCap f previous).symm)
    simp [decideCNF,h,eq]

theorem decideCNF_poly (fallbackCap : Nat) :
    ComputableInPolyTime (decideCNF fallbackCap) F (encOption B) := by
  have native := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly
    (Shared.decideCNF_poly fallbackCap) ((optionSome B).comp (snd F B))
  exact native.of_enc_eq fun f => by cases h : attempt f <;> simp [decideCNF,h]

namespace Examples

def closed : CNF Nat := [(0,true)] :: Shared.Examples.commonName

theorem matched_binary_background :
    Shared.decideCNF 1 closed = none ∧ decideCNF 1 closed = some true ∧
      decideCNF 1 Shared.Examples.commonName = none := by
  decide +kernel

end Examples

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context
