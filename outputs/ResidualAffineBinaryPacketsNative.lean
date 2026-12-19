import ResidualAffineBinaryPackets
import ResidualAffineParityBoardProjectionNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Equations encEqn)
open AffineAbsorption (State)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encEqn
private abbrev B := encBool
private abbrev PP := encPair N N
private abbrev P := encPair N E
private abbrev Ps := encList P
private abbrev T := encPair P B
private abbrev W := encList T
private abbrev Ws := encList W
private abbrev O := encOption C
private abbrev Os := encList O

set_option maxHeartbeats 1500000

private theorem wires_poly :
    ComputableInPolyTime (fun p : PortPair × Equations => wires p.1 p.2) (encPair PP G) Ps := by
  let base := snd PP G
  let take := headD (encA := E) (encL := encList E) impossible
  let next := ComputableInPolyTime.tail (encA := E) (encL := encList E)
  let first := (fst PP G).fst'.prod (take.comp base)
  let second := (fst PP G).snd'.prod (take.comp (next.comp base))
  let zero := (listIsEmpty' E).comp base
  let one := beq ((length_list E).comp base) (const (encOut := encUnary) 1)
  exact (zero.ite (const (encOut := Ps) []) (one.ite (cons' first (const []))
    (cons' first (cons' second (const []))))).of_enc_eq (fun q => by
      by_cases h : q.2.length = 1 <;> simp [wires,Function.comp_apply,h])

private theorem words_poly : ComputableInPolyTime words Ps Ws := by
  let head := headD (encA := P) (encL := Ps) (0,impossible)
  let next := ComputableInPolyTime.tail (encA := P) (encL := Ps)
  let first (b : Bool) := head.prod (const (encOut := B) b)
  let second (b : Bool) := (head.comp next).prod (const (encOut := B) b)
  let oneWord (b : Bool) := cons' (first b) (const (encOut := W) [])
  let twoWord (b d : Bool) := cons' (first b) (cons' (second d) (const (encOut := W) []))
  let one := cons' (oneWord false) (cons' (oneWord true) (const (encOut := Ws) []))
  let two := cons' (twoWord false false) (cons' (twoWord false true)
    (cons' (twoWord true false) (cons' (twoWord true true) (const (encOut := Ws) []))))
  let zero := listIsEmpty' P
  let single := beq (length_list P) (const (encOut := encUnary) 1)
  exact (zero.ite (const (encOut := Ws) [[]]) (single.ite one two)).of_enc_eq (fun ws => by
    by_cases h : ws.length = 1 <;> simp [words,Function.comp_apply,h])

private theorem wire_link_poly : ComputableInPolyTime link P E := by
  let e := snd N E
  let names := encAffineEquation_vars_polyTime N e
  exact encAffineEquation_mk_polyTime N (cons' (fst N E) names) (const false)

private theorem pins_poly : ComputableInPolyTime pins W G := by
  let input := fst P B
  let vars := encAffineEquation_vars_polyTime N input.snd'
  exact map (encAffineEquation_mk_polyTime N vars (snd P B))

private theorem deny_poly : ComputableInPolyTime deny W R :=
  map ((fst P B).fst'.prod (bool_not.comp (snd P B)))

private theorem trial_poly : ComputableInPolyTime (fun p : State × Word => trial p.1 p.2) (encPair M W) O := by
  let src := fst M W
  let word := snd M W
  let query := (listAppend' (pins_poly.comp word) src.fst').prod src.snd'
  let refused := cons' (deny_poly.comp (fst (encPair M W) B).snd') (const (encOut := C) [])
  let answer := (snd (encPair M W) B).ite (const (encOut := C) []) refused
  exact optionMapWithInput (f := fun (p : State × Word) accepted => if accepted then [] else [deny p.2])
    (local_solve_poly.comp query) answer

theorem present_poly {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime (fun xs : List (Option A) => xs.filterMap id)
      (encList (encOption enc)) (encList enc) := by
  let opt := encOption enc
  let seq := encList opt
  have one : ComputableInPolyTime (Option.toList (α := A)) opt (encList enc) := by
    let push := cons' (snd opt enc) (const (encOut := encList enc) [])
    exact (optionElimWithInput (body := fun (_ : Option A) a => [a])
      (id' (encIn := opt)) (const (encOut := encList enc) []) push).of_enc_eq (fun o => by cases o <;> rfl)
  exact (flatMapWithInput (f := fun (_ : List (Option A)) o => o.toList)
    (id' (encIn := seq)) (one.comp (snd seq opt))).of_enc_eq
      (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)

private theorem collect_poly : ComputableInPolyTime collect Os O := by
  let ready := allWithInput (test := fun (_ : List (Option (CNF Nat))) x => x.isSome)
    (id' (encIn := Os)) (optionIsSome (snd Os O))
  let clauses := (flatten R).comp (present_poly C)
  exact (ready.ite ((optionSome C).comp clauses) (const (encOut := O) none)).of_enc_eq (fun _ => rfl)

theorem summarize_poly :
    ComputableInPolyTime (fun p : (State × PortPair) × Equations => summarize p.1.1 p.1.2 p.2)
      (encPair (encPair M PP) G) (encOption M) := by
  let state := (fst (encPair M PP) G).fst'
  let basis := snd (encPair M PP) G
  let derived := wires_poly.comp ((fst (encPair M PP) G).snd'.prod basis)
  let inputs := state.prod derived
  let jobs := words_poly.comp (snd M Ps)
  have trials : ComputableInPolyTime (fun p : State × List Wire => (words p.2).map (trial p.1))
      (encPair M Ps) Os :=
    mapWithInput (f := fun (p : State × List Wire) w => trial p.1 w) jobs
      (trial_poly.comp ((fst (encPair M Ps) W).fst'.prod (snd (encPair M Ps) W)))
  let tag := (map wire_link_poly).comp (snd M Ps)
  let pack := (tag.comp (fst (encPair M Ps) C)).prod (snd (encPair M Ps) C)
  have summary : ComputableInPolyTime (fun p : State × List Wire =>
      (collect ((words p.2).map (trial p.1))).map fun f => (p.2.map link,f))
      (encPair M Ps) (encOption M) :=
    optionMapWithInput (f := fun (p : State × List Wire) f => (p.2.map link,f))
      (collect_poly.comp trials) pack
  let fits := unary_le' ((length_list E).comp basis) (const (encOut := encUnary) 2)
  exact (fits.ite (summary.comp inputs) (const (encOut := encOption M) none)).of_enc_eq
    (fun p => by
      by_cases h : p.2.length ≤ 2 <;> simp [summarize,Function.comp_apply,h])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
