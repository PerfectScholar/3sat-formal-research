import ResidualPhaseChoiceMatchingRelaxation
import ResidualPhaseChoiceMatchingPairFeedbackNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRelaxation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev P := encList V
private abbrev S := encPair G T
private abbrev I := encPair T P
private abbrev W := encPair T T
private abbrev J := encPair (encPair I T) V
private abbrev F := encPair (encPair W V) V
private abbrev O := encOption B

set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

theorem fits_poly : ComputableInPolyTime
    (fun p : ((Relation × Tags) × Choice) × Choice => fits p.1.1.1 p.1.1.2 p.1.2 p.2) F B := by
  let f := fst F E
  let t := snd F E
  let a := f.fst'.snd'
  let relation := f.fst'.fst'.fst'
  let forbid := bool_not.comp (allowed_poly.comp (relation.prod (a.prod t.fst')))
  let different := bne a.fst' t.fst'.fst'
  let actual := bool_or' (bne t.snd' f.snd') (bool_and' different forbid)
  exact allWithInput (test := fun (p : ((Relation × Tags) × Choice) × Choice) t =>
    t.2 != p.2 || (p.1.2.1 != t.1.1 && !allowed p.1.1.1 p.1.2 t.1))
    (fst (encPair W V) V).fst'.snd' actual

theorem label_poly : ComputableInPolyTime (fun p : (Input × Tags) × Choice => label p.1.1 p.1.2 p.2) J V := by
  let f := fst J E
  let t := snd J E
  let rel := f.fst'.fst'.fst'
  let pool := f.fst'.fst'.snd'
  let ts := f.fst'.snd'
  let a := f.snd'
  let test := bool_and' (contains pool t.snd') (fits_poly.comp (((rel.prod ts).prod a).prod t.snd'))
  have found := findWithInput (test := fun (p : (Input × Tags) × Choice) t =>
    p.1.1.2.contains t.2 && fits p.1.1.1 p.1.2 p.2 t.2) (fst (encPair I T) V).snd' test
  have read := optionElimWithInput (body := fun (_ : (Input × Tags) × Choice) e => e.2)
    found (snd (encPair I T) V) t.snd'
  exact read.of_enc_eq (fun p => by
    unfold label
    cases h : p.1.2.find? (fun t => p.1.1.2.contains t.2 && fits p.1.1.1 p.1.2 p.2 t.2) <;> rfl)

theorem insert_poly : ComputableInPolyTime (fun p : (Input × Tags) × Choice => insert p.1.1 p.1.2 p.2) J T :=
  cons' ((snd (encPair I T) V).prod label_poly) (fst (encPair I T) V).snd'

theorem classify_poly : ComputableInPolyTime classify I T := by
  refine foldlWithInput_of_bounded_growth (encA := V) (encL := P) (encB := T)
    (list := fun p : Input => p.2) (step := insert)
    (growth := fun p => 6 * (I p).length + 3) (const [])
    ⟨snd T P,insert_poly,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 6).mul PolyBounded.self).add (.const 3),?_⟩
  intro p ts a live
  have bounded {x : Choice} (hx : x ∈ p.2) : (V x).length ≤ (I p).length :=
    (length_le_encList_of_mem V hx).trans (length_le_encPair_right T P p)
  have fresh := bounded live
  have reused := bounded (label_pool (ts := ts) live)
  have tagBound : (E (a,label p ts a)).length ≤ 3 * (I p).length + 1 := by
    rw [length_encPair]
    change 2 * (V a).length + 1 + (V (label p ts a)).length ≤ _
    omega
  simp only [insert,encList_cons,List.length_append,length_frame]
  change 2 * (E (a,label p ts a)).length + 1 + (T ts).length ≤ _
  omega

theorem tags_poly : ComputableInPolyTime tags S T :=
  classify_poly.comp ((snd G T).prod ((AutarkyProfile.dedup_poly V).comp (options_poly.comp (fst G T))))

theorem refutes_poly : ComputableInPolyTime refutes S B :=
  bool_not.comp (ChoiceMatching.decideMatch_poly.comp (ChoiceMatching.lists_poly.comp (tags_poly.prod (fst G T))))

theorem row_narrows_poly : ComputableInPolyTime
    (fun p : Domain × Domain => rowNarrows p.1 p.2) (encPair D D) B := by
  let k := encPair D D
  let args := fst k L
  let x := snd k L
  have values := allWithInput (test := fun (p : Domain × Domain) x => p.1.1.contains x)
    (snd D D).fst' (contains args.fst'.fst' x)
  exact bool_and' (beq (snd D D).snd' (fst D D).snd') values

theorem check_strengthening_poly : ComputableInPolyTime
    (fun p : State × State => checkStrengthening p.1 p.2) (encPair S S) B := by
  let k := encPair S S
  let t := encPair k D
  let p := fst t D
  let r := snd t D
  let test := row_narrows_poly.comp (p.snd'.prod r)
  have finds := anyWithInput (test := fun (p : (State × State) × Domain) e => rowNarrows p.2 e)
    (fst k D).fst'.fst' test
  have rows := allWithInput (test := fun (p : State × State) d => p.1.1.any (rowNarrows d))
    (snd S S).fst' finds
  have edges := allWithInput (test := fun (p : State × State) e => p.2.2.contains e)
    (fst S S).snd' (contains (fst k E).snd'.snd' (snd k E))
  exact bool_and' rows edges

theorem follow_poly : ComputableInPolyTime follow S O :=
  refutes_poly.ite (const (some true)) MatchingPairFeedback.follow_poly

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (follow_poly.comp start_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRelaxation
