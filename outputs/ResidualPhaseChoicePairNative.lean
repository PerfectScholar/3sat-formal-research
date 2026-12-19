import ResidualPhaseChoicePair
import ResidualPhaseChoiceLeafNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.ProjectionWidth.ChoicePair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit blocked)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D

set_option maxHeartbeats 1300000

theorem offer_poly : ComputableInPolyTime (fun p : Domain × Lit => offer p.1 p.2) (encPair D L) V :=
  (fst D L).snd'.prod (snd D L)

theorem allowed_poly :
    ComputableInPolyTime (fun p : Relation × Edge => allowed p.1 p.2.1 p.2.2) (encPair T E) encBool := by
  let rel := fst T E
  let pair := snd T E
  exact bool_and' (contains rel pair) (contains rel (pair.snd'.prod pair.fst'))

private theorem support_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × Choice => support p.1.1 p.1.2 p.2)
      (encPair Q V) encBool := by
  let t := encPair Q V
  let fields := fst t L
  let a := offer_poly.comp (fields.fst'.snd'.prod (snd t L))
  exact anyWithInput (test := fun (p : (Relation × Domain) × Choice) l => allowed p.1.1 (offer p.1.2 l) p.2)
    (fst Q V).snd'.fst' (allowed_poly.comp (fields.fst'.fst'.prod (a.prod fields.snd')))

theorem joint_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × Edge => joint p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair Q E) encBool := by
  let t := encPair Q E
  let fields := fst t L
  let a := offer_poly.comp (fields.fst'.snd'.prod (snd t L))
  let rel := fields.fst'.fst'
  have left := allowed_poly.comp (rel.prod (a.prod fields.snd'.fst'))
  have right := allowed_poly.comp (rel.prod (a.prod fields.snd'.snd'))
  exact anyWithInput (test := fun (p : (Relation × Domain) × Edge) l =>
    allowed p.1.1 (offer p.1.2 l) p.2.1 && allowed p.1.1 (offer p.1.2 l) p.2.2)
    (fst Q E).snd'.fst' (bool_and' left right)

private theorem touches_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × Domain => touches p.1.1 p.1.2 p.2)
      (encPair Q D) encBool := by
  let t := encPair Q D
  let u := encPair t L
  let data := fst u L
  let r := data.fst'.fst'.snd'
  let s := data.fst'.snd'
  let a := offer_poly.comp (r.prod data.snd')
  let b := offer_poly.comp (s.prod (snd u L))
  have check := allowed_poly.comp (data.fst'.fst'.fst'.prod (a.prod b))
  have candidates := anyWithInput (test := fun (p : ((Relation × Domain) × Domain) × Lit) k =>
    !allowed p.1.1.1 (offer p.1.1.2 p.2) (offer p.1.2 k))
    (fst t L).snd'.fst' (bool_not.comp check)
  exact anyWithInput (test := fun (p : (Relation × Domain) × Domain) l =>
    p.2.1.any fun k => !allowed p.1.1 (offer p.1.2 l) (offer p.2 k))
    (fst Q D).snd'.fst' candidates

theorem others_poly :
    ComputableInPolyTime (fun p : List Domain × Domain => others p.1 p.2) (encPair G D) G := by
  let arg := encPair G D
  exact filterWithInput (test := fun (p : List Domain × Domain) d => d.2 != p.2.2)
    (fst G D) (bool_not.comp (beq (snd arg D).snd' (fst arg D).snd'.snd'))

theorem neighbors_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × List Domain => neighbors p.1.1 p.1.2 p.2)
      (encPair Q G) G :=
  filterWithInput (test := fun (p : (Relation × Domain) × List Domain) d => touches p.1.1 p.1.2 d)
    (snd Q G) (touches_poly.comp ((fst (encPair Q G) D).fst'.prod (snd (encPair Q G) D)))

theorem restrict_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × Domain => restrict p.1.1 p.1.2 p.2)
      (encPair Q D) D := by
  let t := encPair Q D
  let data := fst t L
  let b := offer_poly.comp (data.snd'.prod (snd t L))
  have remains := filterWithInput (test := fun (p : (Relation × Domain) × Domain) l => support p.1.1 p.1.2 (offer p.2 l))
    (snd Q D).fst' (support_poly.comp (data.fst'.prod b))
  exact remains.prod (snd Q D).snd'

private theorem keepEdge_poly :
    ComputableInPolyTime (fun p : (((Relation × Domain) × Domain) × Domain) × Edge =>
      keepEdge p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encPair (encPair (encPair Q D) D) E) encBool := by
  let front := encPair (encPair Q D) D
  let pair := snd front E
  let fields := fst front E
  let left := fields.fst'.snd'.snd'
  let right := fields.snd'.snd'
  let a := pair.fst'.fst'
  let b := pair.snd'.fst'
  let near := bool_or' (bool_and' (beq a left) (beq b right)) (bool_and' (beq a right) (beq b left))
  exact bool_or' (bool_not.comp near) (joint_poly.comp (fields.fst'.fst'.prod pair))

private theorem cut_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × List Domain => cut p.1.1 p.1.2 p.2)
      (encPair Q G) T := by
  let arg := encPair Q G
  let near := snd Q G
  have size := (length_list D).comp near
  have two := decide_eq' size (const (encOut := encUnary) 2)
  have row (i : Nat) : ComputableInPolyTime (fun p : (Relation × Domain) × List Domain => p.2.getD i ([],0)) arg D := by
    simpa only [List.getD_eq_getElem?_getD] using
      (listGetDWithInput near (const (encOut := encUnary) i) (([],0) : Domain))
  have fields := ((fst Q G).prod (row 0)).prod (row 1)
  have keep := filterWithInput (test := fun (p : (Relation × Domain) × List Domain) e =>
    keepEdge p.1.1 p.1.2 (p.2.getD 0 ([],0)) (p.2.getD 1 ([],0)) e)
    (fst Q G).fst' (keepEdge_poly.comp ((fields.comp (fst arg E)).prod (snd arg E)))
  apply (two.ite keep (fst Q G).fst').of_enc_eq
  rintro ⟨⟨rel,r⟩, _ | ⟨p,_ | ⟨q,_ | ⟨e,tail⟩⟩⟩⟩ <;> rfl

theorem contract_poly :
    ComputableInPolyTime (fun p : State × Domain => contract p.1 p.2) P S := by
  let s := fst S D
  let r := snd S D
  have rest := others_poly.comp (s.fst'.prod r)
  have args := s.snd'.prod r
  have near := neighbors_poly.comp (args.prod rest)
  have rows := mapWithInput (f := fun (p : State × Domain) d => restrict p.1.2 p.2 d)
    rest (restrict_poly.comp ((args.comp (fst P D)).prod (snd P D)))
  exact rows.prod (cut_poly.comp (args.prod near))

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P encBool := by
  let s := fst S D
  let r := snd S D
  have rest := others_poly.comp (s.fst'.prod r)
  have near := neighbors_poly.comp ((s.snd'.prod r).prod rest)
  exact unary_le' ((length_list D).comp near) (const 2)

private theorem pick_poly : ComputableInPolyTime pick S (encOption D) :=
  findWithInput (fst G T) eligible_poly

theorem emptyDomain_poly : ComputableInPolyTime emptyDomain S encBool := by
  have empty : ComputableInPolyTime (fun p : State × Domain => p.2.1.isEmpty) (encPair S D) encBool := by fun_prop
  exact anyWithInput (fst G T) empty

theorem advance_poly : ComputableInPolyTime advance S S := by
  have step := optionElimWithInput (body := contract) pick_poly id' contract_poly
  exact (emptyDomain_poly.ite id' step).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem contract_bits (s : State) (r : Domain) : (S (contract s r)).length ≤ (S s).length := by
  have smaller (x : Domain) : (D (restrict s.2 r x)).length ≤ (D x).length := by
    have sub : (R (restrict s.2 r x).1).length ≤ (R x.1).length :=
      length_encList_sublist L (restrict_sublist s.2 r x)
    rw [length_encPair,length_encPair]
    change 2 * (R (restrict s.2 r x).1).length + 1 + (encUnary x.2).length ≤ _
    omega
  have dSmall : (G (contract s r).1).length ≤ (G s.1).length :=
    (length_encList_map_le D D (fun d _ => smaller d)).trans (length_encList_sublist D List.filter_sublist)
  have rSmall : (T (contract s r).2).length ≤ (T s.2).length :=
    length_encList_sublist E (cut_sublist ..)
  rw [length_encPair,length_encPair]
  omega

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  unfold advance
  split
  · exact le_rfl
  · cases h : pick s
    · exact le_rfl
    · exact contract_bits ..

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem options_poly : ComputableInPolyTime options G (encList V) := by
  let arg := encPair G D
  have choices := mapWithInput (f := fun (p : List Domain × Domain) l => offer p.2 l)
    (snd G D).fst' (offer_poly.comp ((fst arg L).snd'.prod (snd arg L)))
  exact flatMapWithInput id' choices

private theorem relation_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Choice => initialRelation p.1 p.2) (encPair C (encList V)) T := by
  let arg := encPair C (encList V)
  let t := encPair arg V
  let fields := fst t V
  let a := fields.snd'
  let b := snd t V
  have pair := ChoicePath.compatible_poly.comp (fields.fst'.fst'.prod (a.snd'.prod b.snd'))
  have candidates := filterWithInput (test := fun (p : (CNF Nat × List Choice) × Choice) (b : Choice) =>
    ChoicePath.compatible p.1.1 p.2.2 b.2) (fst arg V).snd' pair
  have edges := mapWithInput (f := fun (p : (CNF Nat × List Choice) × Choice) b => (p.2,b))
    candidates (a.prod b)
  exact flatMapWithInput (snd C (encList V)) edges

theorem start_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => start p.1 p.2) (encPair C C) S := by
  have domains := (zipIdx R).comp ChoiceLeaf.trim_poly
  have state := (snd C G).prod (relation_poly.comp ((fst C G).prod (options_poly.comp (snd C G))))
  exact state.comp ((fst C C).prod domains)

theorem decideResidual_poly : ComputableInPolyTime decideResidual S (encOption encBool) := by
  have empty : ComputableInPolyTime (fun p : State => p.1.isEmpty) S encBool := by fun_prop
  exact emptyDomain_poly.ite (const (some true)) (empty.ite (const (some false)) (const none))

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) (encOption encBool) := by
  have check := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact check.ite (const (some true)) (decideResidual_poly.comp (sweep_poly.comp start_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encBool) :=
  run_poly.comp (BinaryAffine.setup_poly.snd'.prod ChoicePath.remaining_poly)

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) := by
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ChoiceLeaf.refute_poly
    ((optionSome encBool).comp (snd C encBool))
  exact machine.of_enc_eq (fun f => by cases h : attempt f <;> simp [refute,h])

end CanonicalResidual.ProjectionWidth.ChoicePair

#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.contract_bits
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.sweep_poly
#print axioms CanonicalResidual.ProjectionWidth.ChoicePair.refute_poly
