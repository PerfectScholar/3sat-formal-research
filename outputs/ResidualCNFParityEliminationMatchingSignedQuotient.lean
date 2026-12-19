import ResidualCNFParityEliminationMatchingOccurrenceSelections
import ResidualSemanticSupportBinaryQuotientNative

/-! Recover signed choices on the prepared board before building a reservation search state. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open ChoicePair

set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

abbrev SignedTag := Choice × Literal Nat

def orient (table : CNF Nat) (t : ChoiceMatching.Tag) : SignedTag :=
  (t.1,(t.2.2.1,!ChoiceMatching.conflict table t.1 t.2))

def signedTags (table : CNF Nat) (options : List Choice) : List SignedTag :=
  (ChoiceMatching.tags table options).map (orient table)

def projected (table : CNF Nat) (options : List Choice) (a : Choice) : Literal Nat :=
  (orient table (a,ChoiceMatching.label table options a)).2

def collision (a b : Literal Nat) : Bool := (a.1 == b.1) && (a.2 != b.2)

def checkPair (table : CNF Nat) (a b : SignedTag) : Bool :=
  (a.1.1 == b.1.1) || (ChoiceMatching.conflict table a.1 b.1 == collision a.2 b.2)

def checked (table : CNF Nat) (ts : List SignedTag) : Bool :=
  ts.all fun a => ts.all (checkPair table a)

def rowLiterals (ts : List SignedTag) (d : Domain) : Clause Nat :=
  (ts.filter fun t => t.1.1 == d.2).map Prod.snd

def quotient (ts : List SignedTag) (ds : List Domain) : CNF Nat :=
  ds.map (rowLiterals ts)

def Scheme (table : CNF Nat) (options : List Choice) : Prop :=
  ∀ a ∈ options, ∀ b ∈ options, a.1 ≠ b.1 →
    ChoiceMatching.conflict table a b = collision (projected table options a) (projected table options b)

theorem checked_exact (table : CNF Nat) (options : List Choice) :
    checked table (signedTags table options) = true ↔ Scheme table options := by
  simp only [checked,signedTags,ChoiceMatching.tags,List.map_map,List.all_eq_true,
    List.forall_mem_map,Function.comp_apply,checkPair,Bool.or_eq_true,beq_iff_eq,orient]
  constructor
  · intro ok a ha b hb apart
    exact (ok a ha b hb).resolve_left apart
  · intro ok a ha b hb
    by_cases same : a.1 = b.1
    · exact Or.inl same
    · exact Or.inr (ok a ha b hb same)

private theorem rowLiterals_exact {f : ParityCNF} (i : Fin (liveMenus f).length) (l : Literal Nat) :
    l ∈ rowLiterals (signedTags (labelFrame f) (pool f)) ((liveMenus f)[i.val],i.val) ↔
      ∃ p : Offered f i, projected (labelFrame f) (pool f) (i.val,p.val) = l := by
  simp only [rowLiterals,signedTags,ChoiceMatching.tags,List.map_map,List.mem_map,List.mem_filter,
    Function.comp_apply,orient,beq_iff_eq]
  constructor
  · rintro ⟨a,⟨⟨b,hb,eq⟩,same⟩,rfl⟩
    cases eq
    obtain ⟨j,eq,offered⟩ := pool_menu_iff.mp hb
    have idx : j = i := Fin.ext (eq.symm.trans same)
    subst j
    exact ⟨⟨b.2,offered⟩,congrArg (projected (labelFrame f) (pool f)) (Prod.ext eq.symm rfl)⟩
  · rintro ⟨p,rfl⟩
    refine ⟨((i.val,p.val),projected (labelFrame f) (pool f) (i.val,p.val)),
      ⟨⟨(i.val,p.val),?_,rfl⟩,rfl⟩,rfl⟩
    exact pool_menu_iff.mpr ⟨i,rfl,p.property⟩

abbrev formula (f : ParityCNF) : CNF Nat :=
  quotient (signedTags (labelFrame f) (pool f)) (liveMenus f).zipIdx

private abbrev literalOf {f : ParityCNF} {i : Fin (liveMenus f).length} (p : Offered f i) : Literal Nat :=
  projected (labelFrame f) (pool f) (i.val,p.val)

theorem formula_exact {f : ParityCNF} (ok : Scheme (labelFrame f) (pool f)) :
    (formula f).Satisfiable ↔ ∃ p : MenuPicks f, CompatibleMenus f p := by
  classical
  constructor
  · rintro ⟨a,model⟩
    have take (i : Fin (liveMenus f).length) : ∃ p : Offered f i, a (literalOf p).1 = (literalOf p).2 := by
      have row := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem (ChoiceMatching.at_zip _ i))
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp row
      obtain ⟨p,rfl⟩ := (rowLiterals_exact i l).mp hl
      exact ⟨p,on⟩
    let p (i : Fin (liveMenus f).length) : Offered f i := (take i).choose
    refine ⟨p,fun i j => ?_⟩
    by_cases same : i = j
    · subst j
      simp [ChoiceMatching.conflict]
    rw [ok _ (pool_menu_iff.mpr ⟨i,rfl,(p i).property⟩) _ (pool_menu_iff.mpr ⟨j,rfl,(p j).property⟩)
      (fun eq => same (Fin.ext eq))]
    change collision (literalOf (p i)) (literalOf (p j)) = false
    by_cases name : (literalOf (p i)).1 = (literalOf (p j)).1
    · have sign : (literalOf (p i)).2 = (literalOf (p j)).2 :=
        (take i).choose_spec.symm.trans ((congrArg a name).trans (take j).choose_spec)
      simp [collision,name,sign]
    · simp [collision,name]
  · rintro ⟨p,compatible⟩
    let a (x : Nat) := decide (∃ i, (literalOf (p i)).1 = x ∧ (literalOf (p i)).2 = true)
    have model (i : Fin (liveMenus f).length) : a (literalOf (p i)).1 = (literalOf (p i)).2 := by
      cases sign : (literalOf (p i)).2 with
      | true => exact decide_eq_true ⟨i,rfl,sign⟩
      | false =>
        apply decide_eq_false
        rintro ⟨j,name,other⟩
        have apart : j ≠ i := by
          rintro rfl
          simp [sign] at other
        have no := compatible j i
        rw [ok _ (pool_menu_iff.mpr ⟨j,rfl,(p j).property⟩) _ (pool_menu_iff.mpr ⟨i,rfl,(p i).property⟩)
          (fun eq => apart (Fin.ext eq))] at no
        change collision (literalOf (p j)) (literalOf (p i)) = false at no
        simp [collision,name,sign,other] at no
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    obtain ⟨bound,read⟩ := ChoiceMatching.read_zip hd
    let i : Fin (liveMenus f).length := ⟨d.2,bound⟩
    have input : ((liveMenus f)[i.val],i.val) = d := Prod.ext read rfl
    rw [← input]
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨literalOf (p i),(rowLiterals_exact i _).mpr ⟨p i,rfl⟩,model i⟩

def compile (s : Board) : Option (CNF Nat) :=
  let ds := (choices s).zipIdx
  let ts := signedTags s.2 (options ds)
  if checked s.2 ts then some (quotient ts ds) else none

def reduce (f : ParityCNF) : Option (CNF Nat) :=
  if shapeCheck f then
    let s := Fundamental.prepare f
    if ready s then (compile s).map BinaryQuotient.prepare else none
  else none

theorem compile_board {f : ParityCNF} {q : CNF Nat}
    (hit : compile (Fundamental.prepare f) = some q) :
    q = formula f ∧ Scheme (labelFrame f) (pool f) := by
  change (if checked (labelFrame f) (signedTags (labelFrame f) (pool f)) then some (formula f)
    else none) = some q at hit
  split at hit
  · next ok =>
    exact ⟨(Option.some.inj hit).symm,(checked_exact ..).mp ok⟩
  · contradiction

theorem reduce_exact {f : ParityCNF} {q : CNF Nat} (hit : reduce f = some q) :
    q.Satisfiable ↔ ∃ a, parityEval f a = true := by
  unfold reduce at hit
  split at hit
  · next shape =>
    dsimp only at hit
    split at hit
    · next admit =>
      obtain ⟨before,compiled,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨rfl,ok⟩ := compile_board compiled
      have ⟨separated,positive⟩ := Bool.and_eq_true_iff.mp admit
      have pos := (positiveCheck_exact _).mp positive
      exact (BinaryQuotient.prepare_sat _).trans ((formula_exact ok).trans
        ((menu_model_iff _).symm.trans ((choices_model_exact pos).trans
        ((demands_exact (of_decide_eq_true separated) pos).trans
        ((Fundamental.prepare_equiv f).trans (prepare_sat ((shapeCheck_exact _).mp shape)))))))
    · contradiction
  · contradiction

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
