import ResidualIncidencePhaseIdentificationDirectedHardness

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev K := encPair N N
private abbrev W := encPair C encBits

def reduce (f : Rows) : Rows :=
  if EUThreeSAT.syntaxCheck f then wrap f else wrap PairEraseSemantic.emptyCube

def Promise (g : Rows) : Prop :=
  g.IsExactThreeDistinct ∧ g.eval (fun v => v == 3) = true ∧ Partition.localRows g 0 1 = incident

def PairLive (f : Rows) : Prop := 0 ∈ f.vars ∧ 1 ∈ f.vars

theorem image_live (f : Rows) : PairLive (wrap f) := by
  refine ⟨CNF.mem_vars.mpr ⟨[(3,true),(0,false),(2,true)],?_,false,by simp⟩,
    CNF.mem_vars.mpr ⟨[(3,true),(2,false),(1,true)],?_,true,by simp⟩⟩ <;> simp [wrap,incident]

theorem reduce_live (f : Rows) : PairLive (reduce f) := by
  unfold reduce
  split <;> exact image_live _

theorem wrap_poly : ComputableInPolyTime wrap C C := by
  have bump : ComputableInPolyTime Nat.succ N N := binary_add' id' (const 1)
  exact listAppend' (const incident)
    ((CNF.computableInPolyTime_relabel bump).comp PairEraseSemantic.guarded_poly)

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite wrap_poly (const (wrap PairEraseSemantic.emptyCube))

theorem reduce_promise (f : Rows) : Promise (reduce f) := by
  have pack (g : Rows) (well : g.IsExactThreeDistinct) : Promise (wrap g) :=
    ⟨exact_shape well,known_model g,fixed_incidence g⟩
  unfold reduce
  split
  · next ok => exact pack f ((EUThreeSAT.syntaxCheck_iff _).mp ok)
  · exact pack _ PairEraseSemantic.emptyCube_width

theorem reduce_all_choices (f : Rows) (flip : Bool) :
    (Safe (reduce f) (0,1,flip) ↔ f ∉ EUThreeSAT) ∧
      (Safe (reduce f) (1,0,flip) ↔ f ∉ EUThreeSAT) ∧
      (Symmetric (reduce f) flip ↔ f ∉ EUThreeSAT) := by
  by_cases well : f.IsExactThreeDistinct
  · have yes := (EUThreeSAT.syntaxCheck_iff f).mpr well
    have copies := both_overwrites_exact well flip
    have diagonal := both_diagonals_exact well flip
    simpa [reduce,yes,show f ∉ EUThreeSAT ↔ ¬ f.Satisfiable from by
      change ¬ (f.IsExactThreeDistinct ∧ f.Satisfiable) ↔ _
      simp [well]] using And.intro copies.1 (And.intro copies.2 diagonal)
  · have no := Bool.eq_false_of_not_eq_true (fun yes => well ((EUThreeSAT.syntaxCheck_iff _).mp yes))
    have excluded : f ∉ EUThreeSAT := fun member => well member.1
    have dead := PairEraseSemantic.emptyCube_unsat
    have copies := both_overwrites_exact PairEraseSemantic.emptyCube_width flip
    have diagonal := both_diagonals_exact PairEraseSemantic.emptyCube_width flip
    simp only [reduce,no,Bool.false_eq_true,ite_false]
    exact ⟨⟨fun _ => excluded,fun _ => copies.1.mpr dead⟩,
      ⟨fun _ => excluded,fun _ => copies.2.mpr dead⟩,⟨fun _ => excluded,fun _ => diagonal.mpr dead⟩⟩

def Requested (symmetric : Bool) (f : Rows) : Prop :=
  if symmetric then ∃ flip, Symmetric f flip
  else ∃ flip,Safe f (0,1,flip) ∨ Safe f (1,0,flip)

theorem reduce_requested (symmetric : Bool) (f : Rows) :
    Requested symmetric (reduce f) ↔ f ∉ EUThreeSAT := by
  cases symmetric
  · change (∃ flip,Safe (reduce f) (0,1,flip) ∨ Safe (reduce f) (1,0,flip)) ↔ _
    constructor
    · rintro ⟨flip,h | h⟩
      · exact (reduce_all_choices f flip).1.mp h
      · exact (reduce_all_choices f flip).2.1.mp h
    · exact fun h => ⟨false,Or.inl ((reduce_all_choices f false).1.mpr h)⟩
  · change (∃ flip,Symmetric (reduce f) flip) ↔ _
    exact ⟨fun ⟨flip,h⟩ => (reduce_all_choices f flip).2.2.mp h,
      fun h => ⟨false,(reduce_all_choices f false).2.2.mpr h⟩⟩

def language (flip : Bool) : Set Rows := {f | PairLive f → Safe f (0,1,flip)}

def badAt (flip : Bool) (f : Rows) (a : Nat → Bool) : Bool :=
  f.eval a && !(f.eval (move (0,1,flip) a))

def bad (flip : Bool) (p : Rows × List Bool) : Bool :=
  (p.1.vars.contains 0 && p.1.vars.contains 1) && badAt flip p.1 (SAT.assignment p.1 p.2)

private theorem restore_move (flip : Bool) (a : Nat → Bool) :
    SignedPropagationSubstitution.restore (substitution 0 1 flip) a = move (0,1,flip) a := by
  funext v
  by_cases eq : v = 1
  · subst v
    simp [SignedPropagationSubstitution.restore,substitution,move]
  · simp [SignedPropagationSubstitution.restore,substitution,move,eq,signedValue,Function.update_of_ne]

theorem bad_poly (flip : Bool) : ComputableInPolyTime (bad flip) W B := by
  let p := fst C encBits
  let vars := (CNF.computableInPolyTime_vars N).comp p
  let live := bool_and' (contains vars (const 0)) (contains vars (const 1))
  have base : ComputableInPolyTime (fun q : Rows × List Bool => q.1.eval (SAT.assignment q.1 q.2)) W B :=
    CNF.computableInPolyTime_eval p SAT.computableInPolyTime_assignment
  let rewritten := identify_poly.comp
    ((p.prod (const (encOut := K) (0,1))).prod (const (encOut := B) flip))
  have agrees : ComputableInPolyTime (fun q : Rows × List Bool =>
      (identify q.1 0 1 flip).eval (SAT.assignment q.1 q.2)) W B :=
    CNF.computableInPolyTime_eval rewritten SAT.computableInPolyTime_assignment
  apply (bool_and' live (bool_and' base (bool_not.comp agrees))).of_enc_eq
  intro x
  simp [bad,badAt,Function.comp_apply,identify,SignedPropagationSubstitution.rewrite_eval,restore_move]

private theorem bad_exact (flip : Bool) (p : Rows × List Bool) :
    bad flip p = true ↔ PairLive p.1 ∧ p.1.eval (SAT.assignment p.1 p.2) = true ∧
      ¬ p.1.eval (move (0,1,flip) (SAT.assignment p.1 p.2)) = true := by
  simp only [bad,badAt,PairLive,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem]

private theorem badAt_congr {flip : Bool} {f : Rows} {a b : Nat → Bool}
    (left : 0 ∈ f.vars) (agree : ∀ v ∈ f.vars,b v = a v) :
    badAt flip f b = badAt flip f a := by
  have before : f.eval b = f.eval a := CNF.eval_congr agree
  have after : f.eval (move (0,1,flip) b) = f.eval (move (0,1,flip) a) := by
    apply CNF.eval_congr
    intro v live
    by_cases v1 : v = 1
    · subst v
      simpa [move] using congrArg (fun value => signedValue value flip) (agree 0 left)
    · simpa [move,Function.update_of_ne,v1] using agree v live
  simp only [badAt,before,after]

theorem verifies_bad (flip : Bool) : IsVerifier C Polynomial.X (bad flip) (language flip)ᶜ := by
  classical
  apply IsVerifier.of_padding
  · intro f w _ found good
    obtain ⟨live,yes,no⟩ := (bad_exact flip (f,w)).mp found
    exact no (good live _ yes)
  · intro f no
    change ¬ (PairLive f → Safe f (0,1,flip)) at no
    obtain ⟨live,denied⟩ := not_imp.mp no
    obtain ⟨a,found⟩ := not_forall.mp denied
    obtain ⟨yes,failed⟩ := not_imp.mp found
    have broken : badAt flip f a = true := by simp [badAt,yes,Bool.eq_false_of_not_eq_true failed]
    refine ⟨f.vars.map a,by simpa using SAT.length_vars_le f,fun pad => ?_⟩
    let b := SAT.assignment f (f.vars.map a ++ List.replicate pad false)
    have counter : badAt flip f b = true :=
      (badAt_congr live.1 (fun _ used => SAT.assignment_vars_map_append f a _ used)).trans broken
    simpa [bad,b,live.1,live.2] using counter

theorem fixed_overwrite_coNPComplete (flip : Bool) : coNPComplete C (language flip) := by
  have upper : language flip ∈ coNP C := mem_coNP.mpr (mem_NP.mpr ⟨_,_,bad_poly flip,verifies_bad flip⟩)
  have lower : PolyTimeReducible C C EUThreeSATᶜ (language flip) := by
    refine ⟨reduce,reduce_poly,fun f => ?_⟩
    change f ∉ EUThreeSAT ↔ (PairLive (reduce f) → Safe (reduce f) (0,1,flip))
    rw [imp_iff_right (reduce_live f)]
    exact (reduce_all_choices f flip).1.symm
  exact ⟨upper,EUThreeSAT_npHard.compl.trans lower⟩

theorem P_eq_NP_of_promised_pair_decider (symmetric : Bool) (check : Rows → Bool)
    (native : ComputableInPolyTime check C B)
    (correct : ∀ f, Promise f → (check f = true ↔ Requested symmetric f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !check (reduce f),bool_not.comp (native.comp reduce_poly),fun f => ?_⟩
    have tested := (correct _ (reduce_promise f)).trans (reduce_requested symmetric f)
    cases h : check (reduce f) <;> simp_all
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

#print axioms wrap_poly
#print axioms reduce_poly
#print axioms reduce_promise
#print axioms reduce_all_choices
#print axioms reduce_requested
#print axioms verifies_bad
#print axioms fixed_overwrite_coNPComplete
#print axioms P_eq_NP_of_promised_pair_decider

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness
