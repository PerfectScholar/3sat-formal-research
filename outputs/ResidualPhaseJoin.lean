import ResidualTernaryTableNative

/-! Store local phase choices independently, with exact witness lifting across visible joins. -/
namespace CanonicalResidual.PhaseJoin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input)

abbrev Factor := CNF Nat × List (CNF Nat)
abbrev Network := List Factor
abbrev Program := List Input

def factor (p : Input) : Factor := (PairProjection.outsideRows p,JointPivot.pool p)

def compile (ps : Program) : Network := ps.map factor

def evalFactor (f : Factor) (a : Nat → Bool) : Bool :=
  f.1.eval a && f.2.any (fun g => g.eval a)

def eval (net : Network) (a : Nat → Bool) : Bool := net.all fun f => evalFactor f a

def Hides (p : Input) (v : Nat) : Prop := v = p.2.1 ∨ v = p.2.2

def Compatible (ps : Program) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → ∀ v, Hides p v → v ∉ q.1.vars

def Visible (ps : Program) (v : Nat) : Prop := ¬ ∃ p ∈ ps, Hides p v

def independent (p q : Input) : Bool :=
  (p == q) || (!q.1.vars.contains p.2.1 && !q.1.vars.contains p.2.2)

def compatibleTest (ps : Program) : Bool := ps.all fun p => ps.all (independent p)

def checkedCompile (ps : Program) : Option Network :=
  if compatibleTest ps then some (compile ps) else none

theorem compatibleTest_spec (ps : Program) : compatibleTest ps = true ↔ Compatible ps := by
  have each (p q : Input) : independent p q = true ↔
      (p ≠ q → ∀ v, Hides p v → v ∉ q.1.vars) := by
    by_cases same : p = q
    · simp [independent,same]
    · have off : (p == q) = false := Bool.eq_false_iff.mpr fun h => same (beq_iff_eq.mp h)
      have tested : independent p q = true ↔ p.2.1 ∉ q.1.vars ∧ p.2.2 ∉ q.1.vars := by
        simp [independent,off,Bool.and_eq_true]
      rw [tested]
      constructor
      · rintro ⟨left,right⟩ _ v (rfl | rfl)
        · exact left
        · exact right
      · intro h
        exact ⟨h same _ (.inl rfl),h same _ (.inr rfl)⟩
  simp only [compatibleTest,List.all_eq_true,each,Compatible]

theorem evalFactor_exact (p : Input) (a : Nat → Bool) :
    evalFactor (factor p) a = true ↔ ∃ b : Nat → Bool,
      (∀ v, ¬ Hides p v → b v = a v) ∧ p.1.eval b = true := by
  have split : evalFactor (factor p) a = true ↔ (PairProjection.project p).eval a = true := by
    simp only [evalFactor,factor,Bool.and_eq_true,List.any_eq_true,JointPivot.pool_eval,
      PairProjection.project,CNF.eval_append]
  rw [split,PairProjection.project_exact]
  simp only [Hides,not_or]
  exact exists_congr fun _ => and_congr_left' ⟨fun h v both => h v both.1 both.2,
    fun h v l r => h v ⟨l,r⟩⟩

theorem eval_compile (ps : Program) (a : Nat → Bool) :
    eval (compile ps) a = true ↔ ∀ p ∈ ps, evalFactor (factor p) a = true := by
  simp [eval,compile,List.all_eq_true]

theorem eval_append (left right : Network) (a : Nat → Bool) :
    eval (left ++ right) a = (eval left a && eval right a) := by
  simp [eval]

theorem checkedCompile_spec {ps : Program} {net : Network} :
    checkedCompile ps = some net ↔ Compatible ps ∧ compile ps = net := by
  by_cases pass : compatibleTest ps = true
  · simp only [checkedCompile,ite_eq_left pass,Option.some.injEq,(compatibleTest_spec ps).mp pass,true_and]
  · have no : ¬ Compatible ps := fun valid => pass ((compatibleTest_spec ps).mpr valid)
    simp [checkedCompile,pass,no]

theorem checkedCompile_merge {left right : Program} {a b : Network}
    (before : checkedCompile left = some a) (after : checkedCompile right = some b)
    (compatible : Compatible (left ++ right)) : checkedCompile (left ++ right) = some (a ++ b) := by
  obtain ⟨_,rfl⟩ := checkedCompile_spec.mp before
  obtain ⟨_,rfl⟩ := checkedCompile_spec.mp after
  exact checkedCompile_spec.mpr ⟨compatible,by simp [compile]⟩

/-- The supports may share visible names. A private endpoint occurs only in its own formula. -/
theorem compile_exact {ps : Program} (compatible : Compatible ps) (a : Nat → Bool) :
    eval (compile ps) a = true ↔
      ∃ b : Nat → Bool, (∀ v, Visible ps v → b v = a v) ∧ ∀ p ∈ ps, p.1.eval b = true := by
  classical
  rw [eval_compile]
  constructor
  · intro tested
    have lift (p : Input) (hp : p ∈ ps) := (evalFactor_exact p a).mp (tested p hp)
    let put (p : Input) (hp : p ∈ ps) : Nat → Bool := (lift p hp).choose
    let hidden (v : Nat) := ∃ p ∈ ps, Hides p v
    let b (v : Nat) := if h : hidden v then put h.choose h.choose_spec.1 v else a v
    have preserved (v : Nat) (h : Visible ps v) : b v = a v := by
      have no : ¬ hidden v := h
      simp only [b,dite_eq_right no]
    refine ⟨b,preserved,fun p hp => ?_⟩
    have congruent : p.1.eval b = p.1.eval (put p hp) := by
      apply CNF.eval_congr
      intro v active
      by_cases h : hidden v
      · have unique : h.choose = p := by
          by_contra other
          exact compatible h.choose h.choose_spec.1 p hp other v h.choose_spec.2 active
        simp only [b,dite_eq_left h,unique]
      · have ownsNot : ¬ Hides p v := fun owns => h ⟨p,hp,owns⟩
        exact (dite_eq_right h).trans (((lift p hp).choose_spec.1 v ownsNot).symm)
    exact congruent.trans (lift p hp).choose_spec.2
  · rintro ⟨b,shared,model⟩ p hp
    apply (evalFactor_exact p a).mpr
    let local_ (v : Nat) := if Hides p v then b v else a v
    refine ⟨local_,fun v no => by simp [local_,no],?_⟩
    have same : p.1.eval local_ = p.1.eval b := by
      apply CNF.eval_congr
      intro v hv
      by_cases owns : Hides p v
      · simp [local_,owns]
      · have vis : Visible ps v := by
          rintro ⟨q,hq,private_⟩
          by_cases eq : q = p
          · exact owns (eq ▸ private_)
          · exact compatible q hq p hp eq v private_ hv
        simpa [local_,owns] using (shared v vis).symm
    exact same.trans (model p hp)

theorem checkedCompile_exact {ps : Program} {net : Network} (found : checkedCompile ps = some net)
    (a : Nat → Bool) : eval net a = true ↔
      ∃ b : Nat → Bool, (∀ v, Visible ps v → b v = a v) ∧ ∀ p ∈ ps, p.1.eval b = true := by
  obtain ⟨ok,rfl⟩ := checkedCompile_spec.mp found
  exact compile_exact ok a

def encFactor := encPair encCNF (encList encCNF)
def encNetwork := encList encFactor
def encProgram := encList PairProjection.encInput

theorem factor_poly : ComputableInPolyTime factor PairProjection.encInput encFactor :=
  PairProjection.outsideRows_poly.prod JointPivot.pool_poly

theorem compile_poly : ComputableInPolyTime compile encProgram encNetwork :=
  map factor_poly

private abbrev encInput := PairProjection.encInput

private theorem independent_poly :
    ComputableInPolyTime (fun p : Input × Input => independent p.1 p.2)
      (encPair encInput encInput) encBool := by
  let a := fst encInput encInput
  let b := snd encInput encInput
  have live := (CNF.computableInPolyTime_vars encNat).comp b.fst'
  exact bool_or' (beq a b)
    (bool_and' (bool_not.comp (contains live a.snd'.fst')) (bool_not.comp (contains live a.snd'.snd')))

theorem compatibleTest_poly : ComputableInPolyTime compatibleTest encProgram encBool := by
  let arg := encPair encProgram encInput
  let captured := fst arg encInput
  have inside : ComputableInPolyTime (fun p : Program × Input => p.1.all (independent p.2)) arg encBool :=
    allWithInput (test := fun (p : Program × Input) q => independent p.2 q)
      (fst encProgram encInput) (independent_poly.comp (captured.snd'.prod (snd arg encInput)))
  exact allWithInput (test := fun (ps : Program) p => ps.all (independent p)) id' inside

set_option maxHeartbeats 800000 in
theorem checkedCompile_poly : ComputableInPolyTime checkedCompile encProgram (encOption encNetwork) := by
  unfold checkedCompile
  exact compatibleTest_poly.ite ((optionSome encNetwork).comp compile_poly) (const none)

private abbrev encSample := encList encNat
private abbrev encFactoredSample := encPair encFactor encSample
private abbrev encNetworkSample := encPair encNetwork encSample

private theorem evalFactor_poly :
    ComputableInPolyTime (fun p : Factor × List Nat => evalFactor p.1 (TernaryTable.assignment p.2))
      encFactoredSample encBool := by
  let evidence := fst encFactor encSample
  let sample := snd encFactor encSample
  have frame := CNF.computableInPolyTime_eval (σ := fun p : Factor × List Nat => TernaryTable.assignment p.2)
    evidence.fst' (contains (fst encFactoredSample encNat).snd' (snd encFactoredSample encNat))
  have branch := TernaryTable.phaseSat_poly.comp (evidence.snd'.prod sample)
  exact bool_and' frame branch

/-- Polynomial time for evaluating a supplied visible assignment. -/
theorem eval_poly :
    ComputableInPolyTime (fun p : Network × List Nat => eval p.1 (TernaryTable.assignment p.2))
      encNetworkSample encBool := by
  have read := (snd encNetworkSample encFactor).prod (fst encNetworkSample encFactor).snd'
  exact allWithInput (test := fun (p : Network × List Nat) (f : Factor) =>
    evalFactor f (TernaryTable.assignment p.2)) (fst encNetwork encSample) (evalFactor_poly.comp' read)

private theorem restrict_encoding (f : CNF Nat) (v : Nat) (b : Bool) :
    (encCNF (f.restrict v b)).length ≤ (encCNF f).length := by
  let kept := f.filter (fun r => decide ((v,b) ∉ r))
  have filtered : (encCNF kept).length ≤ (encCNF f).length :=
    length_encList_sublist BatchBinary.encRow List.filter_sublist
  have lowered : (encCNF (f.restrict v b)).length ≤ (encCNF kept).length := by
    unfold CNF.restrict
    exact length_encList_map_le BatchBinary.encRow BatchBinary.encRow
      (fun _ _ => length_encList_sublist BatchBinary.encLit List.filter_sublist)
  exact lowered.trans filtered

theorem factor_storage (p : Input) :
    (encFactor (factor p)).length ≤ 5 * (PairProjection.encInput p).length := by
  have frame : (encCNF (PairProjection.outsideRows p)).length ≤ (encCNF p.1).length :=
    length_encList_sublist BatchBinary.encRow List.filter_sublist
  have body : (encCNF (PairProjection.localRows p)).length ≤ (encCNF p.1).length :=
    length_encList_sublist BatchBinary.encRow List.filter_sublist
  have phase (a b : Bool) : (encCNF (PairProjection.phase p a b)).length ≤ (encCNF p.1).length :=
    (restrict_encoding _ _ _).trans ((restrict_encoding _ _ _).trans body)
  have h₀ := phase false false
  have h₁ := phase false true
  have h₂ := phase true false
  have h₃ := phase true true
  simp only [encFactor,factor,length_encPair,JointPivot.pool,encList_cons,List.length_append,
    length_frame,encList_nil,List.length_nil]
  omega

theorem compile_storage (ps : Program) : (encNetwork (compile ps)).length ≤ 5 * (encProgram ps).length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have one := factor_storage p
    change (encList encFactor (compile rest)).length ≤
      5 * (encList PairProjection.encInput rest).length at ih
    change (encList encFactor (factor p :: compile rest)).length ≤
      5 * (encList PairProjection.encInput (p :: rest)).length
    simp only [encList_cons,List.length_append,length_frame]
    omega

end CanonicalResidual.PhaseJoin

#print axioms CanonicalResidual.PhaseJoin.compile_exact
#print axioms CanonicalResidual.PhaseJoin.compile_storage
#print axioms CanonicalResidual.PhaseJoin.compile_poly
#print axioms CanonicalResidual.PhaseJoin.checkedCompile_exact
#print axioms CanonicalResidual.PhaseJoin.checkedCompile_merge
#print axioms CanonicalResidual.PhaseJoin.checkedCompile_poly
#print axioms CanonicalResidual.PhaseJoin.eval_poly
