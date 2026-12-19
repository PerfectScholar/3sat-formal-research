import ResidualAffineCoverAliasLinearFuel
import ResidualScopeGuardStarTriangleFree
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support support_mem)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.QuietFrame
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle cofactor_layout)

set_option maxRecDepth 8000
set_option maxHeartbeats 1450000

theorem short_toggle {f : CNF Nat} (layout : Layout f) {x : Nat} (free : ¬ IsUnit f x) :
    ∃ a b : Nat → Bool, (base f).eval a = true ∧ (base f).eval b = true ∧
      a x = false ∧ b x = true ∧ ∀ y,y ≠ x → a y = b y := by
  have spaced : Separated f {x} := by
    intro r hr s hs near u hu v hv
    exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2).trans
      (Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2).symm
  obtain ⟨outside,fill⟩ := extend_base_uniform layout {x} spaced (by simpa using free)
  let a : Nat → Bool := fun y => if y ∈ ({x} : Finset Nat) then false else outside y
  let b : Nat → Bool := fun y => if y ∈ ({x} : Finset Nat) then true else outside y
  exact ⟨a,b,fill (fun _ => false),fill (fun _ => true),by simp [a],by simp [b],fun y hy => by simp [a,b,hy]⟩

private theorem restore_short {f : CNF Nat} {a : Nat → Bool} (model : (base f).eval a = true) :
    Backbone.restore (table f) a = a :=
  Backbone.restore_model (base_binary f) (ordered f) model

theorem lookup_of_toggle {f : CNF Nat} {x : Nat}
    (toggle : ∃ a b : Nat → Bool, (base f).eval a = true ∧ (base f).eval b = true ∧
      a x = false ∧ b x = true ∧ ∀ y,y ≠ x → a y = b y) :
    Backbone.lookup (table f,x) = (none,(x,true)) := by
  obtain ⟨a,b,lo,hi,off,on,agree⟩ := toggle
  have loRest := congrFun (restore_short lo) x
  have hiRest := congrFun (restore_short hi) x
  rcases reading : Backbone.lookup (table f,x) with ⟨fixed,⟨y,s⟩⟩
  cases fixed with
  | some bit =>
    simp only [Backbone.restore,reading,Option.getD_some,off,on] at loRest hiRest
    exact (Bool.false_ne_true (loRest.symm.trans hiRest)).elim
  | none =>
    by_cases same : y = x
    · subst y
      have sign : s = true := by simpa [Backbone.restore,reading,Literal.eval,on] using hiRest
      subst s
      rfl
    · simp only [Backbone.restore,reading,Option.getD_none,Literal.eval,off,on] at loRest hiRest
      have litSame := congrArg (fun bit : Bool => bit == s) (agree y same)
      exact (Bool.false_ne_true (loRest.symm.trans (litSame.trans hiRest))).elim

theorem lookup_free {f : CNF Nat} (layout : Layout f) {x : Nat} (free : ¬ IsUnit f x) :
    Backbone.lookup (table f,x) = (none,(x,true)) :=
  lookup_of_toggle (short_toggle layout free)

private theorem clean_names {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) :
    r.Nodup ∧ SignedPropagationSubstitution.tautology r = false := by
  refine ⟨List.Nodup.of_map Prod.fst distinct,Bool.eq_false_iff.mpr ?_⟩
  intro bad
  obtain ⟨l,here,opposite⟩ := List.any_eq_true.mp bad
  have contains : PropagationRepair.opposite l ∈ r := List.contains_iff_mem.mp opposite
  have same := List.inj_on_of_nodup_map distinct here contains (by rfl)
  rcases l with ⟨v,b⟩
  cases b <;> simp [PropagationRepair.opposite] at same

theorem normal_of_arity {f : CNF Nat} (arity : ∀ r ∈ f,r.length = (support r).card) :
    Normalized f := by
  intro r used
  apply clean_names
  apply Twin.BinaryConsequences.nodup_of_full_card
  change (support r).card = (r.map Prod.fst).length
  rw [List.length_map,arity r used]

theorem fixed_without_units {f : CNF Nat} (layout : Layout f) (none : ∀ x,¬ IsUnit f x) :
    Fixed f := by
  apply fixed_of_identity_views (normal_of_arity layout.arity)
  rintro ⟨x,b⟩ _
  unfold Backbone.view
  rw [lookup_free layout (none x)]
  cases b <;> rfl

private theorem lookup_unit {f : CNF Nat} (layout : Layout f) {x : Nat} {b : Bool}
    (unit : [(x,b)] ∈ base f) : (Backbone.lookup (table f,x)).1 = some b := by
  have used : x ∈ f.vars := CNF.mem_vars.mpr ⟨[(x,b)],base_subset f unit,b,List.mem_cons_self⟩
  have listed : x ∈ (scope f).2 := (List.perm_insertionSort ..).mem_iff.mpr (CNF.mem_distinctVars.mpr used)
  obtain ⟨a,model,_⟩ := extend_base layout ∅ (by simp [Separated]) (by simp) (fun _ => false)
  have sat : (base f).Satisfiable := ⟨a,model⟩
  unfold table
  rw [lookup_entry _ listed]
  apply (Backbone.choose_fixed_exact (base_binary f) sat (ordered f) x b).mpr
  intro a accepted
  simpa [Clause.eval_cons,Literal.eval] using (CNF.eval_eq_true_iff ..).mp accepted _ unit

theorem quotient_of_unit {f : CNF Nat} (layout : Layout f) {x : Nat} {b : Bool}
    (unit : [(x,b)] ∈ base f) : quotient f = f.restrict x b := by
  let read : Literal Nat → Backbone.View := fun l => Backbone.view (table f,l)
  have active (s : Bool) : (read (x,s)).1 = some (b == s) := by
    change (Backbone.lookup (table f,x)).1.map (· == s) = some (b == s)
    rw [lookup_unit layout unit]
    rfl
  have away {l : Literal Nat} (different : l.1 ≠ x) : read l = (none,l) := by
    obtain ⟨v,s⟩ := l
    have free : ¬ IsUnit f v := by
      rintro ⟨value,also⟩
      exact different (congrArg Prod.fst (layout.uniqueUnit (v,value) (x,b) also unit))
    unfold read Backbone.view
    rw [lookup_free layout free]
    cases s <;> rfl
  have trueAt (c : Clause Nat) :
      (c.map read).any (fun v => v.1 == some true) = decide ((x,b) ∈ c) := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
      rcases l with ⟨v,s⟩
      by_cases eq : v = x
      · subst v
        cases b <;> cases s <;> simp [active,ih,Prod.ext_iff]
      · simp [away (l := (v,s)) eq,ih,Prod.ext_iff,Ne.symm eq]
  have strip (c : Clause Nat) :
      ((c.map read).filter fun v => !v.1.isSome).map Prod.snd =
        c.filter (fun l => decide (l.1 ≠ x)) := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
      rcases l with ⟨v,s⟩
      by_cases eq : v = x
      · subst v
        simpa [active] using ih
      · simpa [away (l := (v,s)) eq,eq] using congrArg (List.cons (v,s)) ih
  let clipped : Clause Nat → Clause Nat := fun r => r.filter (fun l => decide (l.1 ≠ x))
  have keep (r : Clause Nat) (hr : r ∈ f) : (clipped r).Nodup ∧
      SignedPropagationSubstitution.tautology (clipped r) = false := by
    have pair := Twin.BinaryConsequences.nodup_of_full_card (xs := r.map Prod.fst) (by
      change (support r).card = (r.map Prod.fst).length
      rw [List.length_map,layout.arity r hr])
    have sub : (clipped r).Sublist r := List.filter_sublist
    exact clean_names ((sub.map Prod.fst).nodup pair)
  have clip_eq (r : Clause Nat) (unhit : (x,b) ∉ r) :
      clipped r = r.filter (fun l => decide (l ≠ (x,!b))) := by
    apply List.filter_congr
    rintro ⟨v,s⟩ onRow
    by_cases same : v = x
    · subst v
      have sign : s ≠ b := fun hit => unhit (hit ▸ onRow)
      cases b <;> cases s <;> simp_all
    · simp [same,Prod.ext_iff]
  have reduce (g : CNF Nat) (inside : g ⊆ f) : Backbone.rewrite (table f,g) = g.restrict x b := by
    induction g with
    | nil => rfl
    | cons r g ih =>
      have old := inside List.mem_cons_self
      have tail := ih fun _ h => inside (List.mem_cons_of_mem _ h)
      have rowEq : Backbone.row (table f,r) =
          if (x,b) ∈ r then none else some (clipped r) := by
        change Backbone.residual (r.map read) = _
        rw [Backbone.residual,trueAt,strip,List.dedup_eq_self.mpr (keep r old).1]
        by_cases hit : (x,b) ∈ r <;> simp [hit,clipped]
      unfold Backbone.rewrite CNF.restrict at tail ⊢
      by_cases hit : (x,b) ∈ r
      · simpa [rowEq,hit] using tail
      · simpa [rowEq,hit,(keep r old).2] using And.intro (clip_eq r hit) tail
  exact reduce f (fun _ h => h)

abbrev Query := CNF Nat × Clause Nat

def trial (q : Query) : Bool :=
  !TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (q.1.restrictList q.2)))

theorem trial_sound {q : Query} (blocked : trial q = true) : ¬ (q.1.restrictList q.2).Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨w,lifted⟩ := (LinearFuel.close_exact (q.1.restrictList q.2)).mpr ⟨a,model⟩
  have yes : TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (q.1.restrictList q.2))) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨fun _ h => (SourceTorso.mem_binary.mp h).2,w,
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp lifted r (SourceTorso.mem_binary.mp hr).1⟩
  simp [trial,yes] at blocked

theorem learned_pair {f : CNF Nat} {u v : Nat} (different : u ≠ v) {a b : Bool}
    (blocked : trial (f,[(u,a),(v,b)]) = true) {model : Nat → Bool} (valid : f.eval model = true) :
    Clause.eval model [(u,!a),(v,!b)] = true := by
  have forbids : ¬ (model u = a ∧ model v = b) := by
    rintro ⟨yes,also⟩
    have nd : ([(u,a),(v,b)].map Prod.fst).Nodup := by simpa using different
    apply trial_sound blocked
    exact (CNF.satisfiable_restrictList_iff f nd).mpr ⟨model,by
      intro l used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact yes
      · exact also,valid⟩
  cases left : model u <;> cases right : model v <;> cases a <;> cases b <;>
    simp_all [Clause.eval_cons,Literal.eval]

theorem quiet_without_units {f : CNF Nat} (layout : Layout f) (none : ∀ x,¬ IsUnit f x) :
    LinearFuel.close f = f ∧ TwoSAT.solve (SourceTorso.binaryRows f) = true := by
  have stable := fixed_without_units layout none
  obtain ⟨a,ha,_⟩ := extend_base layout ∅ (by simp [Separated]) (by simp) (fun _ => false)
  refine ⟨(LinearFuel.close_eq f).trans (close_of_fixed stable),?_⟩
  exact (TwoSAT.solve_eq_true_iff _).mpr ⟨base_binary f,a,ha⟩

theorem triangle_free_without_units {f : CNF Nat} (linear : HornPair.LinearThree f)
    (triangle : NoTriangle f) {u v : Nat} (apart : u ≠ v) (a b : Bool)
    (none : ∀ x,¬ IsUnit ((f.restrict u a).restrict v b) x) :
    trial (f,[(u,a),(v,b)]) = false := by
  obtain ⟨same,live⟩ := quiet_without_units (cofactor_layout linear triangle u v apart a b) none
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close ((f.restrict u a).restrict v b)))) = false
  rw [same,live]
  rfl

theorem trial_poly : ComputableInPolyTime trial (encPair encCNF BatchBinary.encRow) encBool :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (SourceTorso.binary_rows_poly.comp
    (LinearFuel.close_poly.comp CanonicalResidual.SemanticSupport.FloodClosure.restrictList_poly)))

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor
