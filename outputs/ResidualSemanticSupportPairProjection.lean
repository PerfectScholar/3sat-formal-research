import ResidualSemanticSupportPairComponents
import ResidualSemanticSupportSplitRetagNative

/-! Eliminate all initially certified signed pairs without expanding a truth table. -/
namespace CanonicalResidual.SemanticSupport.PairComponents

open Cslib.Logic.PL Cslib.Complexity
open SinglePairPivot (rowCount eligible)

def frozen (f : CNF Nat) : List Nat := f.distinctVars.filter (SplitRetag.marked f)

def drop (p : CNF Nat × Nat) : CNF Nat := if eligible p then BoundedPivot.output p else p.1

def projectOn (f : CNF Nat) (vs : List Nat) : CNF Nat := vs.foldl (fun g v => drop (g,v)) f

def project (f : CNF Nat) : CNF Nat := projectOn f (frozen f)

theorem frozen_bounds (f : CNF Nat) (v : Nat) (h : v ∈ frozen f) (b : Bool) : rowCount f (v,b) ≤ 1 := by
  have pair := (List.mem_filter.mp h).2
  simp only [SplitRetag.marked,Bool.and_eq_true,beq_iff_eq] at pair
  cases b
  · exact Nat.le_of_eq pair.1
  · exact Nat.le_of_eq pair.2

private theorem isEligible {f : CNF Nat} {v : Nat} (count : ∀ b, rowCount f (v,b) ≤ 1) :
    eligible (f,v) = true :=
  (SinglePairPivot.eligible_iff _).mpr fun b => (SinglePairPivot.phase_le_rowCount _ b).trans (count (!b))

theorem drop_count (p : CNF Nat × Nat) (l : Literal Nat) : rowCount (drop p) l ≤ rowCount p.1 l := by
  unfold drop
  split
  · exact SinglePairPivot.output_rowCount p (by assumption) l
  · exact le_rfl

private theorem drop_vars (p : CNF Nat × Nat) : (drop p).vars ⊆ p.1.vars := by
  intro v hv
  unfold drop at hv
  split at hv
  · obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp hv
    have original := (SinglePairPivot.output_flatten p (by assumption)).subset (List.mem_flatten.mpr ⟨r,hr,hit⟩)
    obtain ⟨q,hq,same⟩ := List.mem_flatten.mp (List.mem_filter.mp original).1
    exact CNF.mem_vars.mpr ⟨q,hq,b,same⟩
  · exact hv

theorem projectOn_vars (f : CNF Nat) (vs : List Nat) : (projectOn f vs).vars ⊆ f.vars := by
  induction vs generalizing f with
  | nil => exact List.Subset.refl _
  | cons v vs ih =>
    intro w h
    exact drop_vars (f,v) (ih (drop (f,v)) h)

theorem projectOn_removes (f : CNF Nat) (vs : List Nat)
    (bounded : ∀ v ∈ vs, ∀ b, rowCount f (v,b) ≤ 1) : ∀ v ∈ vs, v ∉ (projectOn f vs).vars := by
  induction vs generalizing f with
  | nil => simp
  | cons v vs ih =>
    intro w hw
    rcases List.mem_cons.mp hw with same | back
    · subst w
      intro h
      have eligible := isEligible (bounded v List.mem_cons_self)
      have retains := projectOn_vars (drop (f,v)) vs h
      exact SinglePairPivot.output_eliminates (f,v) eligible (by simpa [drop,eligible] using retains)
    · exact ih (drop (f,v)) (fun u hu b => (drop_count _ _).trans (bounded u (List.mem_cons_of_mem _ hu) b)) w back

theorem projectOn_exact (f : CNF Nat) (vs : List Nat) (a : Nat → Bool)
    (bounded : ∀ v ∈ vs, ∀ b, rowCount f (v,b) ≤ 1) :
    (projectOn f vs).eval a = true ↔ ∃ w : Nat → Bool, (∀ v, v ∉ vs → w v = a v) ∧ f.eval w = true := by
  induction vs generalizing f a with
  | nil =>
    refine ⟨fun h => ⟨a,fun _ _ => rfl,h⟩,?_⟩
    rintro ⟨w,same,model⟩
    exact (CNF.eval_congr fun v _ => same v List.not_mem_nil).symm.trans model
  | cons v vs ih =>
    have ok := isEligible (bounded v List.mem_cons_self)
    let g := BoundedPivot.output (f,v)
    have step : drop (f,v) = g := by simp [drop,ok,g]
    change (projectOn (drop (f,v)) vs).eval a = true ↔ _
    rw [step,ih g a]
    · constructor
      · rintro ⟨x,agree,model⟩
        obtain ⟨b,valid⟩ := (BoundedPivot.output_exact (f,v) x).mp model
        refine ⟨Function.update x v b,fun u hu => ?_,valid⟩
        have different : u ≠ v := fun s => hu (s ▸ List.mem_cons_self)
        have outside : u ∉ vs := fun p => hu (List.mem_cons_of_mem _ p)
        rw [Function.update_of_ne different]
        exact agree u outside
      · rintro ⟨w,agree,model⟩
        let x := Function.update w v (a v)
        have gSat : g.eval w = true := (BoundedPivot.output_exact (f,v) w).mpr
          ⟨w v,by simpa only [Function.update_eq_self] using model⟩
        refine ⟨x,fun u hu => ?_,?_⟩
        · by_cases same : u=v
          · subst u
            exact Function.update_self _ _ _
          · exact (Function.update_of_ne same _ _).trans (agree u (by simp [same,hu]))
        · have stays : g.eval x = g.eval w := by
            apply CNF.eval_congr
            intro u hu
            have distinct : u ≠ v := by
              intro eq
              have gone := SinglePairPivot.output_eliminates (f,v) ok
              change v ∉ g.vars at gone
              exact gone (eq ▸ hu)
            exact Function.update_of_ne distinct _ _
          exact stays.trans gSat
    · intro u hu b
      exact (SinglePairPivot.output_rowCount (f,v) ok (u,b)).trans (bounded u (List.mem_cons_of_mem _ hu) b)

theorem project_exact (f : CNF Nat) (a : Nat → Bool) :
    (project f).eval a = true ↔ ∃ w : Nat → Bool, (∀ v, v ∉ frozen f → w v = a v) ∧ f.eval w = true :=
  projectOn_exact f (frozen f) a (frozen_bounds f)

theorem project_removes (f : CNF Nat) : ∀ v ∈ frozen f, v ∉ (project f).vars :=
  projectOn_removes f (frozen f) (frozen_bounds f)

theorem project_sat (f : CNF Nat) : (project f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨w,_,model⟩ := (project_exact f a).mp h
    exact ⟨w,model⟩
  · rintro ⟨w,model⟩
    exact ⟨w,(project_exact f w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

theorem doubled_fixed (f : CNF Nat) : project (f ++ f) = f ++ f := by
  have no : frozen (f ++ f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v _ hit
    have count := (Bool.and_eq_true_iff.mp hit).1
    rw [beq_iff_eq,rowCount,List.countP_append] at count
    omega
  rw [project,no]
  rfl

open Turing.MultiTapeTM ComputableInPolyTime

theorem frozen_poly : ComputableInPolyTime frozen encCNF (encList encNat) :=
  filterWithInput (CNF.computableInPolyTime_distinctVars encNat) SplitRetag.marked_poly

theorem drop_encoding (p : CNF Nat × Nat) : (encCNF (drop p)).length ≤ (encCNF p.1).length := by
  unfold drop
  split
  · exact SinglePairPivot.output_encoding p (by assumption)
  · exact le_rfl

private theorem drop_poly : ComputableInPolyTime drop (encPair encCNF encNat) encCNF :=
  SinglePairPivot.eligible_poly.ite BoundedPivot.output_poly (fst encCNF encNat)

theorem project_poly : ComputableInPolyTime project encCNF encCNF :=
  foldl_of_bounded_growth frozen_poly id' drop_poly (growth := 0) fun f v => by
    simpa only [Nat.add_zero] using drop_encoding (f,v)

end CanonicalResidual.SemanticSupport.PairComponents
