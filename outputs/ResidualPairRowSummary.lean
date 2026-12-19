import ResidualPairPrefixRefute

/-! Recognize a one-clause pair projection from its four phase banks. -/
namespace CanonicalResidual.PairRowSummary

open Cslib.Logic.PL
open PairProjection (Input localRows phase localProjection outsideRows touches)
open PairPrefixRefute (closes safeAgainst)

def impliesRow (d : Nat) (p : Input) (r : Clause Nat) : Bool :=
  (JointPivot.pool p).all fun g => closes d g r

def routes (p : Input) (l : Literal Nat) : Bool :=
  (JointPivot.pool p).any fun g => g.all (CoveredPivot.coveredPair [[l]])

def certifies (d : Nat) (p : Input) (r : Clause Nat) : Bool :=
  !touches p.2 r && (impliesRow d p r && r.all (routes p))

theorem matches_parts {d : Nat} {p : Input} {r : Clause Nat} :
    certifies d p r = true ↔ touches p.2 r = false ∧
      impliesRow d p r = true ∧ ∀ l ∈ r, routes p l = true := by
  simp [certifies,Bool.and_eq_true,List.all_eq_true]

theorem phase_mem_pool (p : Input) (x y : Bool) : phase p x y ∈ JointPivot.pool p := by
  cases x <;> cases y <;> simp [JointPivot.pool]

theorem implies_projection {d : Nat} {p : Input} {r : Clause Nat} (h : impliesRow d p r = true)
    {a : Nat → Bool} (valid : (localProjection p).eval a = true) : r.eval a = true := by
  obtain ⟨x,y,yes⟩ := (PairProjection.localProjection_eval p a).mp valid
  exact PairPrefixRefute.closes_sound (List.all_eq_true.mp h _ (phase_mem_pool p x y)) yes

theorem implies_original {d : Nat} {p : Input} {r : Clause Nat} (h : impliesRow d p r = true)
    {a : Nat → Bool} (valid : p.1.eval a = true) : r.eval a = true := by
  have projected := (PairProjection.project_exact p a).mpr ⟨a,fun _ _ _ => rfl,valid⟩
  rw [PairProjection.project,CNF.eval_append] at projected
  exact implies_projection h (Bool.and_eq_true_iff.mp projected).2

private theorem taut_superset {r s : Clause Nat} (sub : r ⊆ s)
    (h : Tautological r.toFinset) : Tautological s.toFinset := by
  have all := (SilentPivot.tautology_iff_eval r).mp ((SilentPivot.taut_iff r).mpr h)
  apply (SilentPivot.taut_iff s).mp
  apply (SilentPivot.tautology_iff_eval s).mpr
  intro a
  obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp (all a)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub used,yes⟩

private theorem route_covers {p : Input} {r₀ r₁ r₂ r₃ : Clause Nat}
    (h₀ : r₀ ∈ phase p false false) (h₁ : r₁ ∈ phase p false true)
    (h₂ : r₂ ∈ phase p true false) (h₃ : r₃ ∈ phase p true true)
    {l : Literal Nat} (found : routes p l = true) :
    Tautological (r₀ ++ r₁ ++ r₂ ++ r₃).toFinset ∨ l ∈ r₀ ++ r₁ ++ r₂ ++ r₃ := by
  obtain ⟨g,bank,test⟩ := List.any_eq_true.mp found
  have force {c : Clause Nat} (hc : c ∈ g) (sub : c ⊆ r₀ ++ r₁ ++ r₂ ++ r₃) :
      Tautological (r₀ ++ r₁ ++ r₂ ++ r₃).toFinset ∨ l ∈ r₀ ++ r₁ ++ r₂ ++ r₃ := by
    rcases CoveredPivot.pair_exact.mp (List.all_eq_true.mp test c hc) with taut | ⟨unit,used,bound⟩
    · exact .inl (taut_superset sub taut)
    · have same : unit = [l] := by simpa using used
      subst unit
      exact .inr (sub (bound (by simp)))
  simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at bank
  rcases bank with rfl | rfl | rfl | rfl
  · exact force h₀ (fun _ hl => by simp [hl])
  · exact force h₁ (fun _ hl => by simp [hl])
  · exact force h₂ (fun _ hl => by simp [hl])
  · exact force h₃ (fun _ hl => by simp [hl])

theorem routes_certify (d : Nat) {p : Input} {base : CNF Nat} {r : Clause Nat}
    (present : r ∈ base) (usable : ∀ l ∈ r,routes p l = true) :
    safeAgainst d base p = true := by
  apply (PairPrefixRefute.against_iff_four d base p).mpr
  intro r₀ h₀ r₁ h₁ r₂ h₂ r₃ h₃
  apply Bool.or_eq_true_iff.mpr
  apply Or.inl
  apply CoveredPivot.pair_exact.mpr
  by_cases taut : Tautological (r₀ ++ r₁ ++ r₂ ++ r₃).toFinset
  · exact .inl taut
  · refine .inr ⟨r,present,?_⟩
    intro l used
    exact (route_covers h₀ h₁ h₂ h₃ (usable l used)).resolve_left taut

theorem routes_projection {p : Input} {r : Clause Nat} (usable : ∀ l ∈ r,routes p l = true)
    {a : Nat → Bool} (valid : r.eval a = true) : (localProjection p).eval a = true := by
  obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp valid
  obtain ⟨g,bank,test⟩ := List.any_eq_true.mp (usable l used)
  have unit : CNF.eval a [[l]] = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c h => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      subst c
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,by simp,yes⟩
  have good : g.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c h => PairCoveredErase.covered_by_sound (List.all_eq_true.mp test c h) unit
  exact (JointPivot.pool_eval p a).mp ⟨g,bank,good⟩

theorem matches_exact {d : Nat} {p : Input} {r : Clause Nat} (ready : certifies d p r = true)
    (a : Nat → Bool) : (localProjection p).eval a = true ↔ r.eval a = true := by
  obtain ⟨_,entails,usable⟩ := matches_parts.mp ready
  exact ⟨implies_projection entails,routes_projection usable⟩

theorem phase_append_clear {f : CNF Nat} {p : Nat × Nat} {r : Clause Nat} (clear : touches p r = false)
    (x y : Bool) : phase (f++[r],p) x y = phase (f,p) x y := by
  have same : localRows (f++[r],p) = localRows (f,p) := by
    simp [localRows,List.filter_append,clear]
  simp only [phase,same]

theorem routes_append_clear {f : CNF Nat} {p : Nat × Nat} {r : Clause Nat} (clear : touches p r = false)
    (l : Literal Nat) : routes (f++[r],p) l = routes (f,p) l := by
  simp only [routes,JointPivot.pool,phase_append_clear clear]

end CanonicalResidual.PairRowSummary
