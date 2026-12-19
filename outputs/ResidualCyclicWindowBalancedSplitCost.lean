import ResidualCyclicWindowBalancedSplit


namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready)
open ClosedComponentSqueeze (components allNames components_count components_closed)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (pieces)

private theorem sum_pointwise {α : Type} {u v : α → Nat} {xs : List α}
    (small : ∀ x ∈ xs, u x ≤ v x) : (xs.map u).sum ≤ (xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.add_le_add (small x List.mem_cons_self)
      (ih fun y hy => small y (List.mem_cons_of_mem _ hy))

private theorem localVars_le {f : Formula} {bs : List Nat} (used : bs ∈ components f) :
    (localRows f bs).numVars ≤ bs.length := by
  rw [← CNF.length_distinctVars]
  apply (CNF.nodup_distinctVars _).length_le_of_subset
  intro v live
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  exact components_closed used hr hl

theorem phase_mass (f : Formula) :
    (((phase f).getD []).map CNF.numVars).sum ≤ f.numVars := by
  unfold phase
  split
  · exact Nat.zero_le _
  · let q := allNames f
    let gs := components f
    have listed {b : List Nat} (used : b ∈ gs) : b ∈ TwoTerminal.SignedIncidence.Components.catalogue q :=
      discover_mem.mp used
    have nd : gs.flatten.Nodup := List.nodup_flatten.mpr
      ⟨fun b hb => Blocks.block_unique (listed hb),
        (components_count f).1.imp_of_mem (fun h₁ h₂ separate =>
          List.disjoint_left.mpr (fun _ ha hb =>
            separate (Blocks.overlap_equal (catalogue_ready q) (listed h₁) (listed h₂) ha hb)))⟩
    have sub : gs.flatten ⊆ f.distinctVars := by
      intro v hv
      obtain ⟨b,hb,inB⟩ := List.mem_flatten.mp hv
      exact (List.mem_filter.mp (Blocks.block_scope (listed hb) inB)).1
    have bound := nd.length_le_of_subset sub
    rw [List.length_flatten,CNF.length_distinctVars] at bound
    simpa only [Option.getD_some,pieces,List.map_map,Function.comp_def] using
      (sum_pointwise (fun bs hb => localVars_le (f := f) hb)).trans bound

theorem phase_positive {f g : Formula} (used : g ∈ (phase f).getD []) : 0 < g.numVars := by
  unfold phase at used
  split at used
  · exact (List.not_mem_nil used).elim
  · obtain ⟨piece,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp hp
    let q := allNames f
    have catalog : bs ∈ TwoTerminal.SignedIncidence.Components.catalogue q := discover_mem.mp hb
    obtain ⟨v,live,seed⟩ := Blocks.block_cases catalog
    have has : v ∈ bs := seed ▸ TwoTerminal.SignedIncidence.Components.seed_hit live
    have original : v ∈ f.distinctVars := (List.mem_filter.mp live).1
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp original)
    have inside := mem_local.mpr ⟨hr,(v,bit),hl,has⟩
    have here := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,inside,bit,hl⟩)
    rw [← CNF.length_distinctVars]
    exact List.length_pos_of_mem here

private theorem sum_squares_le {fs : List Formula} {cap : Nat}
    (small : ∀ g ∈ fs, g.numVars ≤ cap) :
    (fs.map fun g => g.numVars^2).sum ≤ cap * (fs.map CNF.numVars).sum := by
  induction fs with
  | nil => simp
  | cons g tail ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    apply Nat.add_le_add
    · rw [pow_two]
      exact Nat.mul_le_mul_right _ (small g List.mem_cons_self)
    · exact ih (fun f hf => small f (List.mem_cons_of_mem _ hf))

theorem balanced_budget {f : Formula} {p : Plan} (found : locate f = some p) :
    (∀ g ∈ children p, 0 < g.numVars ∧ g.numVars < f.numVars) ∧
      1 + ((children p).map fun g => g.numVars^2).sum ≤ f.numVars^2 := by
  obtain ⟨⟨v,live,rfl⟩,small⟩ := locate_spec found
  have root : 0 < f.numVars := by
    rw [← CNF.length_distinctVars]
    exact List.length_pos_of_mem live
  have after (b : Bool) : ((f.restrict v b).numVars) ≤ f.numVars-1 :=
    Nat.le_sub_one_of_lt (CNF.numVars_restrict_lt (CNF.mem_distinctVars.mp live))
  have weight : ((children (atPivot f v)).map CNF.numVars).sum ≤ 2 * (f.numVars-1) := by
    rw [children,atPivot,List.map_append,List.sum_append,Nat.two_mul]
    exact Nat.add_le_add ((phase_mass _).trans (after false)) ((phase_mass _).trans (after true))
  refine ⟨?_,?_⟩
  · intro g hg
    refine ⟨?_,(small g hg).trans_lt (Nat.div_lt_self root (by decide))⟩
    rcases List.mem_append.mp hg with hit | hit
    · exact phase_positive hit
    · exact phase_positive hit
  · have halved : f.numVars / 2 * 2 ≤ f.numVars := by omega
    have opt := (sum_squares_le small).trans (Nat.mul_le_mul_left _ weight)
    rw [← Nat.mul_assoc] at opt
    have sq : ((children (atPivot f v)).map fun g => g.numVars^2).sum ≤ f.numVars * (f.numVars-1) :=
      opt.trans (Nat.mul_le_mul_right _ halved)
    calc
      1 + ((children (atPivot f v)).map fun g => g.numVars^2).sum ≤
          f.numVars * (f.numVars-1) + f.numVars := by omega
      _ = f.numVars^2 := by
        have back : (f.numVars-1).succ = f.numVars := by omega
        rw [← Nat.mul_succ,back,pow_two]

/-- Count every child call in both phases, including calls whose answer could be omitted by short circuiting. -/
def visits (d : Nat) : Nat → Formula → Nat
  | 0, _ => 1
  | k+1, f =>
    match step d f with
    | .inl _ => 1
    | .inr p => 1 + ((children p).map (visits d k)).sum

theorem visits_le (d k : Nat) (f : Formula) : visits d k f ≤ max 1 (f.numVars^2) := by
  induction k generalizing f with
  | zero => exact le_max_left ..
  | succ k ih =>
    cases task : step d f with
    | inl _ => simpa only [visits,task] using (le_max_left 1 (f.numVars^2))
    | inr p =>
      obtain ⟨positive,budget⟩ := balanced_budget (step_children task)
      have count : ((children p).map (visits d k)).sum ≤ ((children p).map fun g => g.numVars^2).sum :=
        sum_pointwise (fun g hg => (ih g).trans_eq (max_eq_right (Nat.one_le_pow _ _ (positive g hg).1)))
      simpa only [visits,task] using (Nat.add_le_add_left count 1).trans (budget.trans (le_max_right ..))

theorem solve_visits_le (d : Nat) (f : Formula) :
    1 + ((((phase f).getD []).map (visits d (f.numVars + 1))).sum) ≤ 1 + f.numVars^2 := by
  apply Nat.add_le_add_left
  have up : ((((phase f).getD []).map (visits d (f.numVars + 1))).sum) ≤
      (((phase f).getD []).map fun g => g.numVars^2).sum :=
    sum_pointwise (fun g hg => (visits_le d (f.numVars+1) g).trans_eq
      (max_eq_right (Nat.one_le_pow _ _ (phase_positive hg))))
  have each {g : Formula} (used : g ∈ (phase f).getD []) : g.numVars ≤ f.numVars := by
    have present := List.mem_map_of_mem (f := CNF.numVars) used
    exact (List.le_sum_of_mem present).trans (phase_mass f)
  exact up.trans ((sum_squares_le (fun _ => each)).trans
    ((Nat.mul_le_mul_left _ (phase_mass f)).trans_eq (pow_two _).symm))

theorem phase_bits_le {f g : Formula} (used : g ∈ (phase f).getD []) :
    (encCNF g).length ≤ (encCNF f).length := by
  unfold phase at used
  split at used
  · exact (List.not_mem_nil used).elim
  · obtain ⟨piece,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hp
    exact length_encList_sublist _ List.filter_sublist

theorem child_bits_le {f g : Formula} {p : Plan} (found : locate f = some p)
    (used : g ∈ children p) : (encCNF g).length ≤ (encCNF f).length := by
  obtain ⟨⟨v,_,rfl⟩,_⟩ := locate_spec found
  have shrinks (b : Bool) : (encCNF (f.restrict v b)).length ≤ (encCNF f).length :=
    (length_encList_map_le _ _ fun _ _ =>
      length_encList_sublist _ List.filter_sublist).trans
      (length_encList_sublist _ List.filter_sublist)
  rcases List.mem_append.mp used with left | right
  · exact (phase_bits_le left).trans (shrinks false)
  · exact (phase_bits_le right).trans (shrinks true)

private theorem phaseAnswer_congr {p : Phase} {l r : Formula → Option Bool}
    (same : ∀ g ∈ p.getD [], l g = r g) : phaseAnswer l p = phaseAnswer r p := by
  cases p with
  | none => rfl
  | some fs => exact congrArg CanonicalResidual.ProjectionWidth.HullSplit.meet (List.map_congr_left same)

theorem run_stable_after_vars (d k : Nat) (f : Formula) (enough : f.numVars < k) :
    run d k f = run d (k+1) f := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    cases task : step d f with
    | inl _ => simp only [run,task]
    | inr p =>
      have smaller := (balanced_budget (step_children task)).1
      have next (g : Formula) (hg : g ∈ children p) : run d k g = run d (k+1) g := by
        apply ih
        have decreases := (smaller g hg).2
        omega
      have l := phaseAnswer_congr (p := p.1) (fun g hg => next g (List.mem_append_left _ hg))
      have r := phaseAnswer_congr (p := p.2) (fun g hg => next g (List.mem_append_right _ hg))
      simp only [run,task,l,r]

#print axioms child_bits_le
#print axioms run_stable_after_vars
#print axioms phase_mass
#print axioms balanced_budget
#print axioms solve_visits_le

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit
