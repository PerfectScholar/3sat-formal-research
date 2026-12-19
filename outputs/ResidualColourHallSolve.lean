import ResidualColourHallPeelRun
import ResidualColourDomainPairs

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

def trim (q : State) : State :=
  (q.1,q.2.filter fun row => q.1.1.contains row.1)

theorem trim_exact (q : State) (f : Nat → Fin 3) :
    Fits (trim q) f ↔ Fits q f := by
  constructor
  · rintro ⟨proper,fit⟩
    exact ⟨proper,fun v used => (List.mem_filter.mp (fit v used)).1⟩
  · rintro ⟨proper,fit⟩
    exact ⟨proper,fun v used => List.mem_filter.mpr ⟨fit v used,List.contains_iff_mem.mpr used⟩⟩

def shrink (q : State) : State := trim (reduce q)

theorem shrink_exact (q : State) : Feasible (shrink q) ↔ Feasible q :=
  (exists_congr (trim_exact (reduce q))).trans (reduce_exact q)

def afterProbes (q : State) : Option Bool := inspect (shrink (q.1,closeProbes q))

private theorem verdict_exact {q : State} {b : Bool} (hit : inspect q = some b) :
    b = true ↔ Feasible q := by
  cases b
  · simpa only [Bool.false_eq_true,false_iff] using inspect_rejects hit
  · simpa only [iff_true_left] using inspect_accepts hit

theorem after_probes_exact {q : State} {b : Bool} (found : afterProbes q = some b) :
    b = true ↔ Feasible q :=
  (verdict_exact found).trans ((shrink_exact _).trans (exists_congr (close_probes_exact q)))

def trial (q : State) : Option Bool := afterProbes (shrink (q.1,forced q))

theorem trial_exact {q : State} {b : Bool} (found : trial q = some b) :
    b = true ↔ Feasible q :=
  (after_probes_exact found).trans ((shrink_exact _).trans (exists_congr (forced_exact q)))

def atPhase (q : State) (e : Edge) (same : Bool) : Option Bool := trial (q.1,seeded q.2 e same)

theorem phase_exact {g : Graph} {e : Edge} {same answer : Bool} (a : e.1 ∈ g.1) (b : e.2 ∈ g.1)
    (hit : atPhase (g,initialise g) e same = some answer) :
    answer = true ↔ Pinned g e same :=
  (trial_exact hit).trans (seeded_exact g a b same)

def atPair (q : State) (e : Edge) : Option Bool :=
  combine (atPhase q e true) (atPhase q e false)

private theorem combine_read (a b : Option Bool) :
    (combine a b = some true → a = some true ∨ b = some true) ∧
    (combine a b = some false → a = some false ∧ b = some false) := by
  revert a b
  decide +kernel

theorem at_pair_exact {g : Graph} {e : Edge} {b : Bool} (a₁ : e.1 ∈ g.1) (a₂ : e.2 ∈ g.1)
    (found : atPair (g,initialise g) e = some b) : b = true ↔ Colourable g 3 := by
  rw [colourable_phases a₁ a₂]
  cases b
  · obtain ⟨h,k⟩ := (combine_read _ _).2 found
    simp only [Bool.false_eq_true,false_iff,not_or]
    exact ⟨fun p => Bool.false_ne_true ((phase_exact a₁ a₂ h).mpr p),
      fun p => Bool.false_ne_true ((phase_exact a₁ a₂ k).mpr p)⟩
  · simp only [iff_true_left]
    exact ((combine_read _ _).1 found).imp (fun h => (phase_exact a₁ a₂ h).mp rfl)
      (fun h => (phase_exact a₁ a₂ h).mp rfl)

def scan (q : State) : Option Bool :=
  (TileScan.orderedCuts q.1).findSome? (atPair q)

private theorem cut_live {g : Graph} {e : Edge} (hit : e ∈ TileScan.orderedCuts g) :
    e.1 ∈ g.1 ∧ e.2 ∈ g.1 := by
  rcases List.mem_append.mp hit with forward | backward
  · have h := TwoPortProjection.Discovery.mem_pairs.mp forward
    exact ⟨h.1,h.2.1⟩
  · obtain ⟨old,listed,rfl⟩ := List.mem_map.mp backward
    have h := TwoPortProjection.Discovery.mem_pairs.mp listed
    exact ⟨h.2.1,h.1⟩

theorem scan_exact {g : Graph} {b : Bool} (hit : scan (g,initialise g) = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨e,listed,answered⟩ := List.exists_of_findSome?_eq_some hit
  have live := cut_live listed
  exact at_pair_exact live.1 live.2 answered

def peelGraph (g : Graph) : Graph := (reduce (g,initialise g)).1

private theorem full_menus (g : Graph) : Feasible (g,initialise g) ↔ Colourable g 3 :=
  exists_congr (initialise_exact g)

theorem peel_graph_exact (g : Graph) : Colourable (peelGraph g) 3 ↔ Colourable g 3 := by
  refine ⟨?_,?_⟩
  · rintro ⟨f,proper⟩
    have sub := (survivors_sublist (g,initialise g)).subset
    have remains : Fits (reduce (g,initialise g)) f := by
      refine ⟨proper,fun v used => ?_⟩
      have bound := (f v).isLt
      have live := sub used
      apply List.mem_flatMap.mpr
      refine ⟨v,live,List.mem_map_of_mem ?_⟩
      generalize (f v).val = c at *
      interval_cases c <;> decide
    exact (full_menus g).mp ((reduce_exact _).mp ⟨f,remains⟩)
  · intro old
    obtain ⟨f,fit⟩ := (reduce_exact (g,initialise g)).mpr ((full_menus g).mpr old)
    exact ⟨f,fit.1⟩

def solveCore (g : Graph) : Option Bool :=
  let q := (g,initialise g)
  (afterProbes q).orElse fun _ => scan q

theorem solve_core_exact {g : Graph} {b : Bool} (hit : solveCore g = some b) :
    b = true ↔ Colourable g 3 := by
  cases before : afterProbes (g,initialise g) with
  | none => exact scan_exact (by simpa [solveCore,before] using hit)
  | some answer =>
    have eq : answer = b := by simpa [solveCore,before] using hit
    subst answer
    exact (after_probes_exact before).trans (full_menus g)

def solveGraph (g : Graph) : Option Bool := solveCore (peelGraph g)

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := (solve_core_exact hit).trans (peel_graph_exact g)

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
