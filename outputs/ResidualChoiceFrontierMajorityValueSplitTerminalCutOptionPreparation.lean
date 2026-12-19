import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedEquality
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsScheduleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options

open SignedSharing (Form Triple Source rowHolds)
open Merge (Edges)

abbrev Link := Nat × Nat
abbrev Clause := Link × Link
abbrev Clauses := List Clause

def Agree (a : Nat → Bool) (e : Link) : Prop := a e.1 = a e.2

def Holds (a : Nat → Bool) (cs : Clauses) : Prop :=
  ∀ p ∈ cs, Agree a p.1 ∨ Agree a p.2

/-- Rows already true from repetition or from opposite side pins. -/
def alreadyTrue (pins : Ports.Ends) (r : Triple) : Bool :=
  Ports.Closure.tautology r || edge r.2.1 r.2.2 == edge pins.1 pins.2

def options (pins : Ports.Ends) (r : Triple) : Clause :=
  let a := edge r.1 r.2.1
  let b := edge r.1 r.2.2
  let denied := edge pins.1 pins.2
  if a == denied then (b,b) else if b == denied then (a,a) else (a,b)

def obligations (q : Query) : Clauses :=
  (q.1.filter fun r => !alreadyTrue q.2 r).map (options q.2)

private theorem different_pins {a : Nat → Bool} {p : Ports.Ends}
    (hi : a p.1 = true) (lo : a p.2 = false) : ¬ Agree a (edge p.1 p.2) := by
  intro same
  exact Bool.noConfusion (hi.symm.trans (((edge_equal _ _ a).mp same).trans lo))

theorem alreadyTrue_sound {a : Nat → Bool} {p : Ports.Ends} (hi : a p.1 = true) (lo : a p.2 = false)
    {r : Triple} (hit : alreadyTrue p r = true) : rowHolds r a := by
  rw [alreadyTrue,Bool.or_eq_true] at hit
  rcases hit with taut | oppositePorts
  · have repeats : r.1 = r.2.1 ∨ r.1 = r.2.2 := by
      simpa only [Ports.Closure.tautology,Bool.or_eq_true,beq_iff_eq] using taut
    exact repeats.imp (congrArg a) (congrArg a)
  · have diff : a r.2.1 ≠ a r.2.2 := by
      intro same
      have onEdge := (edge_equal _ _ a).mpr same
      rw [beq_iff_eq.mp oppositePorts] at onEdge
      exact different_pins hi lo onEdge
    change a r.1 = a r.2.1 ∨ a r.1 = a r.2.2
    cases x : a r.1 <;> cases y : a r.2.1 <;> cases z : a r.2.2 <;> simp_all

theorem options_exact {a : Nat → Bool} {p : Ports.Ends} (hi : a p.1 = true) (lo : a p.2 = false)
    (r : Triple) : rowHolds r a ↔ Agree a (options p r).1 ∨ Agree a (options p r).2 := by
  have original : rowHolds r a ↔ Agree a (edge r.1 r.2.1) ∨ Agree a (edge r.1 r.2.2) :=
    or_congr (edge_equal _ _ a).symm (edge_equal _ _ a).symm
  rw [original]
  have denied := different_pins hi lo
  by_cases first : edge r.1 r.2.1 = edge p.1 p.2
  · simp [options,first,denied]
  · by_cases second : edge r.1 r.2.2 = edge p.1 p.2
    · simp [options,first,second,denied]
    · simp [options,first,second]

theorem obligations_exact {q : Query} {a : Nat → Bool} (hi : a q.2.1 = true) (lo : a q.2.2 = false) :
    Source q.1 a ↔ Holds a (obligations q) := by
  constructor
  · intro works p used
    obtain ⟨r,eligible,rfl⟩ := List.mem_map.mp used
    exact (options_exact hi lo r).mp (works r (List.mem_filter.mp eligible).1)
  · intro works r hr
    cases tick : alreadyTrue q.2 r
    · apply (options_exact hi lo r).mpr
      exact works _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,by simp [tick]⟩))
    · exact alreadyTrue_sound hi lo tick

def mandatory (cs : Clauses) : Edges := ((cs.filter fun c => c.1 == c.2).map Prod.fst).dedup

def residual (cs : Clauses) (forced : Edges) : Clauses :=
  cs.filter fun c => !(forced.contains c.1 || forced.contains c.2)

def prepare (q : Query) : Edges × Clauses :=
  let cs := obligations q
  let forced := mandatory cs
  (forced,residual cs forced)

theorem residual_exact (cs : Clauses) (a : Nat → Bool) :
    Holds a cs ↔ Anchors.Respect (mandatory cs) a ∧ Holds a (residual cs (mandatory cs)) := by
  constructor
  · intro works
    refine ⟨?_,fun c hc => works c (List.mem_filter.mp hc).1⟩
    intro e used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨listed,same⟩ := List.mem_filter.mp hc
    have known := works c listed
    rw [← beq_iff_eq.mp same] at known
    exact known.elim id id
  · rintro ⟨known,smaller⟩ c hc
    by_cases first : c.1 ∈ mandatory cs
    · exact .inl (known c.1 first)
    · by_cases second : c.2 ∈ mandatory cs
      · exact .inr (known c.2 second)
      · exact smaller c (List.mem_filter.mpr ⟨hc,by simp [first,second]⟩)

theorem preparation_exact {q : Query} {a : Nat → Bool} (hi : a q.2.1 = true) (lo : a q.2.2 = false) :
    Source q.1 a ↔ Anchors.Respect (prepare q).1 a ∧ Holds a (prepare q).2 :=
  (obligations_exact hi lo).trans (residual_exact _ _)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
