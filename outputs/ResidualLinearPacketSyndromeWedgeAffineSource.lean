import ResidualLinearPacketSyndromeWedgeSourceSeedsNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 12500

abbrev State := XORSAT.System × Query

def active (s : State) : XORSAT.System := Contraction.equations s.2.1 ++ s.1

def Fulfills (s : State) (a : Potential) : Prop :=
  (active s).Holds a ∧ ∀ w ∈ s.2.2, wedgeHolds w a

def xy (w : Wedge) : Edge := (w.1,w.2.1)
def xz (w : Wedge) : Edge := (w.1,w.2.2)
def yz (w : Wedge) : Edge := (w.2.1,w.2.2)

def trial (sys : XORSAT.System) (w : Wedge) (b c : Bool) : Bool :=
  XORSAT.solve (Contraction.equation (xy w,b) :: Contraction.equation (xz w,c) :: sys)

theorem trial_exact (sys : XORSAT.System) (w : Wedge) (b c : Bool) :
    trial sys w b c = true ↔
      ∃ a : Potential, edgeBit a (xy w) = b ∧ edgeBit a (xz w) = c ∧ sys.Holds a := by
  rw [trial,XORSAT.solve_eq_true_iff]
  apply exists_congr
  intro a
  simp only [AffineSystem.Holds,List.forall_mem_cons,Contraction.equation,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,edgeBit]

def inspectOne (p : XORSAT.System × Wedge) : Option Board :=
  if !(trial p.1 p.2 false false) then some []
  else if SourceSeeds.tests p.1 (xy p.2) then some [(xz p.2,true)]
  else if SourceSeeds.tests p.1 (xz p.2) then some [(xy p.2,true)]
  else if SourceSeeds.tests p.1 (yz p.2) then some [(xy p.2,true)]
  else none

theorem inspectOne_shape {sys : XORSAT.System} {w : Wedge} {out : Board}
    (h : inspectOne (sys,w) = some out) :
    out = [] ∨ out = [(xy w,true)] ∨ out = [(xz w,true)] := by
  unfold inspectOne at h
  split at h <;> try (simp_all; done)
  split at h <;> try (simp_all; done)
  split at h <;> simp_all

theorem inspectOne_exact {sys : XORSAT.System} {w : Wedge} {out : Board}
    (h : inspectOne (sys,w) = some out) {a : Potential} (base : sys.Holds a) :
    (∀ e ∈ out, edgeBit a e.1 = e.2) ↔ wedgeHolds w a := by
  unfold inspectOne at h
  split at h
  · rename_i noDiagonal
    have excluded : trial sys w false false ≠ true := by simpa using noDiagonal
    cases h
    simp only [List.not_mem_nil,false_implies,implies_true,true_iff]
    unfold wedgeHolds
    by_cases first : edgeBit a (xy w) = true
    · exact Or.inl first
    · by_cases second : edgeBit a (xz w) = true
      · exact Or.inr second
      · exact False.elim (excluded ((trial_exact _ _ _ _).mpr
          ⟨a,Bool.eq_false_iff.mpr first,Bool.eq_false_iff.mpr second,base⟩))
  · split at h
    · rename_i collision
      have first := (SourceSeeds.tests_exact _ _).mp collision a base
      cases h
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      change edgeBit a (xz w) = true ↔ edgeBit a (xy w) = true ∨ edgeBit a (xz w) = true
      simp [first]
    · split at h
      · rename_i collision
        have second := (SourceSeeds.tests_exact _ _).mp collision a base
        cases h
        simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
        change edgeBit a (xy w) = true ↔ edgeBit a (xy w) = true ∨ edgeBit a (xz w) = true
        simp [second]
      · split at h
        · rename_i collision
          have equal := (SourceSeeds.tests_exact _ _).mp collision a base
          have same : a w.2.1 = a w.2.2 := by
            change (a w.2.1 ^^ a w.2.2) = false at equal
            cases h₁ : a w.2.1 <;> cases h₂ : a w.2.2 <;> simp_all
          cases h
          simp [wedgeHolds,xy,edgeBit,same]
        · simp at h

def inspected (s : State) : Feedback.Inspected :=
  s.2.2.map (fun w => (w,inspectOne (active s,w)))

theorem inspected_mem {s : State} {w : Wedge} {out : Option Board} :
    (w,out) ∈ inspected s ↔ w ∈ s.2.2 ∧ inspectOne (active s,w) = out := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,found⟩ := Prod.mk.inj e
    exact ⟨hv,found⟩
  · rintro ⟨hw,rfl⟩
    exact List.mem_map_of_mem hw

def step (s : State) : State :=
  let rs := inspected s
  (s.1,s.2.1 ++ Feedback.gather rs,Feedback.keep rs)

theorem keep_filter (s : State) :
    (step s).2.2 = s.2.2.filter (fun w => (inspectOne (active s,w)).isNone) := by
  simp only [step,Feedback.keep,inspected,List.filter_map,List.map_map,Function.comp_def,List.map_id']

private theorem step_active (s : State) (a : Potential) :
    (active (step s)).Holds a ↔ (active s).Holds a ∧
      ∀ e ∈ Feedback.gather (inspected s), edgeBit a e.1 = e.2 := by
  simp only [active,step,Contraction.equations,List.map_append,AffineSystem.Holds,
    List.forall_mem_append]
  constructor
  · rintro ⟨⟨old,new⟩,base⟩
    exact ⟨⟨old,base⟩,(Contraction.pins_hold _ _).mp new⟩
  · rintro ⟨⟨old,base⟩,new⟩
    exact ⟨⟨old,(Contraction.pins_hold _ _).mpr new⟩,base⟩

theorem step_exact (s : State) (a : Potential) : Fulfills (step s) a ↔ Fulfills s a := by
  unfold Fulfills
  rw [step_active,keep_filter]
  constructor
  · rintro ⟨⟨base,added⟩,pending⟩
    refine ⟨base,fun w hw => ?_⟩
    cases found : inspectOne (active s,w) with
    | none => exact pending w (List.mem_filter.mpr ⟨hw,by simp [found]⟩)
    | some out =>
      apply (inspectOne_exact found base).mp
      intro e he
      exact added e (List.mem_flatMap.mpr
        ⟨(w,some out),inspected_mem.mpr ⟨hw,found⟩,by simpa using he⟩)
  · rintro ⟨base,all⟩
    refine ⟨⟨base,?_⟩,fun w hw => all w (List.mem_filter.mp hw).1⟩
    intro e he
    obtain ⟨⟨w,out⟩,hw,used⟩ := List.mem_flatMap.mp he
    have desc := inspected_mem.mp hw
    cases out with
    | none => simp at used
    | some replacement =>
      exact (inspectOne_exact desc.2 base).mpr (all w desc.1) e (by simpa using used)

theorem step_fixed_iff (s : State) :
    step s = s ↔ ∀ w ∈ s.2.2, inspectOne (active s,w) = none := by
  constructor
  · intro eq w hw
    have same := congrArg (fun t : State => t.2.2.length) eq
    change (step s).2.2.length = s.2.2.length at same
    rw [keep_filter,List.length_filter_eq_length_iff] at same
    exact Option.isNone_iff_eq_none.mp (same w hw)
  · intro all
    have noAdded : Feedback.gather (inspected s) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      rintro ⟨w,out⟩ hw
      have read := inspected_mem.mp hw
      rw [all w read.1] at read
      cases read.2
      rfl
    have kept : (step s).2.2 = s.2.2 := by
      rw [keep_filter]
      exact List.filter_eq_self.mpr (fun w hw => by simp [all w hw])
    exact Prod.ext rfl (Prod.ext (by simp only [step,noAdded,List.append_nil]) kept)

theorem step_sublist (s : State) : (step s).2.2.Sublist s.2.2 := by
  rw [keep_filter]
  exact List.filter_sublist

theorem step_decreases {s : State} (live : step s ≠ s) : (step s).2.2.length < s.2.2.length := by
  apply Nat.lt_of_le_of_ne (step_sublist s).length_le
  intro same
  rw [keep_filter,List.length_filter_eq_length_iff] at same
  exact live ((step_fixed_iff s).mpr (fun w hw => Option.isNone_iff_eq_none.mp (same w hw)))

def close (s : State) : State := (step^[s.2.2.length]) s

theorem fixed_after (s : State) (n : Nat) (bound : s.2.2.length ≤ n) :
    step ((step^[n]) s) = (step^[n]) s := by
  induction n generalizing s with
  | zero =>
    apply (step_fixed_iff _).mpr
    have empty : s.2.2 = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty]
  | succ n ih =>
    by_cases stable : step s = s
    · have held (m : Nat) : (step^[m]) s = s := by
        induction m with
        | zero => rfl
        | succ k hk => rw [Function.iterate_succ_apply',hk,stable]
      rw [held,stable]
    · rw [Function.iterate_succ_apply]
      have drops := step_decreases stable
      exact ih (step s) (by omega)

theorem close_fixed (s : State) : step (close s) = close s := fixed_after s _ le_rfl

theorem close_exact (s : State) (a : Potential) : Fulfills (close s) a ↔ Fulfills s a := by
  have all (n : Nat) : Fulfills ((step^[n]) s) a ↔ Fulfills s a := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact all _

def decideClosed (s : State) : Option Bool :=
  if XORSAT.solve (active s) then
    if s.2.2.isEmpty then some true else none
  else some false

def solve (s : State) : Option Bool := decideClosed (close s)

theorem decideClosed_exact {s : State} {b : Bool} (hit : decideClosed s = some b) :
    b = true ↔ ∃ a, Fulfills s a := by
  unfold decideClosed at hit
  split at hit
  · rename_i yes
    split at hit
    · rename_i empty
      cases hit
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp yes
      have ws : s.2.2 = [] := List.isEmpty_iff.mp empty
      exact ⟨fun _ => ⟨a,ha,by simp [ws]⟩,fun _ => rfl⟩
    · simp at hit
  · rename_i notSat
    cases hit
    exact ⟨fun impossible => Bool.noConfusion impossible,
      fun ⟨a,ha⟩ => False.elim (notSat ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha.1⟩))⟩

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ ∃ a, Fulfills s a :=
  (decideClosed_exact hit).trans (exists_congr (close_exact s))

def readClause (c : Clause Nat) : Wedge :=
  ((c.getD 0 (0,false)).1,(c.getD 1 (0,false)).1,(c.getD 2 (0,false)).1)

def parityRow (w : Wedge) : Eqn := ⟨[w.1,w.2.1,w.2.2],true⟩

def fromPositive (p : CNF Nat) : State :=
  let wedges := p.map readClause
  (wedges.map parityRow,[],wedges)

theorem positive_clause_factor {c : Clause Nat} (width : c.length = 3)
    (signs : ∀ l ∈ c, l.2 = true) (a : Potential) :
    c.evalOne a = true ↔ (parityRow (readClause c)).Holds a ∧ wedgeHolds (readClause c) a := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  have hx := signs x (by simp)
  have hy := signs y (by simp)
  have hz := signs z (by simp)
  rw [CNF.ExactOneGadget.evalOne_triple_iff]
  simp only [Literal.eval,hx,hy,hz,beq_true,readClause,parityRow,AffineEquation.Holds,
    wedgeHolds,edgeBit,List.getD_cons_zero,List.getD_cons_succ,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  cases a x.1 <;> cases a y.1 <;> cases a z.1 <;> decide

theorem fromPositive_exact {p : CNF Nat} (shape : PositiveOneInExactThreeSAT.syntaxCheck p = true)
    (a : Potential) : Fulfills (fromPositive p) a ↔ p.evalOne a = true := by
  obtain ⟨width,sign⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp shape
  have localRow (c : Clause Nat) (hc : c ∈ p) :=
    positive_clause_factor (width c hc).1 ((OneSAT.positiveCheck_iff _).mp sign c hc) a
  simp only [Fulfills,fromPositive,active,Contraction.equations,List.map_nil,List.nil_append,
    AffineSystem.Holds,List.forall_mem_map,CNF.evalOne_eq_true_iff]
  exact ⟨fun both c hc => (localRow c hc).mpr ⟨both.1 c hc,both.2 c hc⟩,
    fun every => ⟨fun c hc => ((localRow c hc).mp (every c hc)).1,
      fun c hc => ((localRow c hc).mp (every c hc)).2⟩⟩

def solveCNF (f : CNF Nat) : Option Bool := solve (fromPositive (SourceSeeds.intermediate f))

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveCNF at hit
  exact (solve_exact hit).trans ((exists_congr (fromPositive_exact (SourceSeeds.input_ready f))).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource
