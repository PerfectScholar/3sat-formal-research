import ResidualColourNeighbourhoodBoundaryNAEAffineGuideNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 21600
set_option maxHeartbeats 3900000

abbrev Eqn := AffineEquation Nat
abbrev System := XORSAT.System
abbrev Assignment := Nat → Bool

def withoutEq (es : System) (d : Eqn) : System := es.filter (fun e => e != d)

def phase (d : Eqn) (a : Assignment) : Bool := (d.vars.map a).sum == d.rhs

theorem phase_exact (d : Eqn) (a : Assignment) : phase d a = true ↔ d.Holds a := by
  simp [phase,AffineEquation.Holds]

private theorem sum_add_three (ns : List Nat) (a b c : Assignment) :
    (ns.map (a+b+c)).sum = (ns.map a).sum + (ns.map b).sum + (ns.map c).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    abel

theorem phase_add_three (d : Eqn) (a b c : Assignment) :
    phase d (a+b+c) = phase d a + phase d b + phase d c := by
  unfold phase
  rw [sum_add_three]
  generalize (d.vars.map a).sum = p
  generalize (d.vars.map b).sum = q
  generalize (d.vars.map c).sum = t
  cases d.rhs <;> cases p <;> cases q <;> cases t <;> decide

theorem phase_cancel {d : Eqn} {a b c : Assignment} (same : phase d b = phase d c) :
    phase d (a+b+c) = phase d a := by
  rw [phase_add_three,same]
  cases phase d a <;> cases phase d c <;> decide

theorem append_holds (s es : System) (a : Assignment) :
    (es ++ s : System).Holds a ↔ es.Holds a ∧ s.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

theorem cons_holds (s : System) (d : Eqn) (a : Assignment) :
    AffineSystem.Holds (d :: s) a ↔ d.Holds a ∧ s.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons]

theorem mem_withoutEq {es : System} {d e : Eqn} :
    e ∈ withoutEq es d ↔ e ∈ es ∧ e ≠ d := by
  simp only [withoutEq,List.mem_filter,bne_iff_ne]

theorem withoutEq_shorter {es : System} {d : Eqn} (used : d ∈ es) :
    (withoutEq es d).length < es.length := by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨d,used,by simp⟩

private theorem correcting_clause {e : Eqn} {x g w : Assignment}
    (off : ¬ e.Holds x) (yes : e.Holds g) (wrong : ¬ e.Holds w) :
    e.Holds (x+g+w) := by
  have ph₀ := Bool.eq_false_of_not_eq_true (fun h => off ((phase_exact ..).mp h))
  have ph₁ := (phase_exact ..).mpr yes
  have ph₂ := Bool.eq_false_of_not_eq_true (fun h => wrong ((phase_exact ..).mp h))
  apply (phase_exact ..).mp
  rw [phase_add_three,ph₀,ph₁,ph₂]
  rfl

/-- If a new affine equation follows only after adding the extra equations, it
    can replace at least one of them while preserving the entire affine slice. -/
theorem forced_exchange (base es : System) (d : Eqn)
    (live : XORSAT.Satisfiable (es ++ base)) (forced : ∀ a, base.Holds a → es.Holds a → d.Holds a)
    (missed : ∃ a, base.Holds a ∧ ¬ d.Holds a) :
    ∃ e ∈ es, ∀ a, base.Holds a → (es.Holds a ↔ d.Holds a ∧ (withoutEq es e).Holds a) := by
  classical
  obtain ⟨g,valid⟩ := live
  obtain ⟨allG,baseG⟩ := (append_holds ..).mp valid
  have dG := forced g baseG allG
  by_contra noExchange
  have counter (e : Eqn) (seen : e ∈ es) :
      ∃ w, base.Holds w ∧ d.Holds w ∧ (withoutEq es e).Holds w ∧ ¬ e.Holds w := by
    by_contra! no
    apply noExchange
    refine ⟨e,seen,fun x baseX => ⟨fun allX => ⟨forced x baseX allX,?_⟩,?_⟩⟩
    · exact fun q hq => allX q (mem_withoutEq.mp hq).1
    · rintro ⟨pinX,others⟩ q used
      by_cases same : q = e
      · subst q
        exact no x baseX pinX others
      · exact others q (mem_withoutEq.mpr ⟨used,same⟩)
  have repair (todo : System) (source : todo ⊆ es) (x : Assignment)
      (baseX : base.Holds x) (offX : ¬ d.Holds x) :
      ∃ z, base.Holds z ∧ ¬ d.Holds z ∧ todo.Holds z ∧
        ∀ q ∈ es, q.Holds x → q.Holds z := by
    induction todo with
    | nil => exact ⟨x,baseX,offX,by simp [AffineSystem.Holds],fun _ _ hx => hx⟩
    | cons e todo ih =>
      obtain ⟨z,baseZ,offZ,done,preserve⟩ := ih (fun _ seen => source (List.mem_cons_of_mem _ seen))
      by_cases yes : e.Holds z
      · exact ⟨z,baseZ,offZ,(cons_holds ..).mpr ⟨yes,done⟩,preserve⟩
      · obtain ⟨w,baseW,dW,others,negW⟩ := counter e (source List.mem_cons_self)
        let next := z+g+w
        have baseNext : base.Holds next :=
          (isPolymorphism_parity_iff.mp base.isPolymorphism_parity) _ baseZ _ baseG _ baseW
        have offNext : ¬ d.Holds next := by
          intro hd
          have same := ((phase_exact ..).mpr dG).trans ((phase_exact ..).mpr dW).symm
          exact offZ ((phase_exact ..).mp ((phase_cancel (a := z) same).symm.trans ((phase_exact ..).mpr hd)))
        have first : e.Holds next := correcting_clause yes (allG e (source List.mem_cons_self)) negW
        have keep (q : Eqn) (listed : q ∈ es) (had : q.Holds z) : q.Holds next := by
          by_cases same : q = e
          · exact same.symm ▸ first
          · have samePhase := ((phase_exact ..).mpr (allG q listed)).trans
                ((phase_exact ..).mpr (others q (mem_withoutEq.mpr ⟨listed,same⟩))).symm
            exact (phase_exact ..).mp ((phase_cancel (a := z) samePhase).trans ((phase_exact ..).mpr had))
        exact ⟨next,baseNext,offNext,(cons_holds ..).mpr
          ⟨first,fun q used => keep q (source (List.mem_cons_of_mem _ used)) (done q used)⟩,
          fun q used prior => keep q used (preserve q used prior)⟩
  obtain ⟨x,baseX,offX⟩ := missed
  obtain ⟨z,baseZ,offZ,allZ,_⟩ := repair es (fun _ seen => seen) x baseX offX
  exact offZ (forced z baseZ allZ)

#print axioms forced_exchange

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch
