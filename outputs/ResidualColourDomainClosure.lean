import ResidualColourDomain

/-! Close the table under forced neighbours and failed binary probes, without assigning its free variables. -/
namespace CanonicalResidual.ColourApexFold.ColourDomain

def singles (q : State) : Table :=
  q.2.filter fun p => q.1.1.contains p.1 && colours q.2 p.1 == [p.2]

def adjacentSingle (g : Graph) (fixed : Table) (r : Edge) : Bool :=
  fixed.any fun p => p.2 == r.2 && adjacent g p.1 r.1

def force (q : State) : Table :=
  let fixed := singles q
  q.2.filter fun r => !adjacentSingle q.1 fixed r

theorem force_sublist (q : State) : (force q).Sublist q.2 := List.filter_sublist

theorem force_exact (q : State) (f : Nat → Fin 3) : Fits (q.1,force q) f ↔ Fits q f := by
  constructor
  · rintro ⟨proper,fit⟩
    exact ⟨proper,fun v used => (force_sublist q).subset (fit v used)⟩
  · rintro ⟨proper,fit⟩
    refine ⟨proper,fun v used => List.mem_filter.mpr ⟨fit v used,?_⟩⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro clash
    obtain ⟨p,present,obstruct⟩ := List.any_eq_true.mp clash
    have tag := Bool.and_eq_true_iff.mp (List.mem_filter.mp present).2
    have live := List.contains_iff_mem.mp tag.1
    have reads : (f p.1).val ∈ [p.2] := by
      have inMenu := (mem_colours (f p.1).isLt).mpr (fit p.1 live)
      simpa only [beq_iff_eq.mp tag.2] using inMenu
    obtain ⟨same,near⟩ := Bool.and_eq_true_iff.mp obstruct
    exact proper p.1 live v used near (Fin.ext ((List.mem_singleton.mp reads).trans (beq_iff_eq.mp same)))

abbrev Loop := Bool × Table

def tick (step : Table → Table) (p : Loop) : Loop :=
  if p.1 then
    let next := step p.2
    (next.length != p.2.length,next)
  else p

def close (step : Table → Table) (t : Table) : Table :=
  ((tick step)^[t.length+1] (true,t)).2

theorem tick_sublist {step : Table → Table} (shrinks : ∀ t,(step t).Sublist t) (p : Loop) :
    ((tick step p).2).Sublist p.2 := by
  cases active : p.1
  · simp [tick,active]
  · simpa [tick,active] using shrinks p.2

theorem iterate_sublist {step : Table → Table} (shrinks : ∀ t,(step t).Sublist t) (n : Nat) (p : Loop) :
    (((tick step)^[n] p).2).Sublist p.2 := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_sublist shrinks _).trans ih

theorem close_sublist {step : Table → Table} (shrinks : ∀ t,(step t).Sublist t) (t : Table) :
    (close step t).Sublist t := iterate_sublist shrinks _ _

private theorem equal_length_fixed {step : Table → Table} (shrinks : ∀ t,(step t).Sublist t) {t : Table}
    (same : (step t).length = t.length) : step t = t := (shrinks t).eq_of_length same

private theorem stable {step : Table → Table} (shrinks : ∀ t,(step t).Sublist t)
    (n : Nat) (p : Loop) (halted : p.1 = false → step p.2 = p.2) (fuel : p.1 = true → p.2.length < n) :
    step (((tick step)^[n] p).2) = ((tick step)^[n] p).2 := by
  induction n generalizing p with
  | zero =>
    cases active : p.1
    · exact halted active
    · exact (Nat.not_lt_zero _ (fuel active)).elim
  | succ n ih =>
    cases active : p.1
    · have stays : tick step p = p := by simp [tick,active]
      rw [Function.iterate_fixed stays]
      exact halted active
    · rw [Function.iterate_succ_apply]
      refine ih (tick step p) ?_ ?_
      · intro stopped
        have size : (step p.2).length = p.2.length := by simpa [tick,active] using stopped
        have same := equal_length_fixed shrinks size
        simp [tick,active,same]
      · intro moved
        have unequal : (step p.2).length ≠ p.2.length := by simpa [tick,active] using moved
        have less := lt_of_le_of_ne (shrinks p.2).length_le unequal
        have before := fuel active
        simpa only [tick,active,ite_true] using (show (step p.2).length < n by omega)

theorem close_fixed {step : Table → Table} (shrinks : ∀ t,(step t).Sublist t) (t : Table) :
    step (close step t) = close step t :=
  stable shrinks (t.length+1) (true,t) (by simp) (fun _ => Nat.lt_succ_self _)

theorem close_exact {step : Table → Table} (g : Graph) (f : Nat → Fin 3)
    (preserves : ∀ t,Fits (g,step t) f ↔ Fits (g,t) f) (t : Table) :
    Fits (g,close step t) f ↔ Fits (g,t) f := by
  have one (p : Loop) : Fits (g,(tick step p).2) f ↔ Fits (g,p.2) f := by
    cases active : p.1 <;> simp [tick,active,preserves]
  have many (n : Nat) (p : Loop) : Fits (g,((tick step)^[n] p).2) f ↔ Fits (g,p.2) f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (one _).trans ih
  exact many _ _

def forced (q : State) : Table := close (fun t => force (q.1,t)) q.2

theorem forced_exact (q : State) (f : Nat → Fin 3) : Fits (q.1,forced q) f ↔ Fits q f :=
  close_exact q.1 f (fun t => force_exact (q.1,t) f) q.2

theorem forced_sublist (q : State) : (forced q).Sublist q.2 :=
  close_sublist (fun t => force_sublist (q.1,t)) q.2

def probeWith (inspectTable : State → Option Bool) (q : State) (r : Edge) : Bool :=
  inspectTable (q.1,forced (q.1,pin q.2 r)) != some false

def probe : State → Edge → Bool := probeWith inspect

theorem probe_keeps {q : State} {f : Nat → Fin 3} (good : Fits q f) {v : Nat} (listed : v ∈ q.1.1) :
    probe q (v,(f v).val) = true := by
  apply bne_iff_ne.mpr
  intro bad
  exact inspect_rejects bad ⟨f,(forced_exact _ f).mpr ((pin_exact listed f).mpr ⟨good,rfl⟩)⟩

def tightenWith (inspectTable : State → Option Bool) (q : State) : Table :=
  let u := forced q
  if (inspectTable (q.1,u)).isSome then u
  else u.filter (probeWith inspectTable (q.1,u))

def tighten : State → Table := tightenWith inspect

theorem tighten_sublist (q : State) : (tighten q).Sublist q.2 := by
  dsimp only [tighten,tightenWith]
  split
  · exact forced_sublist q
  · exact List.filter_sublist.trans (forced_sublist q)

theorem tighten_exact (q : State) (f : Nat → Fin 3) : Fits (q.1,tighten q) f ↔ Fits q f := by
  constructor
  · rintro ⟨proper,fit⟩
    exact ⟨proper,fun v used => (tighten_sublist q).subset (fit v used)⟩
  · intro good
    have afterForce := (forced_exact q f).mpr good
    dsimp only [tighten,tightenWith]
    split
    · exact afterForce
    · exact ⟨afterForce.1,fun v used =>
        List.mem_filter.mpr ⟨afterForce.2 v used,probe_keeps afterForce used⟩⟩

def closeProbesWith (inspectTable : State → Option Bool) (q : State) : Table :=
  close (fun t => tightenWith inspectTable (q.1,t)) q.2

def closeProbes : State → Table := closeProbesWith inspect

theorem close_probes_fixed (q : State) : tighten (q.1,closeProbes q) = closeProbes q :=
  close_fixed (fun t => tighten_sublist (q.1,t)) q.2

theorem close_probes_exact (q : State) (f : Nat → Fin 3) : Fits (q.1,closeProbes q) f ↔ Fits q f :=
  close_exact q.1 f (fun t => tighten_exact (q.1,t) f) q.2

def decideStateWith (inspectTable : State → Option Bool) (q : State) : Option Bool :=
  inspectTable (q.1,closeProbesWith inspectTable q)

def decideState : State → Option Bool := decideStateWith inspect

theorem decide_state_rejects {q : State} (hit : decideState q = some false) : ¬ Feasible q := by
  rintro ⟨f,fit⟩
  exact inspect_rejects hit ⟨f,(close_probes_exact q f).mpr fit⟩

theorem decide_state_accepts {q : State} (hit : decideState q = some true) : Feasible q := by
  obtain ⟨f,fit⟩ := inspect_accepts hit
  exact ⟨f,(close_probes_exact q f).mp fit⟩

end CanonicalResidual.ColourApexFold.ColourDomain
