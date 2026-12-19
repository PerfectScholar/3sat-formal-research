import ResidualAffineCoverAliasThreePinGeometry

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.Fixture

open Cslib Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Shape)

set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

def pins : Clause Nat := [(0,false),(1,false),(2,false)]

def shortTemplate : CNF Nat :=
  [[(3,false),(4,true)],[(4,false),(5,true)],[(5,false),(6,true)],
   [(6,false),(7,true)],[(7,false),(8,true)],[(8,false),(3,false)]]

def shortBlock (i : Nat) : CNF Nat := shortTemplate.relabel (shift i)

def shortScaffold : CNF Nat := (List.range 8).flatMap shortBlock

def residual (flipped : Bool) : CNF Nat := shortScaffold ++ payload flipped

theorem restrict_exact (flipped : Bool) : (input flipped).restrictList pins = residual flipped := by
  cases flipped <;> decide +kernel

theorem binary_frame (flipped : Bool) : SourceTorso.binaryRows (residual flipped) = shortScaffold := by
  cases flipped <;> decide +kernel

theorem input_sat (flipped : Bool) : (input flipped).Satisfiable :=
  ⟨fun _ => true,by cases flipped <;> decide +kernel⟩

private theorem short_block_forces {a : Nat → Bool} (model : shortTemplate.eval a = true) : a 3 = false := by
  cases h3 : a 3
  · rfl
  · simp only [shortTemplate,CNF.eval_cons,Bool.and_eq_true] at model
    obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,_⟩ := model
    have h4 : a 4 = true := by simpa [Clause.eval_cons,Literal.eval,h3] using r₀
    have h5 : a 5 = true := by simpa [Clause.eval_cons,Literal.eval,h4] using r₁
    have h6 : a 6 = true := by simpa [Clause.eval_cons,Literal.eval,h5] using r₂
    have h7 : a 7 = true := by simpa [Clause.eval_cons,Literal.eval,h6] using r₃
    have h8 : a 8 = true := by simpa [Clause.eval_cons,Literal.eval,h7] using r₄
    simp [Clause.eval_cons,Literal.eval,h8,h3] at r₅

private theorem scaffold_root_false {a : Nat → Bool} (model : shortScaffold.eval a = true)
    {i : Nat} (live : i < 8) : a (root i) = false := by
  have blockModel : (shortBlock i).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
    apply (CNF.eval_eq_true_iff ..).mp model
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr live,hr⟩
  have localModel : shortTemplate.eval (a ∘ shift i) = true := by
    simpa only [shortBlock,CNF.eval_relabel] using blockModel
  have name : shift i 3 = root i := by unfold shift root; split <;> omega
  simpa only [Function.comp_apply,name] using short_block_forces localModel

private theorem frame_false_zero : shortScaffold.eval (fun _ => false) = true := by decide +kernel

theorem pinned_binary_scaffold_sat (flipped : Bool) :
    (SourceTorso.binaryRows ((input flipped).restrictList pins)).Satisfiable := by
  rw [restrict_exact,binary_frame]
  exact ⟨fun _ => false,frame_false_zero⟩

private theorem short_names : ∀ v ∈ shortScaffold.vars,10 ≤ v := by decide +kernel

private theorem short_rows : ∀ r ∈ shortScaffold,r.length = 2 := by decide +kernel

private theorem target_count (flipped : Bool) : (target flipped).length = 8 := by cases flipped <;> rfl

theorem one_quotient_binary (flipped : Bool) :
    ∀ r ∈ quotient (residual flipped),r.length ≤ 2 := by
  apply quotient_binary_of_fixed
  intro r raw
  rcases List.mem_append.mp raw with inFrame | inPayload
  · exact Or.inl (short_rows r inFrame).le
  · obtain ⟨⟨row,i⟩,indexed,rfl⟩ := List.mem_map.mp inPayload
    have before : row ∈ target flipped := List.fst_mem_of_mem_zipIdx indexed
    have count : i < 8 := by simpa [target_count] using List.snd_lt_of_mem_zipIdx indexed
    have named : root i ∈ (residual flipped).vars :=
      CNF.mem_vars.mpr ⟨attach (row,i),raw,true,List.mem_cons_self⟩
    have sat : (SourceTorso.binaryRows (residual flipped)).Satisfiable :=
      ⟨fun _ => false,by rw [binary_frame]; exact frame_false_zero⟩
    refine Or.inr ⟨by simp [attach,target_width flipped row before],(root i,true),List.mem_cons_self,?_⟩
    exact short_view_fixed (l := (root i,true)) named sat
      fun a model => scaffold_root_false (by rwa [binary_frame] at model) count

theorem residual_sat_iff (flipped : Bool) : (residual flipped).Satisfiable ↔ (target flipped).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have ⟨live,tail⟩ : shortScaffold.eval a = true ∧ (payload flipped).eval a = true := by
      simpa only [residual,CNF.eval_append,Bool.and_eq_true] using model
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    have indexed : r ∈ ((target flipped).zipIdx.map Prod.fst) := by rwa [List.zipIdx_map_fst]
    obtain ⟨⟨row,i⟩,used,rfl⟩ := List.mem_map.mp indexed
    have count : i < 8 := by simpa [target_count] using List.snd_lt_of_mem_zipIdx used
    have off := scaffold_root_false live count
    have present : attach (row,i) ∈ payload flipped := List.mem_map_of_mem used
    simpa [attach,Clause.eval_cons,Literal.eval,off] using (CNF.eval_eq_true_iff ..).mp tail _ present
  · rintro ⟨a,model⟩
    let completion : Nat → Bool := fun x => if x < 10 then a x else false
    have agreement : ∀ v ∈ shortScaffold.vars,completion v = (fun _ => false) v := by
      intro v used
      simp [completion,not_lt_of_ge (short_names v used)]
    have live : shortScaffold.eval completion = true := (CNF.eval_congr agreement).trans frame_false_zero
    have tail : (payload flipped).eval completion = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
      obtain ⟨⟨row,i⟩,used,rfl⟩ := List.mem_map.mp hr
      have original : row ∈ target flipped := List.fst_mem_of_mem_zipIdx used
      obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model row original)
      have low := (target_names flipped row original l.1 (support_mem.mpr ⟨l,hl,rfl⟩)).2
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨l,List.mem_cons_of_mem _ hl,by simpa [completion,low] using hit⟩
    exact ⟨completion,by simp [residual,CNF.eval_append,live,tail]⟩

private theorem target_bad : ¬ (target false).Satisfiable := by
  rintro ⟨a,model⟩
  simp only [target,CNF.eval_cons,Bool.and_eq_true] at model
  obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,_⟩ := model
  cases seed : a 3
  · have h7 : a 7 = true := by simpa [Clause.eval_cons,Literal.eval,seed] using r₄
    have h8 : a 8 = true := by simpa [Clause.eval_cons,Literal.eval,h7] using r₅
    have h9 : a 9 = true := by simpa [Clause.eval_cons,Literal.eval,h8] using r₆
    simp [Clause.eval_cons,Literal.eval,h9,seed] at r₇
  · have h4 : a 4 = true := by simpa [Clause.eval_cons,Literal.eval,seed] using r₀
    have h5 : a 5 = true := by simpa [Clause.eval_cons,Literal.eval,h4] using r₁
    have h6 : a 6 = true := by simpa [Clause.eval_cons,Literal.eval,h5] using r₂
    simp [Clause.eval_cons,Literal.eval,h6,seed] at r₃

private theorem target_good : (target true).Satisfiable :=
  ⟨fun v => decide (7 ≤ v),by decide +kernel⟩

theorem trial_opposite (flipped : Bool) : trial (input flipped,pins) = !flipped := by
  have verdict := trial_exact_of_one_binary (f := input flipped) (pins := pins)
    (by rw [restrict_exact]; exact one_quotient_binary flipped)
  rw [restrict_exact,residual_sat_iff] at verdict
  cases flipped
  · exact verdict.mpr target_bad
  · exact Bool.eq_false_iff.mpr (fun yes => (verdict.mp yes) target_good)

theorem two_pin_silent (flipped : Bool) : Silent (input flipped) := by
  have h := input_shape flipped
  exact silent_of_triangle_free h.1 h.2

theorem smaller_checks_silent (flipped : Bool) {ps : Clause Nat} (small : ps.length < 3)
    (distinct : (ps.map Prod.fst).Nodup) : trial (input flipped,ps) = false :=
  two_or_fewer_silent (two_pin_silent flipped) (by omega) distinct

theorem same_supports :
    (input false).map (List.map Prod.fst) = (input true).map (List.map Prod.fst) := by
  decide +kernel

theorem learned_fresh : ∀ a : Nat → Bool,(input false).eval a = true →
    Clause.eval a [(0,true),(1,true),(2,true)] = true := by
  intro a valid
  exact learned_clause (pins := pins) (by decide +kernel) (trial_opposite false) valid

theorem learned_row_new : ([(0,true),(1,true),(2,true)] : Clause Nat) ∉ input false := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.Fixture
