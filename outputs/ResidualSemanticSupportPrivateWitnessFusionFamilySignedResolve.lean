import ResidualSemanticSupportPrivateWitnessFusionFamilySignedInput

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2200000
set_option maxRecDepth 18500

private def constantCheck (f : CNF Nat) : Bool :=
  f.eval (fun _ => false) || f.eval (fun _ => true)

theorem constant_check_exact {f : CNF Nat} {anchor : Nat}
    (width : ∀ v ∈ f.vars, v = anchor) : constantCheck f = true ↔ f.Satisfiable := by
  constructor
  · intro hit
    rcases Bool.or_eq_true_iff.mp hit with low | high
    · exact ⟨fun _ => false,low⟩
    · exact ⟨fun _ => true,high⟩
  · rintro ⟨a,model⟩
    have agrees : f.eval (fun _ => a anchor) = f.eval a :=
      CNF.eval_congr (fun v hv => congrArg a (width v hv).symm)
    rw [model] at agrees
    cases h : a anchor <;> simp [constantCheck,h] at agrees ⊢ <;> simp_all

private theorem one_name {f : CNF Nat} (small : f.distinctVars.length ≤ 1) :
    ∃ v, ∀ w ∈ f.vars, w = v := by
  rcases hs : f.distinctVars with _ | ⟨v,tail⟩
  · exact ⟨0,fun w hw => by have h := CNF.mem_distinctVars.mpr hw; simp [hs] at h⟩
  · have empty : tail = [] := by
      apply List.length_eq_zero_iff.mp
      have size : (v :: tail).length ≤ 1 := by simpa only [hs] using small
      simp only [List.length_cons] at size
      omega
    exact ⟨v,fun w hw => by simpa [hs,empty] using (CNF.mem_distinctVars.mpr hw)⟩

def finishResolution (f : CNF Nat) : Option Bool :=
  if decide (f.distinctVars.length ≤ 1) then some (constantCheck f) else none

def resolveOne (f : CNF Nat) : Option Bool := finishResolution (SinglePairPivot.prepare f)

theorem resolve_one_sound {f : CNF Nat} {b : Bool} (hit : resolveOne f = some b) :
    b = true ↔ f.Satisfiable := by
  let reduced := SinglePairPivot.prepare f
  change finishResolution reduced = some b at hit
  unfold finishResolution at hit
  split at hit
  · rename_i small
    obtain ⟨v,support⟩ := one_name (of_decide_eq_true small)
    exact (Option.some.inj hit) ▸ (constant_check_exact support).trans (SinglePairPivot.prepare_sat f)
  · contradiction

theorem resolve_one_admits {f : CNF Nat} {anchor : Nat}
    (rare : ∀ v ≠ anchor,∀ b, SinglePairPivot.rowCount f (v,b) ≤ 1) :
    (resolveOne f).isSome = true := by
  let reduced := SinglePairPivot.prepare f
  have subset : reduced.distinctVars ⊆ [anchor] := by
    intro v hv
    have used := CNF.mem_distinctVars.mp hv
    have equal : v = anchor := by
      by_contra off
      exact SinglePairPivot.prepare_removes f v (rare v off) used
    simp [equal]
  have size : reduced.distinctVars.length ≤ 1 :=
    (CNF.nodup_distinctVars _).length_le_of_subset subset
  simp [resolveOne,finishResolution,show (SinglePairPivot.prepare f).distinctVars.length ≤ 1 from size]

private theorem const_eval_poly (b : Bool) :
    ComputableInPolyTime (fun f : CNF Nat => f.eval (fun _ => b)) encCNF encBool := by
  have lit : ComputableInPolyTime (fun l : Literal Nat => l.eval (fun _ => b))
      BatchBinary.encLit encBool :=
    beq (const b) (snd encNat encBool)
  have row : ComputableInPolyTime (fun r : Clause Nat => r.eval (fun _ => b))
      BatchBinary.encRow encBool :=
    anyWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.eval (fun _ => b))
      id' (lit.comp (snd BatchBinary.encRow BatchBinary.encLit))
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => r.eval (fun _ => b))
    id' (row.comp (snd encCNF BatchBinary.encRow))

theorem resolve_one_poly : ComputableInPolyTime resolveOne encCNF (encOption encBool) := by
  let size := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  let check := bool_or' (const_eval_poly false) (const_eval_poly true)
  have finish : ComputableInPolyTime finishResolution encCNF (encOption encBool) :=
    (unary_le' size (const 1)).ite ((optionSome encBool).comp check) (const none)
  exact finish.comp SinglePairPivot.prepare_poly

theorem resolution_erases_input (n : Nat) : SinglePairPivot.prepare (input n) = [] := by
  let reduced := SinglePairPivot.prepare (input n)
  let anchor := label n 0
  have all_extend (b : Bool) : reduced.eval (fun _ => b) = true := by
    obtain ⟨a,same,accepted⟩ := anchor_extends n b
    apply (SinglePairPivot.prepare_exact (input n) (fun _ => b)).mpr
    exact ⟨a,fun v hv => (congrArg a (only_anchor_after_resolution n v hv)).trans same,accepted⟩
  have every (r : Clause Nat) (hr : r ∈ reduced) (b : Bool) : (anchor,b) ∈ r := by
    have sat := (CNF.eval_eq_true_iff ..).mp (all_extend b) r hr
    obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp sat
    have var := only_anchor_after_resolution n l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    have eq : l = (anchor,b) := Prod.ext var val.symm
    rwa [eq] at hl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  have live : anchor ∈ reduced.vars := CNF.mem_vars.mpr ⟨r,hr,true,every r hr true⟩
  have empty (b : Bool) : BoundedPivot.phase (reduced,anchor) b = [] := by
    rw [BoundedPivot.phase,CNF.restrict]
    have none : ((BoundedPivot.localRows (reduced,anchor)).filter
        (fun c => decide ((anchor,b) ∉ c))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨inside,off⟩ := List.mem_filter.mp hc
      have inSource : c ∈ reduced := (List.mem_filter.mp inside).1
      exact (of_decide_eq_true off) (every c inSource b)
    rw [none]
    rfl
  have ok : SinglePairPivot.eligible (reduced,anchor) = true :=
    (SinglePairPivot.eligible_iff _).mpr (fun b => by simp [empty b])
  have hit := (List.find?_isSome (p := fun v => SinglePairPivot.eligible (reduced,v))).mpr
    ⟨anchor,live,ok⟩
  change (SinglePairPivot.pick reduced).isSome = true at hit
  simp [reduced,SinglePairPivot.prepare_fixed] at hit

theorem resolve_one_input (n : Nat) : resolveOne (input n) = some true := by
  rw [resolveOne,resolution_erases_input]
  rfl

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed
