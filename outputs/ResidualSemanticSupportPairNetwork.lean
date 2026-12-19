import ResidualSemanticSupportPairProjection

/-! Identify the network of signed pairs directly on the indexed input clauses. -/
namespace CanonicalResidual.SemanticSupport.PairComponents

open Cslib Cslib.Logic.PL Cslib.Complexity Finset
open SinglePairPivot (rowCount)

abbrev Link (f : CNF Nat) := {v : Nat // v ∈ (frozen f).toFinset}

private theorem link_mem {f : CNF Nat} (v : Link f) : v.1 ∈ frozen f := List.mem_toFinset.mp v.2

private theorem count_indexed (f : CNF Nat) (l : Literal Nat) :
    (univ.filter (fun i : Fin f.length => l ∈ f.get i)).card = rowCount f l := by
  have h := (List.nodup_finRange f.length).card_eq_countP (P := fun i => l ∈ f.get i)
  rw [List.toFinset_finRange] at h
  calc
    _ = (List.finRange f.length).countP (fun i => decide (l ∈ f.get i)) := h
    _ = ((List.finRange f.length).map f.get).countP (·.contains l) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro i _
      exact ⟨fun yes => List.contains_iff_mem.mpr (of_decide_eq_true yes),
        fun yes => decide_eq_true (List.contains_iff_mem.mp yes)⟩
    _ = rowCount f l := by rw [← List.ofFn_eq_map,List.ofFn_get]; rfl

private theorem unique_endpoint (f : CNF Nat) (v : Link f) (s : Bool) :
    ∃! i : Fin f.length, (v.1,s) ∈ f.get i := by
  have marked := (List.mem_filter.mp (link_mem v)).2
  simp only [SplitRetag.marked,Bool.and_eq_true,beq_iff_eq] at marked
  have count : rowCount f (v.1,s) = 1 := by cases s; exact marked.1; exact marked.2
  have one : (univ.filter (fun i : Fin f.length => (v.1,s) ∈ f.get i)).card = 1 :=
    (count_indexed f _).trans count
  obtain ⟨i,eq⟩ := card_eq_one.mp one
  have rel (j : Fin f.length) : (v.1,s) ∈ f.get j ↔ j = i := by
    have set : j ∈ (univ.filter (fun i : Fin f.length => (v.1,s) ∈ f.get i)) ↔ j ∈ ({i} : Finset _) :=
      iff_of_eq (congrArg (j ∈ ·) eq)
    simpa using set
  exact ⟨i,(rel i).mpr rfl,fun j hj => (rel j).mp hj⟩

noncomputable def endpoint (f : CNF Nat) (v : Link f) (s : Bool) : Fin f.length :=
  (unique_endpoint f v s).choose

theorem endpoint_iff (f : CNF Nat) (v : Link f) (s : Bool) (i : Fin f.length) :
    endpoint f v s = i ↔ (v.1,s) ∈ f.get i := by
  have h := (unique_endpoint f v s).choose_spec
  exact ⟨fun eq => eq ▸ h.1,fun hit => (h.2 i hit).symm⟩

noncomputable def inputNetwork (f : CNF Nat) : Network (Fin f.length) (Link f) :=
  ⟨fun v => endpoint f v true,fun v => endpoint f v false⟩

def payload (f : CNF Nat) (i : Fin f.length) : Clause Nat :=
  (f.get i).filter fun l => !((frozen f).contains l.1)

private theorem mem_payload (f : CNF Nat) (i : Fin f.length) (l : Literal Nat) :
    l ∈ payload f i ↔ l ∈ f.get i ∧ l.1 ∉ frozen f := by
  simp [payload]

private theorem raw_clause (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∀ i : Fin f.length, (f.get i).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i
    exact h _ (List.get_mem _ _)
  · intro h r hr
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
    exact eq ▸ h ⟨i,hi⟩

theorem project_orientation (f : CNF Nat) (a : Nat → Bool) :
    (project f).eval a = true ↔ Covers (inputNetwork f) (fun i => (payload f i).eval a) := by
  classical
  rw [project_exact]
  constructor
  · rintro ⟨w,agree,model⟩
    refine ⟨fun v => w v.1,fun i => ?_⟩
    obtain ⟨⟨v,s⟩,hit,ok⟩ := (Clause.eval_eq_true_iff w _).mp ((raw_clause f w).mp model i)
    have sign : w v = s := by simpa [Literal.eval] using ok
    by_cases marked : v ∈ frozen f
    · let edge : Link f := ⟨v,List.mem_toFinset.mpr marked⟩
      have chosen := (endpoint_iff f edge s i).mpr hit
      refine Or.inr ⟨edge,?_⟩
      cases s <;> simpa [inputNetwork,winner,edge,sign] using chosen
    · have p := (mem_payload f i (v,s)).mpr ⟨hit,marked⟩
      exact Or.inl ((Clause.eval_eq_true_iff a _).mpr ⟨(v,s),p,by simp [← agree v marked,sign]⟩)
  · rintro ⟨choice,covers⟩
    let w (v : Nat) : Bool := if h : v ∈ frozen f then choice ⟨v,List.mem_toFinset.mpr h⟩ else a v
    refine ⟨w,fun v h => by simp [w,h],(raw_clause f w).mpr fun i => ?_⟩
    apply (Clause.eval_eq_true_iff w _).mpr
    rcases covers i with hit | ⟨edge,assigned⟩
    · obtain ⟨⟨v,s⟩,ok,valid⟩ := (Clause.eval_eq_true_iff a _).mp hit
      obtain ⟨there,keep⟩ := (mem_payload f i (v,s)).mp ok
      exact ⟨(v,s),there,by simpa [Literal.eval,w,keep] using valid⟩
    · have live := link_mem edge
      have value : w edge.1 = choice edge := by simp [w,live]
      refine ⟨(edge.1,choice edge),(endpoint_iff f _ _ _).mp ?_,by simp [value]⟩
      cases h : choice edge <;> simpa [inputNetwork,winner,h] using assigned

theorem project_closed (f : CNF Nat) (a : Nat → Bool) :
    (project f).eval a = true ↔ ∀ S : Finset (Fin f.length), Closed (inputNetwork f) S →
      (∀ i ∈ S, (payload f i).eval a = false) → S.card ≤ (incident (inputNetwork f) S).card :=
  (project_orientation f a).trans (covers_iff_closed _ _)

theorem project_connected (f : CNF Nat) (a : Nat → Bool)
    (connected : (Multigraph.toSimpleGraph (inputNetwork f).ends).Connected) :
    (project f).eval a = true ↔ (∃ i, (payload f i).eval a = true) ∨ f.length ≤ (frozen f).length := by
  have selected : (frozen f).Nodup := List.filter_sublist.nodup (CNF.nodup_distinctVars f)
  simpa only [Fintype.card_fin,Fintype.card_coe,List.toFinset_card_of_nodup selected] using
    (project_orientation f a).trans (covers_connected _ connected _)

end CanonicalResidual.SemanticSupport.PairComponents
