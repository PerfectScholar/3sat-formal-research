import ResidualSignedPlanner

/-! One whole-formula test either finds a model or certifies the binary body
of a one-sign broadcast. -/
namespace CanonicalResidual.SignedPlan

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Phase

def exception (p : Nat × Nat) (s : Bool) (v : Nat) : Bool :=
  if v = p.1 ∨ v = p.2 then false else s

theorem except_replay {f : Key} {p : Nat × Nat} {a : Nat → Bool} {s : Bool}
    (wire : SignedBroadcast f p.1 p.2 s) (model : Holds a f) (miss : ¬ Hits a p) :
    Holds (exception p s) f := by
  have zeroA : a p.1 = false := by
    cases h : a p.1
    · rfl
    · exact (miss (Or.inl h)).elim
  have zeroB : a p.2 = false := by
    cases h : a p.2
    · rfl
    · exact (miss (Or.inr h)).elim
  have same (v : Nat) (hv : v ∈ vars f) : exception p s v = a v := by
    by_cases side : v = p.1 ∨ v = p.2
    · rcases side with rfl | rfl
      · simp [exception,zeroA]
      · simp [exception,zeroB]
    · have va : v ≠ p.1 := fun h => side (Or.inl h)
      have vb : v ≠ p.2 := fun h => side (Or.inr h)
      obtain ⟨l,listed,hit⟩ := model _ (wire.2.2.2 v hv va vb)
      simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at listed
      rcases listed with rfl | rfl | rfl
      · exact (miss (Or.inl hit)).elim
      · exact (miss (Or.inr hit)).elim
      · simpa [exception,side] using hit.symm
  intro row listed
  obtain ⟨l,hl,value⟩ := model row listed
  have used : l.1 ∈ vars f := mem_vars.mpr ⟨row,listed,l.2,hl⟩
  exact ⟨l,hl,(same _ used).trans value⟩

private instance (f : Key) (a : Nat → Bool) : Decidable (Holds a f) := by
  unfold Holds
  infer_instance

def hasException (f : Key) : Bool :=
  decide (∃ s : Bool, ∃ p ∈ edges f s, Holds (exception p s) f)

theorem hasException_sound {f : Key} (test : hasException f = true) : Sat f := by
  obtain ⟨s,p,_,model⟩ := of_decide_eq_true test
  exact ⟨exception p s,model⟩

def body (p : Nat × Nat) : Row := {(p.1,true),(p.2,true)}

def checkedEdges (f : Key) (s : Bool) : Finset (Nat × Nat) :=
  (edges f s).filter fun p => ¬ Holds (exception p s) f

def signedBodies (f : Key) : Key :=
  (checkedEdges f true ∪ checkedEdges f false).image body

theorem mem_signedBodies {f : Key} {r : Row} :
    r ∈ signedBodies f ↔
      ∃ (s : Bool) (p : Nat × Nat), p ∈ edges f s ∧ ¬ Holds (exception p s) f ∧ body p = r := by
  simp [signedBodies,checkedEdges,or_comm,exists_or,or_and_right, and_assoc]

theorem body_budget (f : Key) : (signedBodies f).card ≤ 2*(vars f).card^2 := by
  have first := (Finset.card_filter_le (edges f true) (fun p => ¬ Holds (exception p true) f))
    |>.trans (edge_budget f true)
  have second := (Finset.card_filter_le (edges f false) (fun p => ¬ Holds (exception p false) f))
    |>.trans (edge_budget f false)
  have plus := (Finset.card_image_le (s := checkedEdges f true ∪ checkedEdges f false) (f := body))
    |>.trans (Finset.card_union_le (checkedEdges f true) (checkedEdges f false))
  unfold signedBodies
  change (checkedEdges f true).card ≤ _ at first
  change (checkedEdges f false).card ≤ _ at second
  omega

theorem signedBody_entailed {f : Key} {a : Nat → Bool} {r : Row} (new : r ∈ signedBodies f)
    (model : Holds a f) : ∃ l ∈ r, a l.1 = l.2 := by
  obtain ⟨s,p,detected,fails,rfl⟩ := mem_signedBodies.mp new
  have hit : Hits a p := by
    by_contra absent
    exact fails (except_replay (edge_spec.mp detected).2 model absent)
  rcases hit with first | second
  · exact ⟨(p.1,true),by simp [body],first⟩
  · exact ⟨(p.2,true),by simp [body],second⟩

def fold (f : Key) : Key := minimal (f ∪ signedBodies f)

theorem fold_holds (f : Key) (a : Nat → Bool) : Holds a (fold f) ↔ Holds a f := by
  rw [fold,holds_minimal]
  constructor
  · intro h row listed
    exact h row (Finset.mem_union_left _ listed)
  · intro h row listed
    rcases Finset.mem_union.mp listed with old | new
    · exact h row old
    · exact signedBody_entailed new h

theorem fold_sat (f : Key) : Sat (fold f) ↔ Sat f :=
  exists_congr (fold_holds f)

theorem drops_broadcast_row {f : Key} {p : Nat × Nat} {s : Bool} {v : Nat}
    (detected : p ∈ edges f s) (fails : ¬ Holds (exception p s) f)
    (va : v ≠ p.1) (vb : v ≠ p.2) :
    busRow p.1 p.2 v s ∉ fold f := by
  have added : body p ∈ f ∪ signedBodies f :=
    Finset.mem_union_right _ (mem_signedBodies.mpr ⟨s,p,detected,fails,rfl⟩)
  have fresh : (v,s) ∉ body p := by simp [body,va,vb]
  have permute : busRow p.1 p.2 v s = insert (v,s) (body p) := by
    ext l
    simp only [busRow,body,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have proper : body p ⊂ busRow p.1 p.2 v s := by
    rw [permute]
    exact Finset.ssubset_insert fresh
  intro kept
  exact (Finset.mem_filter.mp kept).2 ⟨_,added,proper⟩

def decideWithSignedFolding (cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    let key := encode (Obligation.preprocess rows)
    hasException key ||
      let initial := fold (prepare cap key)
      let reduced := Phase.run cap (vars initial).card initial
      solveWithElimination (Separator.runCuts cap (vars reduced).card reduced)

theorem decideWithSignedFolding_correct (cap : Nat) (rows : CNF Nat) :
    decideWithSignedFolding cap rows = true ↔ rows ∈ ThreeSAT := by
  change (rows.all (fun c => decide (c.length ≤ 3)) && _) = true ↔
    (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,solveWithElimination_correct,Separator.runCuts_sat,Phase.run_sat,
    fold_sat,prepare_sat,sat_encode,Obligation.preprocess_sat]
  apply and_congr_right
  intro _
  exact ⟨fun h => h.elim (fun test => (Obligation.preprocess_sat rows).mp
    ((sat_encode _).mp (hasException_sound test))) id,Or.inr⟩

theorem edges_empty_of_separated (f : Key) (left right : Finset Nat)
    (separate : Disjoint left right)
    (pieces : ∀ row ∈ f, Obligation.names row ⊆ left ∨ Obligation.names row ⊆ right)
    (largeLeft : 2 < (vars f ∩ left).card) (largeRight : 2 < (vars f ∩ right).card)
    (s : Bool) : edges f s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ detected
  have wire := (edge_spec.mp detected).2
  have size : ({a,b} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨v,vUse,vAway⟩ := Finset.exists_mem_notMem_of_card_lt_card (size.trans_lt largeLeft)
  obtain ⟨w,wUse,wAway⟩ := Finset.exists_mem_notMem_of_card_lt_card (size.trans_lt largeRight)
  obtain ⟨vf,vl⟩ := Finset.mem_inter.mp vUse
  obtain ⟨wf,wr⟩ := Finset.mem_inter.mp wUse
  have force {e : Nat} (tail : e ∈ vars f) (away : e ∉ ({a,b} : Finset Nat)) :
      (a ∈ left ∧ e ∈ left) ∨ (a ∈ right ∧ e ∈ right) := by
    have row := wire.2.2.2 e tail
      (fun h => away (Finset.mem_insert.mpr (Or.inl h)))
      (fun h => away (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
    have aUsed : a ∈ Obligation.names (busRow a b e s) := Obligation.mem_names.mpr ⟨true,by simp [busRow]⟩
    have eUsed : e ∈ Obligation.names (busRow a b e s) := Obligation.mem_names.mpr ⟨s,by simp [busRow]⟩
    exact (pieces _ row).imp (fun h => ⟨h aUsed,h eUsed⟩) (fun h => ⟨h aUsed,h eUsed⟩)
  have noVR : v ∉ right := Finset.disjoint_left.mp separate vl
  have noWL : w ∉ left := fun wl => Finset.disjoint_left.mp separate wl wr
  have al := ((force vf vAway).resolve_right (fun h => noVR h.2)).1
  have ar := ((force wf wAway).resolve_left (fun h => noWL h.2)).1
  exact Finset.disjoint_left.mp separate al ar

end CanonicalResidual.SignedPlan

#print axioms CanonicalResidual.SignedPlan.except_replay
#print axioms CanonicalResidual.SignedPlan.fold_holds
#print axioms CanonicalResidual.SignedPlan.drops_broadcast_row
#print axioms CanonicalResidual.SignedPlan.decideWithSignedFolding_correct
#print axioms CanonicalResidual.SignedPlan.edges_empty_of_separated
