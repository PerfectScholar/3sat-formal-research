import ResidualTernaryControlBoundaryWideEntry
import ResidualTernaryControlBoundaryNative

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope

private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev P := encList F
private abbrev Q := encPair (encPair F encBlock) V
private abbrev T := encPair Q encState
private abbrev O := encOption encBool

theorem projectPhase_poly : ComputableInPolyTime (fun p : CNF Nat × Names => projectPhase p.1 p.2)
    (encPair F V) F := by
  let input := encPair F V
  let f := (fst input encNat).fst'
  let p := (CNF.computableInPolyTime_distinctVars encNat).comp f
  let keep := contains p (snd input encNat)
  have scope := filterWithInput (test := fun (p : CNF Nat × Names) v => p.1.distinctVars.contains v)
    (snd F V) keep
  exact GuardPrivate.summary_poly.comp ((fst F V).prod scope)

theorem projected_poly : ComputableInPolyTime projected Q P := by
  let work := fst (encPair F encBlock) V
  let f := work.fst'
  let b := work.snd'
  let ns := snd (encPair F encBlock) V
  let lo := projectPhase_poly.comp ((listAppend' f b.fst').prod ns)
  let hi := projectPhase_poly.comp ((listAppend' f b.snd').prod ns)
  exact cons' lo (cons' hi (const ([] : List (CNF Nat))))

theorem inspect_poly : ComputableInPolyTime inspect Q (encOption F) := by
  let p := encPair F P
  have available : ComputableInPolyTime (fun x : CNF Nat × List (CNF Nat) =>
      if JointPhaseCover.covers x then some x.1 else none) p (encOption F) :=
    JointPhaseCover.covers_poly.ite ((optionSome F).comp (fst F P)) (const none)
  let g := Boundary.message_poly
  let thin' := unary_le' ((length_list encNat).comp (snd (encPair F encBlock) V)) (const 2)
  apply (thin'.ite ((optionSome F).comp g) (available.comp (g.prod projected_poly))).of_enc_eq
  intro q
  by_cases h : q.2.length ≤ 2 <;> simp [inspect,h]

theorem normalize_poly : ComputableInPolyTime normalize encState encState :=
  ((AutarkyProfile.dedup_poly C).comp (fst F encBank)).prod (snd F encBank)

theorem offer_poly : ComputableInPolyTime (fun p : State × Block => offer p.1 p.2)
    (encPair encState encBlock) (encOption encState) := by
  let c := fst T F
  let g := snd T F
  let out := c.snd'
  let glue := (listAppend' out.fst' g).prod out.snd'
  have run := optionElimWithInput (body := fun (c : Cut) g => some (normalize (splice c g)))
    (inspect_poly.comp (fst Q encState)) (const none) ((optionSome encState).comp (normalize_poly.comp glue))
  apply (run.comp Boundary.layout_poly).of_enc_eq
  intro p
  simp only [offer,Function.comp_apply]
  cases inspect (layout p.1 p.2).1 <;> rfl

theorem find_bind {α β : Type} (xs : List α) (f : α → Option β) :
    (xs.find? (fun x => (f x).isSome)).elim none f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.findSome?_cons]
    cases h : f x <;> simp [h,ih]

theorem pick_poly : ComputableInPolyTime pick encState (encOption encState) := by
  let first := findWithInput (test := fun (s : State) b => (offer s b).isSome)
    (snd F encBank) (optionIsSome offer_poly)
  have solve := optionElimWithInput (body := offer) first (const none) offer_poly
  exact solve.of_enc_eq (fun s => congrArg (encOption encState) (find_bind s.2 (offer s)).symm)

theorem step_poly : ComputableInPolyTime step encState encState := by
  have solve := optionElimWithInput (body := fun (_ : State) t => t) pick_poly id' (snd encState encState)
  apply solve.of_enc_eq
  intro s
  cases h : pick s <;> simp [step,h]

theorem rounds_shape (s : State) (i : Nat) :
    let t := step^[i] (normalize s)
    t.2.Sublist s.2 ∧ t.1.Nodup ∧
    ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ bankNames s.2 := by
  induction i with
  | zero => exact ⟨List.Sublist.refl _,List.nodup_dedup _,fun _ hr => Or.inl (List.mem_dedup.mp hr)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let t := step^[i] (normalize s)
    obtain ⟨sub,nd,rows⟩ := ih
    change (step t).2.Sublist s.2 ∧ (step t).1.Nodup ∧ _
    rcases step_cases t with ⟨_,stop⟩ | ⟨b,_,_,next⟩
    · rw [stop]
      exact ⟨sub,nd,rows⟩
    · rw [next]
      refine ⟨(List.filter_sublist : (normalize (Boundary.reduce (layout t b))).2.Sublist t.2).trans sub,
        List.nodup_dedup _,?_⟩
      intro r hr
      have h : r ∈ (layout t b).2.1 ++ message (layout t b).1 := List.mem_dedup.mp hr
      rcases List.mem_append.mp h with old | new
      · exact rows r (List.mem_filter.mp old).1
      · obtain ⟨width,inside⟩ := message_spec new
        exact Or.inr ⟨width,fun l hl => (sub.flatMap names).subset (layout_vars t b (inside l hl))⟩

theorem row_budget_of_shape {s t : State} (nd : t.1.Nodup)
    (rows : ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ bankNames s.2) :
    t.1.length ≤ s.1.length + 1 + 2*(bankNames s.2).dedup.length + 4*(bankNames s.2).dedup.length^2 := by
  have subs : t.1 ⊆ s.1 ++ BinaryCoreSummary.catalog (bankNames s.2).dedup := by
    intro r hr
    rcases rows r hr with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ ((BinaryCoreSummary.catalog_spec ..).mpr
        ⟨new.1,fun l hl => List.mem_dedup.mpr (new.2 l hl)⟩)
  have bound := nd.length_le_of_subset subs
  rw [List.length_append,BinaryCoreSummary.catalog_length] at bound
  omega

theorem distinct_row_budget (s : State) (i : Nat) :
    (step^[i] (normalize s)).1.length ≤
      s.1.length + 1 + 2*(bankNames s.2).dedup.length + 4*(bankNames s.2).dedup.length^2 := by
  obtain ⟨_,nd,rows⟩ := rounds_shape s i
  exact row_budget_of_shape nd rows

private def rowLimit (s : State) : Nat :=
  (encState s).length + 1 + 2*(bankNames s.2).dedup.length + 4*(bankNames s.2).dedup.length^2

def storage (s : State) : Nat :=
  2*(rowLimit s*(16*(encState s).length+21))+1+(encState s).length

theorem storage_poly : PolyBounded (fun s : State => (encState s).length) storage := by
  let n : PolyBounded (fun s : State => (encState s).length) (fun s => (encState s).length) := .self
  have bs := Boundary.bankNames_poly.comp (snd F encBank)
  have m : PolyBounded (fun s : State => (encState s).length) (fun s => (bankNames s.2).dedup.length) :=
    bs.polyBounded_length.mono fun s => ((List.dedup_sublist _).length_le).trans
      (length_le_length_encList encNat (bankNames s.2))
  have count : PolyBounded (fun s : State => (encState s).length) rowLimit := by
    change PolyBounded _ (fun s : State =>
      (encState s).length + 1 + 2*(bankNames s.2).dedup.length + 4*(bankNames s.2).dedup.length^2)
    simpa only [pow_two] using
      (((n.add (.const 1)).add ((PolyBounded.const 2).mul m)).add ((PolyBounded.const 4).mul (m.mul m)))
  let width := ((PolyBounded.const 16).mul n).add (.const 21)
  exact (((PolyBounded.const 2).mul (count.mul width)).add (.const 1)).add n

theorem storage_of_shape {s t : State} (sub : t.2.Sublist s.2) (nd : t.1.Nodup)
    (rows : ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ bankNames s.2) :
    (encState t).length ≤ storage s := by
  have old := (length_le_length_encList C s.1).trans (length_le_encPair_left F encBank s)
  change s.1.length ≤ (encState s).length at old
  have count := (row_budget_of_shape nd rows).trans (show _ ≤ rowLimit s by unfold rowLimit; omega)
  exact Boundary.state_encoding_bound sub count rows

theorem rounds_storage (s : State) (i : Nat) : (encState (step^[i] (normalize s))).length ≤ storage s := by
  obtain ⟨sub,nd,rows⟩ := rounds_shape s i
  exact storage_of_shape sub nd rows

theorem close_poly : ComputableInPolyTime close encState encState :=
  iterate ((length_list encBlock).comp (snd F encBank)) normalize_poly step_poly storage_poly
    (fun s i _ => rounds_storage s i)

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) F O :=
  (finish_poly k).comp (close_poly.comp prepare_poly)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) F O := by
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (attempt_poly k)
    (Boundary.decideCNF_poly k) ((optionSome encBool).comp (snd F encBool))
  exact code.of_enc_eq fun f => by cases h : attempt k f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide
