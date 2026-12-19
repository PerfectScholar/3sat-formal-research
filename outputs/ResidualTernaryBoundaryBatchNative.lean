import ResidualTernaryBoundaryBatchEntry

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev V := encList encNat
private abbrev C := BatchBinary.encRow
private abbrev P := encList F
private abbrev Q := encPair P V
private abbrev O := encOption encBool

namespace Panel

theorem projected_poly : ComputableInPolyTime projected Q P := by
  unfold projected
  have pair : ComputableInPolyTime (fun p : Query × Form => (p.2,p.1.2)) (encPair Q F) (encPair F V) :=
    (snd Q F).prod (fst Q F).snd'
  have callback : ComputableInPolyTime (fun p : Query × Form => Wide.projectPhase p.2 p.1.2)
      (encPair Q F) F := by
    let run := ComputableInPolyTime.comp' (encMid := encPair F V) Wide.projectPhase_poly pair
    exact run.of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (q : Query) f => Wide.projectPhase f q.2) (fst P V) callback

theorem message_poly : ComputableInPolyTime message Q F := by
  let p := fst Q C
  let proof := JointPhaseHull.common_poly.comp (p.fst'.prod (snd Q C))
  exact filterWithInput (PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (snd P V)) proof

theorem inspect_poly (cap : Nat) : ComputableInPolyTime (inspect cap) Q (encOption F) := by
  let f := fst F P
  let ps := snd F P
  let check := (JointPhaseCover.testTuples_poly cap).comp (f.prod (ps.prod (const ([] : Clause Nat))))
  have check' : ComputableInPolyTime (fun p : Form × List Form =>
      if JointPhaseCover.testTuples cap (p.1,p.2,[]) then some p.1 else none) (encPair F P) (encOption F) :=
    check.ite ((optionSome F).comp f) (const none)
  let fits := unary_le' ((length_list F).comp (fst P V)) (const cap)
  apply (fits.ite (check'.comp (message_poly.prod projected_poly)) (const none)).of_enc_eq
  intro q
  by_cases h : q.1.length ≤ cap <;> simp [inspect,h]

end Panel

namespace Batch

open Panel (Form)

private abbrev E := encPair F encBank
private abbrev Args := encPair encState encBank
private abbrev L := encPair (encPair F V) encState
private abbrev S := encList encBank

private theorem extend_poly : ComputableInPolyTime (fun p : Block × List Form => extend p.1 p.2)
    (encPair encBlock P) P := by
  let p := fst (encPair encBlock P) F
  let b := p.fst'
  let f := snd (encPair encBlock P) F
  exact flatMapWithInput (f := fun (p : Block × List Form) f => [f ++ p.1.1,f ++ p.1.2])
    (snd encBlock P) (cons' (listAppend' f b.fst') (cons' (listAppend' f b.snd') (const [])))

theorem panels_poly (k : Nat) : ComputableInPolyTime (fun p : Form × List Block => panels k p.1 p.2) E P := by
  let f := fst F encBank
  let bs := snd F encBank
  let seed := cons' f (const ([] : List Form))
  induction k with
  | zero => exact seed
  | succ k ih =>
    let head := (ComputableInPolyTime.head? encBlock).comp bs
    let ctx := fst E encBlock
    let rest := ctx.fst'.prod ((tail (encA := encBlock)).comp ctx.snd')
    let plus := extend_poly.comp ((snd E encBlock).prod (ih.comp rest))
    have run := optionElimWithInput (body := fun (p : Form × List Block) b => extend b (panels k p.1 p.2.tail))
      head seed plus
    apply run.of_enc_eq
    rintro ⟨f,bs⟩
    cases bs <;> rfl

theorem choices_poly (k : Nat) : ComputableInPolyTime (choices k) encBank S := by
  induction k with
  | zero => exact const ([[]] : List (List Block))
  | succ k ih =>
    let arg := encPair encBank encBlock
    let letter := (fst arg encBank).snd'
    let suffix := snd arg encBank
    have make : ComputableInPolyTime (fun p : List Block × Block => (choices k p.1).map (p.2 :: ·)) arg S :=
      mapWithInput (f := fun (p : List Block × Block) xs => p.2 :: xs) (ih.comp (fst encBank encBlock))
        (cons' letter suffix)
    exact cons' (const ([] : List Block)) (flatMapWithInput
      (f := fun (bank : List Block) b => (choices k bank).map (b::·)) id' make)

theorem layout_poly : ComputableInPolyTime (fun p : State × List Block => layout p.1 p.2) Args L := by
  let s := fst encState encBank
  let take := snd encState encBank
  let ctx := fst Args encBlock
  let atBlock := snd Args encBlock
  let keep := bool_not.comp (contains ctx.snd' atBlock)
  have rest := filterWithInput (test := fun (p : State × List Block) b => !(p.2.contains b)) s.snd' keep
  let live := Boundary.bankNames_poly.comp rest
  let split' := Boundary.split_poly.comp (s.fst'.prod live)
  let names := listAppend' ((CNF.computableInPolyTime_distinctVars encNat).comp split'.fst')
    (Boundary.bankNames_poly.comp take)
  let test := contains (live.comp (fst Args encNat)) (snd Args encNat)
  have exposed := filterWithInput (test := fun (p : State × List Block) v =>
    (bankNames (p.1.2.filter fun b => !(p.2.contains b))).contains v)
    ((AutarkyProfile.dedup_poly encNat).comp names) test
  exact (split'.fst'.prod exposed).prod (split'.snd'.prod rest)

private theorem commit_poly : ComputableInPolyTime (fun p : Layout × Form => commit p.1 p.2)
    (encPair L F) encState := by
  let c := fst L F
  let g := snd L F
  exact Wide.normalize_poly.comp ((listAppend' c.snd'.fst' g).prod c.snd'.snd')

theorem offer_poly (k : Nat) : ComputableInPolyTime (fun p : State × List Block => offer k p.1 p.2)
    Args (encOption encState) := by
  let layout' := fst L encBank
  let take' := snd L encBank
  let panel := (panels_poly k).comp (layout'.fst'.fst'.prod take')
  let scan := (Panel.inspect_poly (2^k)).comp (panel.prod layout'.fst'.snd')
  let emit := ((optionSome encState).comp (commit_poly.comp ((fst (encPair L encBank) F).fst'.prod (snd (encPair L encBank) F))))
  let operation := optionElimWithInput (body := fun (p : Layout × List Block) g => some (commit p.1 g))
    scan (const none) emit
  let take := snd encState encBank
  let enough := unary_le' ((length_list encBlock).comp take) (const k)
  let empty := (ListEncoding.isEmpty (enc₁ := encBlock) (enc := encBank)).computableInPolyTime.comp take
  let none' := bool_or' empty (bool_not.comp enough)
  have real := none'.ite (const none) (operation.comp (layout_poly.prod take))
  apply real.of_enc_eq
  rintro ⟨s,take⟩
  by_cases n : take = []
  · subst take
    simp [offer]
  · have present := List.isEmpty_eq_false_iff.mpr n
    by_cases room : take.length ≤ k
    · have notAbove := Nat.not_lt.mpr room
      cases h : Panel.inspect (2^k) (cutQuery k (layout s take) take) <;>
        simp [offer,present,room,notAbove,cutQuery] at h ⊢ <;> simp [h]
    · simp [offer,present,room,Nat.lt_of_not_ge room]

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) encState (encOption encState) := by
  let all := (choices_poly k).comp (snd F encBank)
  let one := offer_poly k
  let first := findWithInput (test := fun (s : State) bs => (offer k s bs).isSome) all (optionIsSome one)
  have run := optionElimWithInput (body := offer k) first (const none) one
  exact run.of_enc_eq fun s => congrArg (encOption encState) (Wide.find_bind (choices k s.2) (offer k s)).symm

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) encState encState := by
  have run := optionElimWithInput (body := fun (_ : State) t => t) (pick_poly k) id' (snd encState encState)
  apply run.of_enc_eq
  intro s
  cases h : pick k s <;> simp [step,h]

theorem rounds_shape (k : Nat) (s : State) (n : Nat) :
    let t := (step k)^[n] (Wide.normalize s)
    t.2.Sublist s.2 ∧ t.1.Nodup ∧
      ∀ r ∈ t.1, r ∈ s.1 ∨ r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ bankNames s.2 := by
  induction n with
  | zero => exact ⟨List.Sublist.refl _,List.nodup_dedup _,fun _ hr => Or.inl (List.mem_dedup.mp hr)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let t := (step k)^[n] (Wide.normalize s)
    obtain ⟨sub,nd,rows⟩ := ih
    change (step k t).2.Sublist s.2 ∧ (step k t).1.Nodup ∧ _
    rcases step_cases k t with ⟨_,same⟩ | ⟨take,_,_,_,g,ok,next⟩
    · rw [same]
      exact ⟨sub,nd,rows⟩
    · rw [next]
      refine ⟨(layout_bank t take).trans sub,List.nodup_dedup _,?_⟩
      intro r hr
      have used : r ∈ (layout t take).2.1 ++ g := List.mem_dedup.mp hr
      rcases List.mem_append.mp used with old | formed
      · exact rows r (List.mem_filter.mp old).1
      · rw [(Panel.inspect_some ok).2.1] at formed
        obtain ⟨short,scope⟩ := Panel.message_spec formed
        exact Or.inr ⟨short,fun l found => (sub.flatMap names).subset (layout_vars (scope l found))⟩

theorem close_poly (k : Nat) : ComputableInPolyTime (close k) encState encState :=
  iterate ((length_list encBlock).comp (snd F encBank)) Wide.normalize_poly (step_poly k) Wide.storage_poly
    (fun s n _ => by
      obtain ⟨sub,nd,rows⟩ := rounds_shape k s n
      exact Wide.storage_of_shape sub nd rows)

theorem attempt_poly (k cap : Nat) : ComputableInPolyTime (attempt k cap) F O :=
  (finish_poly cap).comp ((close_poly k).comp prepare_poly)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) F O := by
  have code := optionElimWithInput (body := fun (_ : Form) b => some b) (attempt_poly k cap)
    (Wide.decideCNF_poly cap) ((optionSome encBool).comp (snd F encBool))
  exact code.of_enc_eq fun f => by cases h : attempt k cap f <;> simp [decideCNF,h]

end Batch
end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary
