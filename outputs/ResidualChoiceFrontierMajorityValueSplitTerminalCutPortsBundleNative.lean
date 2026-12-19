import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundle

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Bundle

open SignedSharing (Form encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev K := encList N
private abbrev L := encList K
private abbrev P := encPair Q E
private abbrev D := encPair P K
private abbrev C := encPair D K
private abbrev O := encOption Q

theorem withinPins_poly : ComputableInPolyTime (fun p : Query × Ends => withinPins p.1 p.2) P L := by
  let q := fst Q E
  let e := snd Q E
  let pins := (fst P K).fst'.snd'
  let part := snd P K
  have all := Ports.parts_poly.comp (q.fst'.prod e)
  have l := bool_not.comp (contains part pins.fst')
  have r := bool_not.comp (contains part pins.snd')
  have neither : ComputableInPolyTime (fun v : (Query × Ends) × Names =>
      !(v.2.contains v.1.1.2.1) && !(v.2.contains v.1.1.2.2)) (encPair P K) B :=
    (bool_and' l r).of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (p : Query × Ends) c => !(c.contains p.1.2.1) && !(c.contains p.1.2.2))
    all neither

theorem gathered_poly : ComputableInPolyTime (fun p : Query × Ends => gathered p.1 p.2) P K :=
  (flatten N).comp withinPins_poly

private theorem selectedInside_poly : ComputableInPolyTime
    (fun v : (Names × Names) × Bool => selectedInside v.1.1 v.1.2 v.2)
    (encPair (encPair K K) B) K := by
  let sets := fst (encPair K K) B
  exact (snd (encPair K K) B).ite sets.fst' sets.snd'

theorem scopedProposal_poly : ComputableInPolyTime
    (fun v : ((Query × Ends) × Names) × Names => scopedProposal v.1.1.1 v.1.1.2 v.1.2 v.2)
    C O := by
  let cache := fst D K
  let inside := snd D K
  have localRows := Ports.body_poly.comp (cache.fst'.fst'.fst'.prod inside)
  have empty : ComputableInPolyTime (List.isEmpty : Form → Bool) encForm B := by fun_prop
  have nonempty := bool_not.comp (empty.comp localRows)
  have asked := Branch.solve_poly.comp (localRows.prod cache.fst'.snd')
  let proposalInput := fst C B
  let datum := proposalInput.fst'
  let replyBit := snd C B
  let survivor := datum.fst'.fst'
  let boundary := datum.fst'.snd'
  have both := proposalInput.snd'.prod datum.snd'
  have group := selectedInside_poly.comp (both.prod replyBit)
  have reduce := Closure.summarized_poly.comp ((survivor.prod (boundary.prod group)).prod replyBit)
  have accepted := (optionSome Q).comp reduce
  have run := optionElimWithInput
    (body := fun (v : ((Query × Ends) × Names) × Names) b =>
      some (Closure.summarized v.1.1.1 v.1.1.2 (selectedInside v.2 v.1.2 b) b))
    asked (const none) accepted
  refine (nonempty.ite run (const none)).of_enc_eq ?_
  rintro ⟨⟨⟨q,ports⟩,merged⟩,inside⟩
  by_cases h : (!List.isEmpty (body q.1 inside)) = true
  · cases h' : Branch.solve (body q.1 inside,ports) <;> simp [scopedProposal,h,h']
  · simp [scopedProposal,h]

private theorem findSome_map {α : Type} (xs : List α) (offer : α → Option Query) :
    xs.findSome? offer = Closure.firstAvailable (xs.map offer) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : offer a <;> simp [List.findSome?,Closure.firstAvailable,h] at ih ⊢
    exact ih

theorem pairProposal_poly : ComputableInPolyTime (fun q : Query × Ends => pairProposal q.1 q.2) P O := by
  let cache := encPair D L
  let scopes := snd P L
  have prepare := ((fst P L).prod ((flatten N).comp scopes)).prod scopes
  let input := fst cache K
  let scope := snd cache K
  have callback := scopedProposal_poly.comp (input.fst'.prod scope)
  have all := mapWithInput
    (f := fun (p : ((Query × Ends) × Names) × List Names) inside =>
      scopedProposal p.1.1.1 p.1.1.2 p.1.2 inside)
    (snd D L) callback
  have gathered := (Closure.firstAvailable_poly.comp all).comp (prepare.comp (id'.prod withinPins_poly))
  exact gathered.of_enc_eq (fun p => by
    change O (pairProposal p.1 p.2) = O (Closure.firstAvailable ((withinPins p.1 p.2).map
      (scopedProposal p.1 p.2 (withinPins p.1 p.2).flatten)))
    rw [pairProposal,findSome_map])

private theorem keys_poly : ComputableInPolyTime Closure.keys Q K := by
  let pins := snd encForm E
  have raw := cons' pins.fst' (cons' pins.snd' (Pivot.names_poly.comp (fst encForm E)))
  exact (AutarkyProfile.dedup_poly N).comp raw

theorem select_poly : ComputableInPolyTime select Q O := by
  have boundaries := Closure.pairs_poly.comp keys_poly
  have all := mapWithInput (f := fun (q : Query) p => pairProposal q p) boundaries pairProposal_poly
  have keep := (optionSome Q).comp (snd Q Q)
  have run := optionElimWithInput (body := fun (_ : Query) out => some out)
    Closure.cleanStep_poly (Closure.firstAvailable_poly.comp all) keep
  exact run.of_enc_eq (fun q => by cases h : Closure.cleanStep q <;> simp [select,h,findSome_map])

theorem step_poly : ComputableInPolyTime step Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) (q : Query) => q)
    select_poly id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select q <;> simp [step,h])

theorem step_bits (q : Query) : (Q (step q)).length ≤ (Q q).length := by
  cases h : select q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    rcases select_cases h with early | ⟨r,_,late⟩
    · exact Closure.cleanStep_bits early
    · obtain ⟨_,_,b,_,rfl⟩ := proposal_known late
      exact Closure.summarized_bits q r.1 (selectedInside r.2 (gathered q r.1) b) b

theorem core_poly : ComputableInPolyTime core Q Q :=
  iterate_of_bounded_growth ((length_list encTriple).comp (fst encForm E)) id' step_poly (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits q)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have first := Ports.solve_poly.comp core_poly
  have run := optionElimWithInput (body := fun (_ : Query) answer => some answer)
    first Closure.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : Ports.solve (core q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Bundle
