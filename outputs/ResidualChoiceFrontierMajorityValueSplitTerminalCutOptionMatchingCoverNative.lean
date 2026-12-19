import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionMatchingCover
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.MatchingCover

open SignedSharing (encForm)
open Merge (Edges connected)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def compatible (a b : Clause) : Bool :=
  (a == b) || ((a.1 != b.1 && a.1 != b.2) && (a.2 != b.1 && a.2 != b.2))

def recognizes (cs : Clauses) : Bool :=
  cs.all fun c => c.1 != c.2 && cs.all (compatible c)

theorem recognizes_exact {cs : Clauses} : recognizes cs = true ↔ Matching cs := by
  simp only [recognizes,List.all_eq_true,Bool.and_eq_true,bne_iff_ne]
  constructor
  · intro check
    refine ⟨fun c hc => (check c hc).1,?_⟩
    intro c hc d hd e h₁ h₂
    have passed := (check c hc).2 d hd
    simp only [compatible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at passed
    rcases passed with same | ⟨⟨a,b⟩,⟨u,v⟩⟩
    · exact same
    · exact (h₁.elim
        (fun x => h₂.elim (fun y => a (x.symm.trans y)) (fun y => b (x.symm.trans y)))
        (fun x => h₂.elim (fun y => u (x.symm.trans y)) (fun y => v (x.symm.trans y)))).elim
  · intro valid c hc
    refine ⟨valid.1 c hc,?_⟩
    intro d hd
    simp only [compatible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    by_cases same : c = d
    · exact .inl same
    · refine .inr ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · intro eq; exact same (valid.2 c hc d hd c.1 (.inl rfl) (.inl eq))
      · intro eq; exact same (valid.2 c hc d hd c.1 (.inl rfl) (.inr eq))
      · intro eq; exact same (valid.2 c hc d hd c.2 (.inr rfl) (.inl eq))
      · intro eq; exact same (valid.2 c hc d hd c.2 (.inr rfl) (.inr eq))

theorem quickCover_sound {cap : Nat} {cs : Clauses} {xs : Edges}
    (h : quickCover cap cs = some xs) : Covers cs xs ∧ xs.length ≤ cap := by
  by_cases room : cs.dedup.length ≤ cap
  · have same : cs.dedup.map Prod.fst = xs := by simpa [quickCover,room] using h
    subst xs
    exact ⟨fun _ used => .inl (List.mem_map_of_mem (List.mem_dedup.mpr used)),by simpa using room⟩
  · simp [quickCover,room] at h

def fastAttempt (cap : Nat) (d : Data) : Option Bool :=
  if recognizes d.2.2 then
    if connected d.2.1 d.1.1 d.1.2 then some false
    else (quickCover cap d.2.2).map (useCover cap d)
  else Options.attempt cap d

def fastSolve (cap : Nat) (q : Query) : Option Bool := fastAttempt cap (snapshot q)

theorem fastSolve_eq (cap : Nat) (q : Query) : fastSolve cap q = Options.solve cap q := by
  by_cases recognized : recognizes (prepare q).2 = true
  · by_cases joined : connected (prepare q).1 q.2.1 q.2.2 = true
    · simp [fastSolve,fastAttempt,Options.solve,Options.attempt,snapshot,recognized,joined]
    · have equivalent := quickCover_exact (cap := cap) (recognizes_exact.mp recognized)
      cases first : quickCover cap (prepare q).2 with
      | none =>
        have old : findCover cap (prepare q).2 = none := by
          cases h : findCover cap (prepare q).2 with
          | none => rfl
          | some es =>
            obtain ⟨xs,hit⟩ := equivalent.mpr ⟨es,h⟩
            rw [first] at hit
            contradiction
        simp [fastSolve,fastAttempt,Options.solve,Options.attempt,snapshot,recognized,joined,first,old]
      | some xs =>
        obtain ⟨es,old⟩ := equivalent.mp ⟨xs,first⟩
        obtain ⟨cover,small⟩ := quickCover_sound first
        obtain ⟨previous,bound⟩ := findCover_sound old
        have eq := (useCover_exact cover small).trans (useCover_exact previous bound).symm
        have same : useCover cap (snapshot q) xs = useCover cap (snapshot q) es :=
          Bool.eq_iff_iff.mpr eq
        simp only [fastSolve,fastAttempt,Options.solve,Options.attempt,snapshot,recognized,joined,ite_true,
          first,old,Option.map_some]
        exact congrArg some same
  · simp [fastSolve,fastAttempt,Options.solve,snapshot,recognized]

private abbrev B := encBool
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev P := encPair E E
private abbrev L := encList P
private abbrev G := encList E
private abbrev M := encPair G L
private abbrev D := encPair E M
private abbrev Q := encPair encForm E
private abbrev Y := encOption B

theorem recognizes_poly : ComputableInPolyTime recognizes L B := by
  let c := fst P P
  let d := snd P P
  have pair : ComputableInPolyTime (fun x : Clause × Clause => compatible x.1 x.2) (encPair P P) B :=
    bool_or' (beq c d)
      (bool_and' (bool_and' (bne c.fst' d.fst') (bne c.fst' d.snd'))
        (bool_and' (bne c.snd' d.fst') (bne c.snd' d.snd')))
  let outer := snd L P
  have allPairs : ComputableInPolyTime (fun x : Clauses × Clause => x.1.all (compatible x.2)) (encPair L P) B :=
    allWithInput (test := fun (x : Clauses × Clause) r => compatible x.2 r)
      (fst L P) (pair.comp ((fst (encPair L P) P).snd'.prod (snd (encPair L P) P)))
  have test := bool_and' (bne outer.fst' outer.snd') allPairs
  exact allWithInput (test := fun (cs : Clauses) c => c.1 != c.2 && cs.all (compatible c)) id' test

theorem quickCover_poly :
    ComputableInPolyTime (fun input : Nat × Clauses => quickCover input.1 input.2) (encPair N L) (encOption G) := by
  let bound := fst N L
  have rows : ComputableInPolyTime (fun input : Nat × Clauses => input.2.dedup) (encPair N L) L :=
    (AutarkyProfile.dedup_poly P).comp (snd N L)
  have enough := binary_le' ((length_list_binary P).comp rows) bound
  have yes := (optionSome G).comp ((map (fst E E)).comp rows)
  refine (enough.ite yes (const none)).of_enc_eq ?_
  intro input
  simp only [Function.comp_apply,decide_eq_true_eq,quickCover]

section
attribute [local irreducible] connected quickCover useCover recognizes Options.attempt prepare

theorem fastAttempt_poly (cap : Nat) : ComputableInPolyTime (fastAttempt cap) D Y := by
  let parts := snd E M
  let cs := parts.snd'
  have matching := recognizes_poly.comp cs
  have conflict := Merge.connected_poly.comp (parts.fst'.prod (fst E M))
  have cover := quickCover_poly.comp ((const cap).prod cs)
  have found := (optionSome B).comp (useCover_poly cap)
  have decide := optionElimWithInput (body := fun d es => some (useCover cap d es))
    cover (const none) found
  have exactCover : ComputableInPolyTime (fun d : Data => (quickCover cap d.2.2).map (useCover cap d)) D Y :=
    decide.of_enc_eq (fun d => by cases h : quickCover cap d.2.2 <;> simp [h,Function.comp_apply])
  exact matching.ite (conflict.ite (const (some false)) exactCover) (Options.attempt_poly cap)

theorem fastSolve_poly (cap : Nat) : ComputableInPolyTime (fastSolve cap) Q Y :=
  (fastAttempt_poly cap).comp ((snd encForm E).prod prepare_poly)

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.MatchingCover
