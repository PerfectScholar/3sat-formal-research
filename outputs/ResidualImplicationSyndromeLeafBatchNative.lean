import ResidualImplicationSyndromeLeafBatch

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

set_option maxHeartbeats 3200000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Ss := encList S
private abbrev M := encPair B R
private abbrev O := encOption M
private abbrev Out := encOption B
private abbrev I := encPair Ss S
private abbrev J := encPair S Ns
private abbrev E := encPair S O
private abbrev Es := encList E

private theorem scope_poly : ComputableInPolyTime scope Ss Ns :=
  flatMapWithInput (f := fun (_ : List Query) p => names p)
    (id' (encIn := Ss)) (SharedFrame.names_poly.comp (snd Ss S))

theorem others_poly :
    ComputableInPolyTime (fun p : List Query × Query => others p.1 p.2) I Ns := by
  let q := (fst I S).snd'
  let r := snd I S
  let left := filterWithInput (test := fun (p : List Query × Query) r => r != p.2)
    (fst Ss S) (bool_not.comp (beq r q))
  exact scope_poly.comp left

theorem port_poly : ComputableInPolyTime (fun p : List Query × Query => port p.1 p.2) I Ns := by
  let own := (AutarkyProfile.dedup_poly N).comp (SharedFrame.names_poly.comp (snd Ss S))
  let reads := contains (others_poly.comp (fst I N)) (snd I N)
  exact filterWithInput (test := fun (p : List Query × Query) v => (others p.1 p.2).contains v) own reads

theorem inspect_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Query × Query => inspect k p.1 p.2) I O :=
  (report_poly k).comp ((snd Ss S).prod port_poly)

theorem survey_poly (k : Nat) : ComputableInPolyTime (survey k) Ss Es :=
  mapWithInput (f := fun qs q => (q,inspect k qs q)) (AutarkyProfile.dedup_poly S)
    ((snd Ss S).prod (inspect_poly k))

theorem summarize_poly : ComputableInPolyTime summarize E S := by
  let m := snd E M
  let units := (map (cons' (id' (encIn := L)) (const (encOut := R) []))).comp m.snd'
  have pinQuery : ComputableInPolyTime (fun p : Offer × Message => attach ([],[]) p.2.2)
      (encPair E M) S :=
    ((const (encOut := G) []).prod units).of_enc_eq (fun _ => by simp [attach,Function.comp_apply] <;> rfl)
  refine (optionElimWithInput (body := fun (_ : Offer) (msg : Message) =>
      if msg.1 then attach ([],[]) msg.2 else ([],[[]]))
    (snd S O) (fst S O) (m.fst'.ite' pinQuery (const ([],[[]])))).of_enc_eq ?_
  rintro ⟨q,_ | ⟨b,ps⟩⟩
  · rfl
  · cases b
    · rfl
    · simp [summarize,attach]

theorem pack_poly : ComputableInPolyTime Partition.pack Ss S := by
  let left := flatMapWithInput (f := fun (_ : List Query) q => q.1) id' (snd Ss S).fst'
  let right := flatMapWithInput (f := fun (_ : List Query) q => q.2) id' (snd Ss S).snd'
  exact left.prod right

theorem reduced_poly (k : Nat) : ComputableInPolyTime (reduced k) Ss S :=
  pack_poly.comp ((map summarize_poly).comp (survey_poly k))

theorem finish_poly (k : Nat) : ComputableInPolyTime (finish k) S Out :=
  (contains (snd G C) (const (encOut := R) [])).ite'
    (const (some false)) (Partition.solve_poly k)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Ss Out :=
  (finish_poly k).comp (reduced_poly k)

theorem solveRaw_poly (k : Nat) : ComputableInPolyTime (solveRaw k) Cs Out :=
  (solve_poly k).comp (map extract_poly)

theorem sameRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => sameRows p.1 p.2) (encPair C C) B := by
  let P := encPair C C
  let r := snd P R
  let p := fst P R
  let into := allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.contains r)
    (fst C C) (contains p.snd' r)
  let back := allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.1.contains r)
    (snd C C) (contains p.fst' r)
  exact bool_and' into back

theorem solveWith_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × List (CNF Nat) => solveWith k p.1 p.2) (encPair C Cs) Out :=
  (sameRows_poly.comp ((fst C Cs).prod ((flatten R).comp (snd C Cs)))).ite'
    ((solveRaw_poly k).comp (snd C Cs)) (const none)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch
