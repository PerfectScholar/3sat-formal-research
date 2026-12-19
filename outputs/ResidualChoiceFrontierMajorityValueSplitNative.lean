import ResidualChoiceFrontierMajorityValueSplitSync

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T

private theorem leftEnd_poly : ComputableInPolyTime leftEnd encNat T :=
  (cons' id' (const ([] : List Nat))).prod (const [[before],[escape]])

private theorem rightEnd_poly : ComputableInPolyTime rightEnd encNat T :=
  (cons' id' (const ([] : List Nat))).prod (const [[after],[escape]])

private theorem wire_poly :
    ComputableInPolyTime (fun p : Nat × Nat => wire p.1 p.2) (encPair encNat encNat) T :=
  (cons' (fst encNat encNat) (cons' (snd encNat encNat) (const ([] : List Nat)))).prod
    (const (wireRows.map Ties.word))

private theorem last_read (ns : List Nat) : ns.getD (ns.length-1) 0 = ns.getLastD 0 := by
  rw [List.getD_eq_getElem?_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]

theorem ladder_poly : ComputableInPolyTime ladder N F := by
  have first := listGetDWithInput (id' (encIn := N)) (const 0) 0
  have last := listGetDWithInput (id' (encIn := N)) (unary_sub' (length_list encNat) (const 1)) 0
  have pairs := (zip encNat encNat).comp (id'.prod (listDropWithInput (id' (encIn := N)) (const 1)))
  have middle := (map wire_poly).comp pairs
  have start := leftEnd_poly.comp first
  have final := cons' (rightEnd_poly.comp last) (const ([] : Network))
  have empty := beq (id' (encIn := N)) (const ([] : List Nat))
  refine (empty.ite (const [([],[])]) (cons' start (listAppend' middle final))).of_enc_eq ?_
  intro ns
  cases ns with
  | nil => rfl
  | cons u rest =>
    change F (leftEnd u :: chain u rest) =
      F (leftEnd u :: ((((u::rest).zip rest).map fun p => wire p.1 p.2) ++
        [rightEnd ((u::rest).getD ((u::rest).length-1) 0)]))
    rw [chain_zip,last_read]

def decideLadder (ns : List Nat) : Option Bool := Wide.decideWide (ladder ns)

theorem decideLadder_poly : ComputableInPolyTime decideLadder N (encOption encBool) :=
  Wide.decideWide_poly.comp ladder_poly

theorem decideLadder_nonempty (u : Nat) (rest : List Nat) : decideLadder (u::rest) = some true := by
  obtain ⟨b,h⟩ := (Wide.decideWide_total (ladder (u::rest))).mpr ⟨phaseRule,ladder_closed _⟩
  have bit := (Wide.decideWide_exact h).mpr (ladder_nonempty_sat u rest)
  unfold decideLadder
  rwa [bit] at h

theorem decideLadder_empty : decideLadder [] = some false := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
