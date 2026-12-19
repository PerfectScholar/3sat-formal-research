import ResidualSignedChoiceHallQuotientScan

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows encRows)

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev V := encList N
private abbrev A := encList V
private abbrev Q := encPair U A
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev Member := encPair N V
private abbrev Members := encList Member
private abbrev Block := encPair N (encPair U B)
private abbrev Store := encList Block
private abbrev R := encRows
private abbrev H := encPair Q R
abbrev encSummary : Summary ↪ List Bool := encPair L (encPair Store B)

private theorem range_poly : ComputableInPolyTime (fun g : RowGraph => List.range g.1) Q V :=
  ((map unary_to_binary).comp (unary_range' (fst U A))).of_enc_eq (fun _ => by simp)

theorem membershipTable_poly :
    ComputableInPolyTime (fun p : RowGraph × Rows => membershipTable p.1 p.2) H Members :=
  mapWithInput (f := fun (p : RowGraph × Rows) v => (v,nodes p.1 p.2 v))
    (range_poly.comp (fst Q R)) ((snd H N).prod nodes_poly)

private theorem head_poly : ComputableInPolyTime (fun p : Nat × List Nat => p.2.headD p.1) Member N := by
  have first := (ComputableInPolyTime.head? N).comp (snd N V)
  have replay := optionElimWithInput (body := fun (_ : Nat × List Nat) v => v) first (fst N V) (snd Member N)
  exact replay.of_enc_eq (fun ⟨_,xs⟩ => by cases xs <;> rfl)

theorem root_poly : ComputableInPolyTime isRoot Member B := beq head_poly (fst N V)

theorem labelEntry_poly : ComputableInPolyTime labelEntry Member E := (fst N V).prod head_poly

theorem blockEntry_poly : ComputableInPolyTime (fun p : List (List Nat) × (Nat × List Nat) => blockEntry p.1 p.2)
    (encPair A Member) Block := by
  let P := encPair A Member
  let body := snd A Member
  let candidate := snd P V
  have listed := filterWithInput (test := fun (p : List (List Nat) × (Nat × List Nat)) e => contained p.2.2 e)
    (fst A Member) (contained_poly.comp ((fst P V).snd'.snd'.prod candidate))
  have inside := (length_list V).comp listed
  have allowance := unary_sub' ((length_list N).comp body.snd') inside
  exact body.fst'.prod (allowance.prod (beq inside (const (encOut := U) 0)))

theorem summarize_poly : ComputableInPolyTime summarize Q encSummary := by
  have table := membershipTable_poly
  let P := encPair A Members
  have blocks := mapWithInput (f := fun (p : List (List Nat) × Memberships) row => blockEntry p.1 row)
    ((filter root_poly).comp (snd A Members)) (blockEntry_poly.comp ((fst P Member).fst'.prod (snd P Member)))
  have prepared : ComputableInPolyTime (fun p : RowGraph × Rows =>
      let members := membershipTable p.1 p.2
      (members.map labelEntry,(members.filter isRoot).map (blockEntry p.1.2),
        (List.range p.1.1).all (balanceCheck p.1 p.2))) H encSummary :=
    ((map labelEntry_poly).comp table).prod
    ((blocks.comp ((fst Q R).snd'.prod table)).prod
      (allWithInput (test := fun (p : RowGraph × Rows) v => balanceCheck p.1 p.2 v)
        (range_poly.comp (fst Q R)) balanceCheck_poly))
  have reach : ComputableInPolyTime (fun g : RowGraph => CyclicSupport.reachRows (graph g)) Q R :=
    CyclicSupport.reachRows_poly.comp RowComponents.graph_poly
  exact (prepared.comp ((id' (encIn := Q)).prod reach)).of_enc_eq (fun _ => rfl)

theorem readLabel_poly : ComputableInPolyTime (fun p : Labels × Nat => readLabel p.1 p.2) (encPair L N) N := by
  let P := encPair L N
  have found := findWithInput (test := fun (p : Labels × Nat) e => e.1 == p.2)
    (fst L N) (beq (snd P E).fst' (fst P E).snd')
  have extract := optionElimWithInput (body := fun (_ : Labels × Nat) e => e.2)
    found (snd L N) (snd P E).snd'
  refine extract.of_enc_eq ?_
  intro p
  cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [readLabel,h]

theorem labelsOn_poly : ComputableInPolyTime (fun p : Labels × List (List Nat) => labelsOn p.1 p.2) (encPair L A) A := by
  let P := encPair L A
  let K := encPair P V
  have lane := mapWithInput (f := fun (p : (Labels × List (List Nat)) × List Nat) v => readLabel p.1.1 v)
    (snd P V) (readLabel_poly.comp ((fst K N).fst'.fst'.prod (snd K N)))
  exact mapWithInput (f := fun (p : Labels × List (List Nat)) row => (row.map (readLabel p.1)).dedup)
    (snd L A) ((AutarkyProfile.dedup_poly N).comp lane)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
