import ResidualSignedIncidenceProjection

namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel)

set_option maxHeartbeats 1050000

private abbrev N := encNat
private abbrev K := encList N
private abbrev Z := encList K
private abbrev C := encCNF
private abbrev Q := Trim.encQuery
private abbrev S := encPair K Z

private theorem atSeed_poly : ComputableInPolyTime
    (fun p : Trim.Query × Nat => atSeed p.1 p.2) (encPair Q N) K := by
  let ctx := encPair Q N
  let input := fst ctx N
  let v := snd ctx N
  have reach := ProjectionWidth.RelativeBorder.Search.reach_poly.comp input
  exact filterWithInput (test := fun (p : Trim.Query × Nat) w => (Blocks.reach (fuel p.1) p.1 p.2).contains w)
    (Blocks.active_poly.comp (fst Q N)) (contains reach v)

private theorem tick_poly : ComputableInPolyTime (fun p : Trim.Query × State => tick p.1 p.2) (encPair Q S) S := by
  let state := snd Q S
  let todo := state.fst'
  let done := state.snd'
  let first := listHeadDWithInput todo (const 0)
  let block := atSeed_poly.comp ((fst Q S).prod first)
  let rest := (listTail N).comp todo
  let frame := encPair K K
  have still : ComputableInPolyTime (fun p : (Names × Names) × Nat => !p.1.2.contains p.2)
      (encPair frame N) encBool := bool_not.comp (contains (fst frame N).snd' (snd frame N))
  have prune := filterWithInput (test := fun (p : Names × Names) w => !p.2.contains w) (fst K K) still
  have update := (prune.comp (rest.prod block)).prod (cons' block done)
  exact (((listIsEmpty' N).comp todo).ite state update).of_enc_eq
    (fun p => by rcases p with ⟨q,⟨_ | ⟨v,vs⟩,found⟩⟩ <;> rfl)

private theorem tick_size (q : Trim.Query) (s : State) :
    (S (tick q s)).length ≤ (S s).length + (2*(K (Blocks.active q)).length+1) := by
  obtain ⟨todo,done⟩ := s
  cases todo with
  | nil => exact Nat.le_add_right _ _
  | cons v rest =>
    let b := atSeed q v
    have block : (K b).length ≤ (K (Blocks.active q)).length :=
      length_encList_sublist N List.filter_sublist
    have pending : (K (rest.filter (fun w => !b.contains w))).length ≤ (K (v::rest)).length :=
      length_encList_sublist N ((List.filter_sublist (l := rest)).trans (List.sublist_cons_self v rest))
    change (S (rest.filter (fun w => !b.contains w), b :: done)).length ≤
      (S (v :: rest,done)).length + (2*(K (Blocks.active q)).length+1)
    have added : (Z (b :: done)).length = (Z done).length + 2*(K b).length+1 := by
      simp only [Z,length_encList,List.map_cons,List.sum_cons]
      omega
    simp only [S,length_encPair,added]
    omega

theorem discover_poly : ComputableInPolyTime discover Q Z := by
  have initial : ComputableInPolyTime (fun q : Trim.Query => (Blocks.active q,([] : List Names))) Q S :=
    Blocks.active_poly.prod (const [])
  have steps := (length_list N).comp Blocks.active_poly
  have size := (PolyBounded.const 2).mul Blocks.active_poly.polyBounded_length |>.add (PolyBounded.const 1)
  have loop := iterateWith_of_bounded_growth (step := tick) id' steps initial tick_poly size tick_size
  exact ((snd K Z).comp loop).of_enc_eq (fun _ => by unfold discover fuel; rfl)

attribute [local irreducible] Component.project discover in
theorem pieces_poly : ComputableInPolyTime pieces Q C := by
  let src := fst Q K
  let part := snd Q K
  have rows := localRows_poly.comp (src.fst'.prod part)
  have summary : ComputableInPolyTime (fun p : Trim.Query × Names =>
      Component.project (localRows p.1.1 p.2) p.2) (encPair Q K) C :=
    Component.project_poly.comp (rows.prod part)
  have build := flatMapWithInput (f := fun (q : Trim.Query) b => Component.project (localRows q.1 b) b)
    discover_poly summary
  exact build.of_enc_eq (fun q => by unfold pieces; rfl)

theorem compile_with_poly : ComputableInPolyTime compileWith Q C :=
  (listAppend' Trim.header_poly pieces_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] Trim.header pieces SignedIncidence.inside in
theorem compile_poly : ComputableInPolyTime compile C C :=
  ((listAppend' Trim.header_poly pieces_poly).comp ((id' (encIn := C)).prod SignedIncidence.inside_poly)).of_enc_eq
    (fun f => by unfold compile query; rfl)

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
