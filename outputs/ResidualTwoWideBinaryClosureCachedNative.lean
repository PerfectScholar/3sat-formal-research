import ResidualTwoWideBinaryClosureCached
import ResidualTwoWideBinaryClosureNative

namespace CanonicalResidual.TwoWideBinaryClosure.Cached

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle Rows read recordRows)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1850000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev OB := encOption B
private abbrev P := encPair C (encPair C C)
private abbrev W := encPair B C
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := GuardImplicationTable.encRows
private abbrev E := encPair L L
private abbrev RR := encPair R R
private abbrev G := encList E
private abbrev K := encList G
private abbrev CacheBits := encPair O (encPair R K)
private abbrev H := encPair C C
private abbrev S := encPair P C

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem denial_poly : ComputableInPolyTime TwoClauseConsequences.denial R R := map negate_poly

private theorem letters_poly : ComputableInPolyTime letters C R :=
  (AutarkyProfile.dedup_poly L).comp (flatten L)

private theorem allNames_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => allNames p.1 p.2) H R := by
  let left := letters_poly.comp (fst C C)
  let right := (map negate_poly).comp ((flatten L).comp (snd C C))
  exact (AutarkyProfile.dedup_poly L).comp (listAppend' left right)

theorem matrix_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => matrix p.1 p.2) (encPair O R) D := by
  let root := encPair O R
  let outer := encPair root L
  let key := fst outer L
  let focus := key.fst'.fst'
  let related := ProjectedPins.Shared.compatible_poly.comp (focus.prod (key.snd'.prod (snd outer L)))
  let group := filterWithInput
    (test := fun (p : (Oracle × Clause Nat) × Lit) r => ProjectedPins.Shared.compatible p.1.1 p.2 r)
    (fst root L).snd' related
  let entry := (snd root L).prod group
  refine (mapWithInput
    (f := fun (p : Oracle × Clause Nat) l => (l,p.2.filter (ProjectedPins.Shared.compatible p.1 l)))
    (snd O R) entry).of_enc_eq (fun _ => rfl)

private theorem fromLetter_poly : ComputableInPolyTime
    (fun p : (Lit × Clause Nat) × Clause Nat =>
      (p.2.filter p.1.2.contains).map fun r => (p.1.1,r))
    (encPair (encPair L R) R) G := by
  let ctx := encPair (encPair L R) R
  let outer := (fst ctx L).fst'
  let chosen := filterWithInput
    (test := fun (p : (Lit × Clause Nat) × Clause Nat) r => p.1.2.contains r)
    (snd (encPair L R) R) (contains outer.snd' (snd ctx L))
  exact mapWithInput
    (f := fun (p : (Lit × Clause Nat) × Clause Nat) r => (p.1.1,r))
    chosen (outer.fst'.prod (snd ctx L))

theorem pairs_poly : ComputableInPolyTime (fun p : Rows × Clause Nat × Clause Nat => pairs p.1 p.2.1 p.2.2)
    (encPair D RR) G := by
  let ctx := encPair D RR
  let root := fst ctx L
  let letter := snd ctx L
  let neighbors := GuardImplicationTable.read_poly.comp (root.fst'.prod letter)
  let joined := (letter.prod neighbors).prod root.snd'.snd'
  exact flatMapWithInput
    (f := fun (p : Rows × Clause Nat × Clause Nat) l =>
      (p.2.2.filter (read p.1 l).contains).map fun r => (l,r))
    (snd D RR).fst' (fromLetter_poly.comp joined)

theorem families_poly : ComputableInPolyTime (fun p : Rows × CNF Nat => families p.1 p.2) (encPair D C) K := by
  let ctx := encPair D C
  let left := encPair ctx R
  let paired := fst left R
  let right := snd left R
  let family := pairs_poly.comp (paired.fst'.fst'.prod (paired.snd'.prod right))
  let inner := mapWithInput (f := fun (p : (Rows × CNF Nat) × Clause Nat) s => pairs p.1.1 p.2 s)
    (fst ctx R).snd' family
  let outer := flatMapWithInput (f := fun (p : Rows × CNF Nat) r => p.2.map (pairs p.1 r))
    (snd D C) inner
  exact ((AutarkyProfile.dedup_poly G).comp outer).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat × CNF Nat => compile p.1 p.2.1 p.2.2)
    (encPair O H) CacheBits := by
  let o := fst O H
  let frame := snd O H
  let names := allNames_poly.comp frame
  let table := matrix_poly.comp (o.prod names)
  have shared : ComputableInPolyTime (fun p : Oracle × CNF Nat × CNF Nat =>
      ((p.1.1,matrix p.1 (allNames p.2.1 p.2.2)),p.2.1)) (encPair O H) (encPair O C) :=
    (o.fst'.prod table).prod frame.fst'
  let cached := fst O C
  let wide := snd O C
  let alphabet := letters_poly.comp wide
  let grouped := families_poly.comp (cached.snd'.prod wide)
  exact ((cached.prod (alphabet.prod grouped)).comp shared).of_enc_eq (fun _ => rfl)

private theorem allIn_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.2.all p.1.contains)
    (encPair R R) B := by
  let ctx := encPair R R
  exact allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains l)
    (snd R R) (contains (fst ctx L).fst' (snd ctx L))

theorem checkPins_poly : ComputableInPolyTime (fun p : (Bool × Rows) × Clause Nat => checkPins p.1 p.2)
    (encPair O R) B := by
  let ctx := encPair O R
  let input := fst ctx L
  let chosen := snd ctx L
  let near := GuardImplicationTable.read_poly.comp (input.fst'.snd'.prod chosen)
  let all := allWithInput (test := fun (p : (Bool × Rows) × Clause Nat) l => p.2.all (read p.1.2 l).contains)
    (snd O R) (allIn_poly.comp (near.prod input.snd'))
  exact bool_and' (bool_not.comp (fst O R).fst') all

private theorem survivorsWith_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Clause Nat) × Lit => p.1.1.contains p.2 && p.1.2.all p.1.1.contains)
      (encPair (encPair R R) L) B := by
  let left := fst (encPair R R) L
  exact bool_and' (contains left.fst' (snd (encPair R R) L)) (allIn_poly.comp left)

theorem survives_poly : ComputableInPolyTime (fun p : (Rows × Clause Nat) × Lit => survives p.1.1 p.1.2 p.2)
    (encPair (encPair D R) L) B := by
  let root := fst (encPair D R) L
  let l := snd (encPair D R) L
  let near := GuardImplicationTable.read_poly.comp (root.fst'.prod l)
  exact survivorsWith_poly.comp ((near.prod root.snd').prod l)

theorem live_poly : ComputableInPolyTime (fun p : Rows × Clause Nat × Clause Nat => live p.1 p.2.1 p.2.2)
    (encPair D (encPair R R)) R := by
  let ctx := encPair D (encPair R R)
  let x := fst ctx L
  let env := x.fst'.prod x.snd'.snd'
  exact filterWithInput (test := fun (p : Rows × Clause Nat × Clause Nat) l => survives p.1 p.2.2 l)
    (snd D (encPair R R)).fst' (survives_poly.comp (env.prod (snd ctx L)))

theorem admits_poly : ComputableInPolyTime (fun p : Clause Nat × Family => admits p.1 p.2)
    (encPair R G) B := by
  let ctx := encPair R G
  let ls := (fst ctx E).fst'
  let e := snd ctx E
  exact anyWithInput (test := fun (p : Clause Nat × Family) e => p.1.contains e.1 && p.1.contains e.2)
    (snd R G) (bool_and' (contains ls e.fst') (contains ls e.snd'))

private theorem misses_poly : ComputableInPolyTime (fun p : Clause Nat × Families => p.2.any fun g => !admits p.1 g)
    (encPair R K) B := by
  let ctx := encPair R K
  let pair := (fst ctx G).fst'.prod (snd ctx G)
  exact anyWithInput (test := fun (p : Clause Nat × Families) g => !admits p.1 g)
    (snd R K) (bool_not.comp (admits_poly.comp pair))

theorem report_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => report p.1 p.2)
    (encPair CacheBits R) B := by
  let ctx := fst CacheBits R
  let pins := snd CacheBits R
  let test := checkPins_poly.comp (ctx.fst'.prod pins)
  let openLits := live_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.fst'.prod pins))
  let any := misses_poly.comp (openLits.prod ctx.snd'.snd')
  have withPins : ComputableInPolyTime (fun p : Cache × Clause Nat =>
      report p.1 p.2) (encPair CacheBits R) B := by
    refine ((test.ite' any (const false)).comp (ctx.prod (denial_poly.comp pins))).of_enc_eq ?_
    rintro ⟨data,q⟩
    let denied := TwoClauseConsequences.denial q
    let ok := checkPins data.1 denied
    let blocked := data.2.2.any fun g => !admits (live data.1.2 data.2.1 denied) g
    change B (ok && blocked) = B (if ok then blocked else false)
    cases ok <;> rfl
  exact withPins

private theorem frame_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => frame p.1 p.2) S C :=
  listAppend' (fst P C).fst' (snd P C)

theorem step_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => step p.1 p.2) S C := by
  let ctx := encPair O S
  let oracle := fst O S
  let prepared := (snd O S).fst'
  let old := (snd O S).snd'
  let pool := prepared.snd'.snd'
  let test := contains (fst ctx R).snd'.snd' (snd ctx R)
  let done := filterWithInput (test := fun (p : Oracle × (Problem × CNF Nat)) q => p.2.2.contains q) pool test
  let packed := compile_poly.comp (oracle.prod prepared.snd')
  let pass := encPair CacheBits H
  let head := fst pass R
  let candidate := snd pass R
  let found := report_poly.comp (head.fst'.prod candidate)
  let kept := contains head.snd'.fst' candidate
  let scan := filterWithInput
    (test := fun (p : Cache × CNF Nat × CNF Nat) q => p.2.1.contains q || report p.1 q)
    (snd CacheBits H).snd' (bool_or' kept found)
  let active := scan.comp (packed.prod (old.prod pool))
  let build := (GuardImplicationTable.build_poly.comp frame_poly).prod (id' (encIn := S))
  exact (((oracle.fst'.ite' done active).comp build)).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime (fun p : Problem × Work => tick p.1 p.2) (encPair P W) W := by
  let state := snd P W
  let finish := step_poly.comp ((fst P W).prod state.snd')
  have compare : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => (p.1 == p.2,p.1))
      (encPair C C) W := (beq (fst C C) (snd C C)).prod (fst C C)
  refine (state.fst'.ite' state (compare.comp (finish.prod state.snd'))).of_enc_eq ?_
  rintro ⟨p,b,rows⟩
  cases b <;> rfl

theorem close_poly : ComputableInPolyTime close P C := by
  let fuel := (length_list R).comp (snd C (encPair C C)).snd'
  let init := const (encIn := P) (encOut := W) (false,[])
  have initial (p : Problem) : Valid p (false,[]) := ⟨List.nil_sublist _,by simp⟩
  have bounded (p : Problem) (w : Work) (good : Valid p w) : (W w).length ≤ (P p).length+3 := by
    have facts := length_encList_sublist R good.1
    change (C w.2).length ≤ (C p.2.2).length at facts
    have flag : (B w.1).length = 1 := by cases w.1 <;> rfl
    change (encPair B C w).length ≤ (encPair C (encPair C C) p).length+3
    rw [length_encPair,flag,length_encPair,length_encPair]
    omega
  have loop := (iterateWith_spec (step := tick) (id' (encIn := P)) fuel init tick_poly
    (fun p _ w => Valid p w) initial
    (fun _ _ _ _ prior => tick_valid prior)
    (size := fun p => (P p).length+3) (PolyBounded.self.add (.const 3))
    (fun p _ w _ h => bounded p w h)).1
  exact (snd B C).comp loop

theorem tryClosed_poly (k cap : Nat) : ComputableInPolyTime (tryClosed k cap) C OB := by
  have ready : ComputableInPolyTime (fun f : CNF Nat => (prepare f,f)) C (encPair P C) :=
    prepare_poly.prod id'
  let p := fst P C
  let f := snd P C
  have work : ComputableInPolyTime (fun t : Problem × CNF Nat => (t.1,t.2,close t.1))
      (encPair P C) (encPair P H) := p.prod (f.prod (close_poly.comp p))
  exact ((finish_poly k cap).comp work).comp ready

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryClosed_poly k cap) (Prior.decideCNF_poly k cap)
    ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases tryClosed k cap f <;> rfl

end CanonicalResidual.TwoWideBinaryClosure.Cached
