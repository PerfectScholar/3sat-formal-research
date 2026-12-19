import ResidualWidePairSupport
import ResidualTwoWideBinaryClosureCachedNative
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.WidePairSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle Rows read recordRows)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows candidates denial)
open TwoWideBinaryClosure.Cached (Lit Family Support letters matrix pairs)

set_option maxHeartbeats 1750000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := GuardImplicationTable.encRows
private abbrev E := encPair L L
private abbrev G := encList E
private abbrev Ctx := encPair C R
private abbrev S := encPair Ctx G
private abbrev W := encPair B G
private abbrev P := encPair B S
private abbrev OB := encOption B

private theorem base_poly : ComputableInPolyTime base C C := filter (unary_le' (length_list L) (const 2))
private theorem wide_poly : ComputableInPolyTime wideRows C C := filter (unary_lt' (const 2) (length_list L))

private theorem letters_poly : ComputableInPolyTime letters C R :=
  (AutarkyProfile.dedup_poly L).comp (flatten L)

theorem prepare_poly : ComputableInPolyTime prepare C P := by
  let oracle := GuardImplicationTable.build_poly.comp base_poly
  have data : ComputableInPolyTime (fun f : CNF Nat =>
      (GuardImplicationTable.build (base f),wideRows f)) C (encPair O C) := oracle.prod wide_poly
  let wide := snd O C
  let scope := wide.prod (letters_poly.comp wide)
  have shared : ComputableInPolyTime (fun f : CNF Nat =>
      (GuardImplicationTable.build (base f),wideRows f,letters (wideRows f))) C (encPair O Ctx) :=
    ((fst O C).prod scope).comp data
  let o := fst O Ctx
  let p := snd O Ctx
  let alpha := p.snd'
  let table := TwoWideBinaryClosure.Cached.matrix_poly.comp (o.prod alpha)
  let edges := TwoWideBinaryClosure.Cached.pairs_poly.comp (table.prod (alpha.prod alpha))
  let initial := o.fst'.ite' (const (encOut := G) []) edges
  exact ((o.fst'.prod (p.prod initial)).comp shared).of_enc_eq (fun _ => rfl)

theorem adjacency_poly : ComputableInPolyTime (fun p : Clause Nat × Family => adjacency p.1 p.2)
    (encPair R G) D := by
  let args := encPair R G
  let root := encPair args L
  let fixed := fst root E
  let e := snd root E
  let kept := filterWithInput (test := fun (p : (Clause Nat × Family) × Lit) e => e.1 == p.2)
    (fst args L).snd' (beq e.fst' fixed.snd')
  have targets : ComputableInPolyTime (fun p : (Clause Nat × Family) × Lit =>
      (p.1.2.filter (fun (e : Support) => e.1 == p.2)).map Prod.snd) root R :=
    ((map (snd L L)).comp kept).of_enc_eq (fun _ => rfl)
  have rows := mapWithInput (f := fun (p : Clause Nat × Family) l =>
    (l,(p.2.filter (fun (e : Support) => e.1 == l)).map Prod.snd)) (fst R G) ((snd args L).prod targets)
  exact rows.of_enc_eq (fun _ => rfl)

private theorem commonInRow_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Clause Nat) × Clause Nat =>
      p.2.any fun l => p.1.1.contains l && p.1.2.contains l)
      (encPair (encPair R R) R) B := by
  let ctx := encPair (encPair R R) R
  let pair := (fst ctx L).fst'
  let l := snd ctx L
  exact anyWithInput (test := fun (p : (Clause Nat × Clause Nat) × Clause Nat) l =>
    p.1.1.contains l && p.1.2.contains l)
    (snd (encPair R R) R) (bool_and' (contains pair.fst' l) (contains pair.snd' l))

theorem backed_poly : ComputableInPolyTime (fun p : (CNF Nat × Rows) × Support => backed p.1.1 p.1.2 p.2)
    (encPair (encPair C D) E) B := by
  let ctx := encPair C D
  let clauseSet := (fst ctx E).fst'
  let ds := (fst ctx E).snd'
  let edge := snd ctx E
  let l := GuardImplicationTable.read_poly.comp (ds.prod edge.fst')
  let r := GuardImplicationTable.read_poly.comp (ds.prod edge.snd')
  let bank := encPair C (encPair R R)
  let attempt := commonInRow_poly.comp ((fst bank R).snd'.prod (snd bank R))
  let check := allWithInput (test := fun (p : CNF Nat × Clause Nat × Clause Nat) row =>
      row.any fun v => p.2.1.contains v && p.2.2.contains v)
    (fst C (encPair R R)) attempt
  exact (check.comp (clauseSet.prod (l.prod r))).of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime (fun p : Context × Family => step p.1 p.2) S G := by
  let ctx := fst Ctx G
  let edges := snd Ctx G
  let table := adjacency_poly.comp (ctx.snd'.prod edges)
  let shared := (ctx.fst'.prod table).prod edges
  let data := encPair (encPair C D) G
  let endpoint := snd data E
  let task := (fst data E).fst'
  let kept := filterWithInput (test := fun (p : (CNF Nat × Rows) × Family) e => backed p.1.1 p.1.2 e)
    (snd (encPair C D) G) (backed_poly.comp (task.prod endpoint))
  exact (kept.comp shared).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime (fun p : Context × Work => tick p.1 p.2) (encPair Ctx W) W := by
  let old := snd Ctx W
  let next := step_poly.comp ((fst Ctx W).prod old.snd')
  let compare := (beq (fst G G) (snd G G)).prod (fst G G)
  refine (old.fst'.ite' old (compare.comp (next.prod old.snd'))).of_enc_eq ?_
  rintro ⟨p,b,g⟩
  cases b <;> rfl

theorem close_poly : ComputableInPolyTime (fun p : Context × Family => close p.1 p.2) S G := by
  let fuel := (length_list E).comp (snd Ctx G)
  let init := (const (encOut := B) false).prod (snd Ctx G)
  have bounded (p : Context × Family) (w : Work) (h : w.2.Sublist p.2) :
      (W w).length ≤ (S p).length+3 := by
    have length := length_encList_sublist E h
    have flag : (B w.1).length = 1 := by cases w.1 <;> rfl
    change (encPair B G w).length ≤ (encPair Ctx G p).length+3
    rw [length_encPair,flag,length_encPair]
    change (G w.2).length ≤ (G p.2).length at length
    omega
  have machine := (iterateWith_spec (step := tick) (fst Ctx G) fuel init tick_poly
    (fun p _ w => w.2.Sublist p.2) (fun _ => List.Sublist.refl _)
    (fun p _ w _ h => (tick_sublist p.1 w).trans h)
    (size := fun p => (S p).length+3) (PolyBounded.self.add (.const 3))
    (fun p _ w _ h => bounded p w h)).1
  exact (snd B G).comp machine

theorem rowFits_poly : ComputableInPolyTime (fun p : Family × Clause Nat × Clause Nat => rowFits p.1 p.2.1 p.2.2)
    (encPair G (encPair R R)) B := by
  let data := encPair G (encPair R R)
  let fixed := encPair data L
  let root := fst fixed L
  let l := root.snd'
  let m := snd fixed L
  let test := contains root.fst'.fst' (l.prod m)
  have one := anyWithInput (test := fun (p : (Family × Clause Nat × Clause Nat) × Lit) m =>
    p.1.1.contains (p.2,m)) (fst data L).snd'.snd' test
  exact anyWithInput (test := fun (p : Family × Clause Nat × Clause Nat) l =>
    p.2.2.any fun m => p.1.contains (l,m)) (snd G (encPair R R)).fst' one

theorem misses_poly : ComputableInPolyTime (fun p : CNF Nat × Family => misses p.1 p.2) (encPair C G) B := by
  let frame := encPair C G
  let context := encPair frame R
  let left := fst context R
  let right := snd context R
  let test := rowFits_poly.comp (left.fst'.snd'.prod (left.snd'.prod right))
  have inner := anyWithInput (test := fun (p : (CNF Nat × Family) × Clause Nat) s =>
    !rowFits p.1.2 p.2 s) (fst frame R).fst' (bool_not.comp test)
  exact anyWithInput (test := fun (p : CNF Nat × Family) r => p.1.any fun s => !rowFits p.2 r s) (fst C G) inner

theorem rejects_poly : ComputableInPolyTime rejects C B := by
  let dead := fst B S
  let state := snd B S
  let check := misses_poly.comp (state.fst'.fst'.prod (close_poly.comp state))
  refine ((dead.ite' (const true) check).comp prepare_poly).of_enc_eq ?_
  intro f
  let p := prepare f
  let blocked := misses p.2.1.1 (close p.2.1 p.2.2)
  change B (p.1 || blocked) = B (if p.1 then true else blocked)
  cases p.1 <;> rfl

private theorem denial_poly : ComputableInPolyTime denial R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem sourceUnits_poly : ComputableInPolyTime sourceUnits C R := by
  let one := beq (length_list L) (const (encOut := encUnary) 1)
  exact (map (headD (encA := L) (0,false))).comp (filter one)

theorem unitPrep_poly : ComputableInPolyTime unitPrep C C :=
  SemanticSupport.FloodClosure.restrictList_poly.comp (id'.prod sourceUnits_poly)

theorem learns_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => learns p.1 p.2) (encPair C R) B := by
  let withDenial := (fst C R).prod (denial_poly.comp (snd C R))
  let restrict := SemanticSupport.FloodClosure.restrictList_poly.comp withDenial
  exact (rejects_poly.comp unitPrep_poly).comp restrict

theorem learned_poly : ComputableInPolyTime learned C C := by
  have deck : ComputableInPolyTime candidates C C :=
    (ConsequenceClosure.shortWords_poly L 2).comp GuardImplicationTable.vertices_poly
  exact filterWithInput (test := fun (f : CNF Nat) q => learns f q) deck learns_poly

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' learned_poly

theorem attempt_poly (k cap : Nat) : ComputableInPolyTime (attempt k cap) C OB := by
  let prior := TwoWideBinaryClosure.Cached.decideCNF_poly k cap
  exact (rejects_poly.ite' (const (some false)) (prior.comp enrich_poly)).of_enc_eq (fun _ => rfl)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let prior := TwoWideBinaryClosure.Cached.decideCNF_poly k cap
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (attempt_poly k cap) prior ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases attempt k cap f <;> rfl

end CanonicalResidual.WidePairSupport
