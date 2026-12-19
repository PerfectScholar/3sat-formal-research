import ResidualChoiceBundlePairClosure
import ResidualChoiceBundleSupportNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Interface (Cell)

private abbrev G := encPair encUnary (encOption encUnary)
private abbrev C := encSum encNat encVertex
private abbrev B := encList C
private abbrev M := encList B
private abbrev A := encPair G M
private abbrev F := encFamily
private abbrev O := encPair G B
private abbrev OS := encList O
private abbrev L := encPair O O
private abbrev LS := encList L
abbrev encBoard := encPair F LS
private abbrev Boards := encList encBoard

theorem offers_poly : ComputableInPolyTime offers A OS :=
  mapWithInput (f := fun (a : Cell) (b : Bundle) => (a.1,b)) (snd G M)
    ((fst A B).fst'.prod (snd A B))

private theorem pairTo_poly : ComputableInPolyTime (fun p : Offer × Cell => pairTo p.1 p.2)
    (encPair O A) LS := by
  let input := encPair O A
  let p := fst input O
  let d := snd input O
  have compatible := Support.compatible_poly.comp (p.fst'.snd'.prod d.snd')
  have eligible := filterWithInput (test := fun (p : Offer × Cell) (d : Offer) => Support.compatible p.1.2 d.2)
    (offers_poly.comp (snd O A)) compatible
  have build := mapWithInput (f := fun (p : Offer × Cell) d => (p.1,d)) eligible (p.fst'.prod d)
  exact ComputableInPolyTime.ite (beq (fst O A).fst' (snd O A).fst')
    (const []) build

theorem initial_poly : ComputableInPolyTime initial F LS := by
  let input := encPair F A
  let ctx := fst input O
  let pairCtx := fst (encPair input O) A
  let d := snd (encPair input O) A
  have addLinks := pairTo_poly.comp (pairCtx.snd'.prod d)
  have thisOffer := flatMapWithInput (f := fun (p : (Family × Cell) × Offer) a => pairTo p.2 a)
    ctx.fst' addLinks
  have thisCell := flatMapWithInput
    (f := fun (p : Family × Cell) b => p.1.flatMap (pairTo b))
    (offers_poly.comp (snd F A)) thisOffer
  exact flatMapWithInput
    (f := fun (cells : Family) a => (offers a).flatMap (fun b => cells.flatMap (pairTo b))) id' thisCell

theorem extends_poly : ComputableInPolyTime
    (fun p : (Links × Link) × Cell => extendsThrough p.1.1 p.1.2 p.2)
    (encPair (encPair LS L) A) encBool := by
  let input := encPair (encPair LS L) A
  let relation := fst LS L
  let p := fst (encPair LS L) A
  let a := snd (encPair LS L) A
  have sameA := beq a.fst' p.snd'.fst'.fst'
  have sameB := beq a.fst' p.snd'.snd'.fst'
  let ctx := fst input O
  let b := snd input O
  let links := relation.comp ctx.fst'
  have left := contains links (ctx.fst'.snd'.fst'.prod b)
  have right := contains links (ctx.fst'.snd'.snd'.prod b)
  have through := anyWithInput
    (test := fun (p : (Links × Link) × Cell) d => p.1.1.contains (p.1.2.1,d) && p.1.1.contains (p.1.2.2,d))
    (offers_poly.comp a) (bool_and' left right)
  exact bool_or' (bool_or' sameA sameB) through

theorem prune_poly : ComputableInPolyTime (fun board : Board => prune board.1 board.2)
    encBoard LS := by
  let ctx := fst encBoard L
  let env := encPair encBoard L
  let p := fst env A
  let a := snd env A
  have localTest := extends_poly.comp ((p.fst'.snd'.prod p.snd').prod a)
  have every := allWith
    (test := fun p : (Board × Link) × Cell => extendsThrough p.1.1.2 p.1.2 p.2)
    localTest id' ctx.fst'
  exact filterWithInput (test := fun (board : Board) e => board.1.all (extendsThrough board.2 e))
    (snd F LS) every

theorem step_poly : ComputableInPolyTime step encBoard encBoard :=
  (fst F LS).prod prune_poly

theorem reduce_poly : ComputableInPolyTime reduce encBoard encBoard := by
  have count : ComputableInPolyTime (fun board : Board => board.2.length) encBoard encUnary := by
    fun_prop
  have bound : PolyBounded (fun board : Board => (encBoard board).length)
      (fun board : Board => (encBoard board).length) := (id' (encIn := encBoard)).polyBounded_length
  refine iterate (step := step) count (id' (encIn := encBoard)) step_poly bound (fun board n _ => ?_)
  have sub := length_encList_sublist L (iterate_sublist board n)
  simp only [encBoard,length_encPair,iterate_fst]
  exact Nat.add_le_add_left sub _

theorem close_poly : ComputableInPolyTime close F encBoard :=
  ComputableInPolyTime.comp' (f := reduce) (g := fun cells => (cells,initial cells))
    reduce_poly ((id' (encIn := F)).prod initial_poly)

private theorem pairLive_poly : ComputableInPolyTime
    (fun p : (Links × Cell) × Cell => pairLive p.1.1 p.1.2 p.2)
    (encPair (encPair LS A) A) encBool := by
  let input := encPair (encPair LS A) A
  let base := fst (encPair LS A) A
  let a := base.snd'
  let b := snd (encPair LS A) A
  have same := beq a.fst' b.fst'
  let ctx := fst input O
  let env := encPair input O
  let p := fst env O
  let d := snd env O
  have existsB := anyWithInput (test := fun (p : ((Links × Cell) × Cell) × Offer) d =>
      p.1.1.1.contains (p.2,d))
    (offers_poly.comp ctx.snd') (contains p.fst'.fst'.fst' (p.snd'.prod d))
  have existsA := anyWithInput (test := fun (p : (Links × Cell) × Cell) e =>
      (offers p.2).any (fun d => p.1.1.contains (e,d))) (offers_poly.comp a) existsB
  exact bool_or' same existsA

theorem passes_poly : ComputableInPolyTime passes encBoard encBool := by
  let input := encPair encBoard A
  let p := fst encBoard A
  let a := snd encBoard A
  have nonempty : ComputableInPolyTime (fun p : Board × Cell => !p.2.2.isEmpty) input encBool := by
    fun_prop
  let ctx := fst input A
  let b := snd input A
  have check := pairLive_poly.comp ((ctx.fst'.snd'.prod ctx.snd').prod b)
  have every := allWith (test := fun p : (Board × Cell) × Cell => pairLive p.1.1.2 p.1.2 p.2)
    check id' p.fst'
  exact allWith (test := fun p : Board × Cell => !p.2.2.isEmpty && p.1.1.all (pairLive p.1.2 p.2))
    (bool_and' nonempty every) id' (fst F LS)

def prepare (cells : Family) : List Board := (Support.split cells).map close

theorem prepare_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable cells ↔ ∀ board ∈ prepare cells, Satisfies board.1 board.2 := by
  rw [Support.split_exact unique]
  constructor
  · intro all board seen
    obtain ⟨block,found,rfl⟩ := List.mem_map.mp seen
    exact (close_satisfies block).mpr (all block found)
  · intro all block found
    exact (close_satisfies block).mp (all (close block) (List.mem_map_of_mem found))

theorem prepare_poly : ComputableInPolyTime prepare F Boards :=
  (ComputableInPolyTime.map close_poly).comp Support.split_poly

theorem fromThreeSAT_prepare_exact (f : CNF Nat) :
    f ∈ ThreeSAT ↔ ∀ board ∈ prepare (family (HallProbe.Induced.fromThreeSAT f)), Satisfies board.1 board.2 := by
  have unique : ((family (HallProbe.Induced.fromThreeSAT f)).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup (HallProbe.Induced.fromThreeSAT f)
  exact (BundleSelection.fromThreeSAT_exact f).trans (prepare_exact unique)

theorem fromThreeSAT_reject {f : CNF Nat} {board : Board}
    (listed : board ∈ prepare (family (HallProbe.Induced.fromThreeSAT f)))
    (no : passes board = false) : f ∉ ThreeSAT :=
  fun yes => Bool.false_ne_true (no.symm.trans
    (passes_of_satisfies ((fromThreeSAT_prepare_exact f).mp yes board listed)))

set_option maxHeartbeats 900000 in
theorem fromThreeSAT_prepare_poly :
    ComputableInPolyTime (fun f : CNF Nat => prepare (family (HallProbe.Induced.fromThreeSAT f))) encCNF Boards := by
  have build : ComputableInPolyTime (fun f : CNF Nat => family (HallProbe.Induced.fromThreeSAT f)) encCNF F :=
    ComputableInPolyTime.comp' (f := family) (g := HallProbe.Induced.fromThreeSAT)
      family_poly HallProbe.Induced.fromThreeSAT_poly
  exact ComputableInPolyTime.comp' (f := prepare) (g := fun f => family (HallProbe.Induced.fromThreeSAT f))
    prepare_poly build

set_option maxHeartbeats 900000 in
theorem P_eq_NP_of_generated_board_decider (solve : Board → Bool)
    (cost : ComputableInPolyTime solve encBoard encBool)
    (correct : ∀ f : CNF Nat, ∀ board ∈ prepare (family (HallProbe.Induced.fromThreeSAT f)),
      solve board = true ↔ Satisfies board.1 board.2)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have check : ComputableInPolyTime (fun boards : List Board => boards.all solve) Boards encBool :=
    allWith (test := fun p : List Board × Board => solve p.2)
      (cost.comp (snd Boards encBoard)) id' id'
  let build (f : CNF Nat) := prepare (family (HallProbe.Induced.fromThreeSAT f))
  have machine : ComputableInPolyTime (fun f => (build f).all solve) encCNF encBool :=
    ComputableInPolyTime.comp' (f := fun boards => boards.all solve) (g := build)
      check fromThreeSAT_prepare_poly
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun f => (build f).all solve,machine,fun f => ?_⟩
  change f ∈ ThreeSAT ↔ (prepare (family (HallProbe.Induced.fromThreeSAT f))).all solve = true
  rw [List.all_eq_true,fromThreeSAT_prepare_exact f]
  exact ⟨fun h board hb => (correct f board hb).mpr (h board hb),
    fun h board hb => (correct f board hb).mp (h board hb)⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure
