import ResidualNAEQuadraticTwoSumCycleWords
import ResidualNAEQuadraticTwoSumChainProfileNative
import ResidualNAEQuadraticTwoSumMatchBlocksNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 780000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

abbrev sourceCode := encPair (encPair Match.rowsCode Match.layoutCode) Match.rosterCode
abbrev Source := (List Coupling × Layout) × List Key

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev E := encPair K K
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev C := encPair W L
private abbrev D := sourceCode
private abbrev F := encPair K Ks
private abbrev T := encPair (encPair C I) F

private theorem tails_poly : ComputableInPolyTime (tails (α := Key)) Ks (encList F) := by
  let Idx := encPair K U
  let src := fst Ks Idx
  let row := snd Ks Idx
  let later := listDropWithInput src (unary_add' row.snd' (const 1))
  exact mapWithInput (f := fun (xs : List Key) p => (p.1,xs.drop (p.2+1)))
    (zipIdx K) (row.fst'.prod later)

theorem rate_poly : ComputableInPolyTime (fun p : Layout × (Key × Key) =>
    rate p.1 p.2.1 p.2.2) (encPair L E) I := by
  let d := fst L E
  let q := snd L E
  let hitP := contains d.fst' q.fst'
  let hitQ := contains d.fst' q.snd'
  let cs := d.snd'
  exact hitP.ite (hitQ.ite cs.fst' cs.snd'.snd') (hitQ.ite cs.snd'.snd' cs.snd'.fst')

private theorem correction_poly : ComputableInPolyTime
    (fun p : (List Coupling × Layout) × (Key × Key) => Chain.edgeCorrection p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair C E) I := by
  let env := fst C E
  let pq := snd C E
  let weight := Match.bias_read_poly.comp (env.fst'.prod pq)
  let baseline := rate_poly.comp (env.snd'.prod pq)
  exact intBin_mul' (const 2) (intBin_sub' weight baseline)

private theorem close_weight_poly : ComputableInPolyTime (fun p : Source => closing p.1.1 p.1.2 p.2)
    D I := by
  let src := snd C Ks
  let env := fst C Ks
  let first := listHeadDWithInput src (const (encOut := K) (0,0))
  let last := listHeadDWithInput (listReverseWithInput src) (const (encOut := K) (0,0))
  let allowed := unary_le' (const 3) ((length_list K).comp src)
  have params : ComputableInPolyTime (fun p : Source => (p.1,
      (p.2.headD (0,0),p.2.reverse.headD (0,0)))) D (encPair C E) :=
    env.prod (first.prod last)
  have weight := ComputableInPolyTime.comp (encMid := encPair C E) correction_poly params
  refine (allowed.ite weight (const 0)).of_enc_eq ?_
  rintro ⟨⟨es,l⟩,ps⟩
  apply congrArg I
  match ps with
  | [] | [_] | [_,_] => simp [closing]
  | a::b::c::ps =>
    have last : (a::b::c::ps).reverse.head? = some ((a::b::c::ps).reverse.headD (0,0)) := by
      cases h : (a::b::c::ps).reverse with
      | nil => simp at h
      | cons x xs => rfl
    have h : 3 ≤ (a::b::c::ps).length := by simp
    rw [closing,ite_eq_left h,List.getLast?_eq_head?_reverse,last]
    simp [List.getLast?_cons]

private abbrev Job := ((List Coupling × Layout) × Int) × (Key × List Key)

private theorem next_poly : ComputableInPolyTime (fun p : Job =>
    if p.2.2.isEmpty then p.1.2 else Chain.edgeCorrection p.1.1.1 p.1.1.2 p.2.1 (p.2.2.headD p.2.1)) T I := by
  let row := snd (encPair C I) F
  let cfg := fst (encPair C I) F
  let first := listHeadDWithInput row.snd' row.fst'
  let nonempty := unary_lt' (const 0) ((length_list K).comp row.snd')
  have args : ComputableInPolyTime (fun p : Job => (p.1.1,(p.2.1,p.2.2.headD p.2.1))) T (encPair C E) :=
    cfg.fst'.prod (row.fst'.prod first)
  have weight := ComputableInPolyTime.comp (encMid := encPair C E) correction_poly args
  refine (nonempty.ite weight cfg.snd').of_enc_eq ?_
  rintro ⟨⟨⟨es,l⟩,w⟩,p,ps⟩
  apply congrArg I
  cases ps <;> simp

private theorem price_poly : ComputableInPolyTime (fun p : Job =>
    penalty p.1.1.1 p.2.1-rate p.1.1.2 p.2.1 p.2.1) T I := by
  let env := (fst (encPair C I) F).fst'
  let p := (snd (encPair C I) F).fst'
  let unary := intBin_mul' (const (-2)) (lock_poly.comp (env.fst'.prod p))
  let prior := rate_poly.comp (env.snd'.prod (p.prod p))
  exact (intBin_sub' unary prior).of_enc_eq (fun _ => rfl)

private theorem site_poly : ComputableInPolyTime (fun p : Job =>
    site p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) T Chain.siteCode := by
  let env := (fst (encPair C I) F).fst'
  let p := (snd (encPair C I) F).fst'
  have result := (contains env.snd'.fst' p).prod (price_poly.prod next_poly)
  refine result.of_enc_eq ?_
  rintro ⟨⟨⟨es,l⟩,w⟩,p,ps⟩
  apply congrArg Chain.siteCode
  cases ps <;> rfl

private theorem compile_poly : ComputableInPolyTime (fun p : Source =>
    sites p.1.1 p.1.2 (closing p.1.1 p.1.2 p.2) p.2) D Chain.sitesCode := by
  let original := fst D F
  let tail := snd D F
  let w := close_weight_poly.comp original
  let job := (original.fst'.prod w).prod tail
  exact mapWithInput (f := fun (p : Source) (k : Key × List Key) =>
    site p.1.1 p.1.2 (closing p.1.1 p.1.2 p.2) k.1 k.2) (tails_poly.comp (snd C Ks))
    (site_poly.comp job)

private abbrev S := Chain.spinCode
private abbrev B := encPair Chain.sitesCode S
private abbrev RunInput := List Chain.Site × Spin

private theorem run_poly : ComputableInPolyTime (fun p : RunInput =>
    Chain.table (Chain.indexing p.1.length) p.1 p.2) B Chain.profileCode := by
  let xs := fst Chain.sitesCode S
  let bound := (length_list Chain.siteCode).comp xs
  let marks := Chain.indexing_poly.comp bound
  have req : ComputableInPolyTime (fun p : RunInput => ((Chain.indexing p.1.length,p.1),p.2))
    B Chain.batchCode := (marks.prod xs).prod (snd Chain.sitesCode S)
  exact (ComputableInPolyTime.comp (encMid := Chain.batchCode) Chain.table_poly req).of_enc_eq (fun _ => rfl)

private theorem branch_poly : ComputableInPolyTime (fun p : RunInput => branch p.1 p.2) B encMenu := by
  let Row := encPair B Chain.cellCode
  let e := snd B Chain.cellCode
  let pin := (fst B Chain.cellCode).snd'
  let agree := beq e.fst'.snd' pin
  let carry := (((fst Row I).snd'.fst'.fst').prod (snd Row I))
  let emit := cons' carry (const [])
  let candidate := optionElimWithInput (body := fun (p : RunInput × (Chain.State × Option Int)) (v : Int) =>
    [(p.2.1.1,v)]) e.snd' (const []) emit
  let chosen := agree.ite candidate (const [])
  have all := flatMapWithInput (f := fun (p : RunInput) (r : Chain.State × Option Int) =>
    if r.1.2 == p.2 then r.2.elim [] (fun v => [(r.1.1,v)]) else []) run_poly chosen
  refine all.of_enc_eq ?_
  intro p
  apply congrArg encMenu
  unfold branch
  rw [List.filterMap_eq_flatMap_toList]
  apply congrArg (fun f => (Chain.table (Chain.indexing p.1.length) p.1 p.2).flatMap f)
  funext row
  rcases row with ⟨⟨u,z⟩,v⟩
  by_cases h : z = p.2 <;> cases v <;> simp [h]

theorem menu_poly : ComputableInPolyTime menu Chain.sitesCode encMenu :=
  flatMapWithInput (f := fun (ps : List Chain.Site) (s : Spin) => branch ps s)
    (const (encOut := encList S) alphabet) branch_poly

theorem offers_poly : ComputableInPolyTime (fun p : Source => offers p.1.1 p.1.2 p.2) D encMenu :=
  menu_poly.comp compile_poly

#print axioms menu_poly
#print axioms offers_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle
