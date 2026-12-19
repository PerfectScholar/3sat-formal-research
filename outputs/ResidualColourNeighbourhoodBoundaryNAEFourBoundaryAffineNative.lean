import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineDecision
import ResidualAffineAbsorption

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoTerminal (Names outsideRows_poly)

set_option maxRecDepth 21000
set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E2 := encPair N N
private abbrev E3 := encPair N E2
private abbrev E := encPair N E3
private abbrev Q := encPair C E
private abbrev P := encPair B (encPair B B)
private abbrev Ps := encList P
private abbrev A := encPair P B
private abbrev As := encList A
private abbrev F := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev J := encPair M E
private abbrev O := encOption M

private theorem xor_poly {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (a : ComputableInPolyTime f enc B) (b : ComputableInPolyTime g enc B) :
    ComputableInPolyTime (fun x => f x ^^ g x) enc B :=
  bool_xor.comp (a.prod b)

private theorem scalar_poly :
    ComputableInPolyTime (fun p : Phase × Phase => scalar p.1 p.2) (encPair P P) B := by
  let a := fst P P
  let b := snd P P
  exact xor_poly (xor_poly (bool_and' a.fst' b.fst') (bool_and' a.snd'.fst' b.snd'.fst'))
    (bool_and' a.snd'.snd' b.snd'.snd')

private theorem accepts_poly :
    ComputableInPolyTime (fun p : Spec × Phase => accepts p.1 p.2) (encPair A P) B := by
  let pair := fst A P
  let value := scalar_poly.comp (pair.fst'.prod (snd A P))
  have code := beq value pair.snd'
  exact code.of_enc_eq (fun _ => by simp [accepts])

private theorem consequences_poly : ComputableInPolyTime consequences Ps As := by
  let arg := fst Ps A
  let row := snd Ps A
  let ctx := fst (encPair Ps A) P
  let bit := snd (encPair Ps A) P
  let entailed := allWithInput (test := fun (p : List Phase × Spec) b => accepts p.2 b) arg
    (accepts_poly.comp (ctx.snd'.prod bit))
  let informative := bool_not.comp (beq row (const (zeroForm,false)))
  have out := filterWithInput (test := fun (bs : List Phase) (r : Spec) => r != (zeroForm,false) && bs.all (accepts r))
    (const (encIn := Ps) (encOut := As) rowCatalogue) (bool_and' informative entailed)
  exact out.of_enc_eq (fun _ => by simp [consequences])

private theorem permits_all_poly :
    ComputableInPolyTime (fun d : List Spec × Phase => permitsAll d.1 d.2) (encPair As P) B := by
  let ctx := fst (encPair As P) A
  let e := snd (encPair As P) A
  exact allWithInput (fst As P) (accepts_poly.comp (e.prod ctx.snd'))

private theorem exact_table_poly :
    ComputableInPolyTime (fun d : List Phase × List Spec => exactTable d.1 d.2) (encPair Ps As) B := by
  let x := fst (encPair Ps As) P
  let b := snd (encPair Ps As) P
  let left := permits_all_poly.comp (x.snd'.prod b)
  let right := contains (encA := P) x.fst' b
  have code := allWithInput
    (test := fun (d : List Phase × List Spec) b => permitsAll d.2 b == d.1.contains b)
    (const (encIn := encPair Ps As) (encOut := Ps) phases) (beq left right)
  exact code.of_enc_eq (fun _ => by simp [exactTable])

theorem decode_poly : ComputableInPolyTime decode Ps (encOption As) := by
  let opts := encOption As
  let ok := exact_table_poly.ite ((optionSome As).comp (snd Ps As)) (const (encOut := opts) none)
  let nonempty := ok.comp (id'.prod consequences_poly)
  have code := (listIsEmpty' P).ite (const (encOut := opts) (some [(zeroForm,true)])) nonempty
  exact code.of_enc_eq (fun _ => rfl)

private theorem terms_poly :
    ComputableInPolyTime (fun d : Pins × Phase => terms d.1 d.2) (encPair E P) K := by
  let p := fst E P
  let c := snd E P
  let total := xor_poly (xor_poly c.fst' c.snd'.fst') c.snd'.snd'
  let first := total.ite (cons' p.fst' (const [])) (const (encOut := K) [])
  let second := c.fst'.ite (cons' p.snd'.fst' (const [])) (const (encOut := K) [])
  let third := c.snd'.fst'.ite (cons' p.snd'.snd'.fst' (const [])) (const (encOut := K) [])
  let fourth := c.snd'.snd'.ite (cons' p.snd'.snd'.snd' (const [])) (const (encOut := K) [])
  exact listAppend' (listAppend' (listAppend' first second) third) fourth

private theorem render_poly :
    ComputableInPolyTime (fun d : Pins × List Spec => render d.1 d.2) (encPair E As) G := by
  let ctx := fst (encPair E As) A
  let row := snd (encPair E As) A
  let names := terms_poly.comp (ctx.fst'.prod row.fst')
  exact mapWithInput (snd E As) (encAffineEquation_mk_polyTime N names row.snd')

private theorem choose_poly : ComputableInPolyTime (fun d : Job => (d.1.2,d.2)) J Q :=
  (fst M E).snd'.prod (snd M E)

theorem pool_poly : ComputableInPolyTime pool J Ks := by
  let ctx := fst J K
  let x := fst (encPair J K) N
  let v := snd (encPair J K) N
  let labels := AffineRows.labels_poly.comp x.fst'.fst'.fst'
  have clear := allWithInput (test := fun (d : Job × Names) n => !((XORSAT.labels d.1.1.1).contains n))
    (snd J K) (bool_not.comp (contains (encA := N) labels v))
  exact filterWithInput (FourBoundary.selected_poly.comp choose_poly) clear

private theorem permits_poly (b : Phase) :
    ComputableInPolyTime (fun p : Query × List Names => permits p.1 p.2 b) (encPair Q Ks) B := by
  let ctx := fst (encPair Q Ks) K
  exact allWithInput (test := fun (p : Query × List Names) s => armAccepts p.1 s b)
    (snd Q Ks) ((FourBoundary.arm_accepts_poly b).comp (ctx.fst'.prod (snd (encPair Q Ks) K)))

private theorem table_poly :
    ComputableInPolyTime (fun p : Query × List Names => table p.1 p.2) (encPair Q Ks) Ps := by
  let H := encPair Q Ks
  let ctx := fst H P
  let b := snd H P
  let leaf (x y z : Bool) := (permits_poly (x,y,z)).comp ctx
  let low (x y : Bool) := b.snd'.snd'.ite (leaf x y true) (leaf x y false)
  let mid (x : Bool) := b.snd'.fst'.ite (low x true) (low x false)
  have read : ComputableInPolyTime (fun d : (Query × List Names) × Phase => permits d.1.1 d.1.2 d.2)
      (encPair H P) B :=
    (b.fst'.ite (mid true) (mid false)).of_enc_eq (fun d => by
      obtain ⟨x,y,z⟩ := d.2
      cases x <;> cases y <;> cases z <;> rfl)
  exact filterWithInput (const (encIn := H) (encOut := Ps) phases) read

private theorem ordered_poly : ComputableInPolyTime ordered E B := by
  let more := snd N E3
  exact bool_and' (bool_and' (binary_lt' (fst N E3) more.fst') (binary_lt' more.fst' more.snd'.fst'))
    (binary_lt' more.snd'.fst' more.snd'.snd')

private theorem install_poly :
    ComputableInPolyTime (fun d : (Job × List Names) × List Spec => install d.1.1 d.1.2 d.2)
      (encPair (encPair J Ks) As) M := by
  let ctx := fst (encPair J Ks) As
  let j := ctx.fst'
  let rows := snd (encPair J Ks) As
  let fresh := render_poly.comp (j.snd'.prod rows)
  let hidden := (AutarkyProfile.dedup_poly N).comp ((flatten N).comp ctx.snd')
  let outside := outsideRows_poly.comp (j.fst'.snd'.prod hidden)
  exact (listAppend' j.fst'.fst' fresh).prod outside

theorem inspect_poly : ComputableInPolyTime inspect J O := by
  let j := fst J Ks
  let ns := snd J Ks
  let setup := (choose_poly.comp j).prod ns
  let scanned := table_poly.comp setup
  let result := optionMapWithInput (f := fun (d : Job × List Names) rows => install d.1 d.2 rows)
    (decode_poly.comp scanned) install_poly
  let ready := bool_and' (ordered_poly.comp j.snd') (bool_not.comp ((listIsEmpty' K).comp ns))
  have code := (ready.ite result (const none)).comp (id'.prod pool_poly)
  exact code.of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime step M O :=
  findSome_poly (offer := fun s p => inspect (s,p)) (quadruples_poly.comp (snd G C)) inspect_poly

private theorem tick_poly : ComputableInPolyTime tick M M :=
  optionGetDWithInput step_poly id'

private structure Bounds (f : Formula) (k : Nat) (s : Board) : Prop where
  rest : List.Sublist s.2 f
  count : s.1.length ≤ 16*k
  each : ∀ e ∈ s.1,e.vars.length ≤ 4 ∧ e.vars ⊆ f.vars

private theorem initial (f : Formula) : Bounds f 0 ([],f) := ⟨List.Sublist.refl _,by simp,by simp⟩

private theorem next {f : Formula} {k : Nat} {s : Board} (prior : Bounds f k s) :
    Bounds f (k+1) (tick s) := by
  cases found : step s with
  | none =>
    simpa only [tick,found,Option.getD_none] using
      (show Bounds f (k+1) s from ⟨prior.rest,by have n := prior.count; omega,prior.each⟩)
  | some t =>
    obtain ⟨sub,_,added,eq,count,each⟩ := step_size found
    have total : t.1.length ≤ 16*(k+1) := by
      rw [eq,List.length_append]
      have n := prior.count
      omega
    have bounded : Bounds f (k+1) t := by
      refine ⟨sub.trans prior.rest,total,fun e h => ?_⟩
      rw [eq] at h
      rcases List.mem_append.mp h with old | newRow
      · exact prior.each e old
      · have lift : s.2.vars ⊆ f.vars := (prior.rest.flatten.map Prod.fst).subset
        exact ⟨(each e newRow).1,List.Subset.trans (each e newRow).2 lift⟩
    simpa only [tick,found,Option.getD_some] using bounded

private def size (f : Formula) : Nat := (C f).length

private def limit (f : Formula) : Nat :=
  2*((16*size f)*(2*(16*size f+10)+1))+1+size f

private theorem limit_poly : PolyBounded (fun f => (C f).length) limit := by
  have n : PolyBounded (fun f : Formula => (C f).length) size := PolyBounded.self
  have row := ((PolyBounded.const 16).mul n).add (PolyBounded.const 10)
  have packed := ((PolyBounded.const 2).mul row).add (PolyBounded.const 1)
  exact ((((PolyBounded.const 2).mul (((PolyBounded.const 16).mul n).mul packed)).add
    (PolyBounded.const 1)).add n)

private theorem name_bits {f : Formula} {x : Nat} (live : x ∈ f.vars) : (N x).length ≤ size f := by
  obtain ⟨r,here,b,used⟩ := CNF.mem_vars.mp live
  have atLit : (N x).length ≤ ((encPair N B) (x,b)).length :=
    length_le_encPair_left N B (x,b)
  exact atLit.trans ((length_le_encList_of_mem (encPair N B) used).trans
    (length_le_encList_of_mem R here))

private theorem row_bits {f : Formula} {e : AffineEquation Nat} (small : e.vars.length ≤ 4)
    (named : e.vars ⊆ f.vars) : (F e).length ≤ 16*size f+10 := by
  have names := (length_encList_le N e.vars (fun _ h => name_bits (named h))).trans
    (Nat.mul_le_mul_right _ small)
  change (K e.vars).length ≤ 4*(2*size f+1) at names
  rw [encAffineEquation_apply,length_encPair]
  change 2*(K e.vars).length+2 ≤ _
  omega

private theorem limit_bound (f : Formula) (k : Nat) (s : Board) (enough : k ≤ f.length)
    (bounds : Bounds f k s) : (M s).length ≤ limit f := by
  have left : (G s.1).length ≤ (16*size f)*(2*(16*size f+10)+1) := by
    have fuel : k ≤ size f := enough.trans (length_le_length_encList R f)
    have maxCount := bounds.count.trans (Nat.mul_le_mul_left 16 fuel)
    exact (length_encList_le F s.1 (fun e h =>
      row_bits (bounds.each e h).1 (bounds.each e h).2)).trans (Nat.mul_le_mul_right _ maxCount)
  have right : (C s.2).length ≤ size f := length_encList_sublist R bounds.rest
  rw [length_encPair]
  unfold limit
  omega

theorem close_poly : ComputableInPolyTime close C M := by
  have starts : ComputableInPolyTime (fun f : Formula => (([] : XORSAT.System),f)) C M :=
    (const []).prod id'
  have loop := (iterate_spec (length_list R) starts tick_poly Bounds initial
    (fun _ _ _ _ h => next h) limit_poly limit_bound).1
  exact loop.of_enc_eq (fun f => congrArg M (run_agrees f.length ([],f)))

private theorem binary_poly : ComputableInPolyTime binaryRow R F := by
  let l := encPair N B
  let get (i : Nat) := listGetDWithInput (id' (encIn := R)) (const (encOut := encUnary) i) (0,false)
  let names := map (fst N B)
  let rhs := beq (get 0).snd' (get 1).snd'
  have ok := beq (length_list l) (const (encOut := encUnary) 2)
  have code := ok.ite (encAffineEquation_mk_polyTime N names rhs) (const (encOut := F) ⟨[],true⟩)
  exact code.of_enc_eq (fun _ => by simp [binaryRow])

theorem verdict_poly : ComputableInPolyTime verdict M (encOption B) := by
  let eqs := fst G C
  let f := snd G C
  have scan := allWithInput (test := fun (_ : Formula) (r : Row) => decide (r.length ≤ 2)) (id' (encIn := C))
    ((unary_le' (length_list (encPair N B)) (const 2)).comp (snd C R))
  have check : ComputableInPolyTime binaryInput C B := scan
  let small := check.comp f
  let combined := listAppend' eqs ((map binary_poly).comp f)
  let yes := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp combined)
  let no := (XORSAT.computableInPolyTime_solve.comp eqs).ite
    (const (encOut := encOption B) none) (const (some false))
  have code := small.ite yes no
  exact code.of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b) (verdict_poly.comp close_poly)
    FourBoundary.solve_poly ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : verdict (close f) <;> simp [solve,h])

#print axioms decode_poly
#print axioms pool_poly
#print axioms inspect_poly
#print axioms close_poly
#print axioms verdict_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine
