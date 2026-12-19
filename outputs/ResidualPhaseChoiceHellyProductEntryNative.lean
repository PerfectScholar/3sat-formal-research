import ResidualPhaseChoiceHellyProductEntryCoverage

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice Domain State)
open BinaryAffine (Lit)
open Anchored (Data)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R U
private abbrev G := encList D
private abbrev V := encPair U L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev Vs := encList V
private abbrev S := encPair G T
private abbrev F := XORSAT.encoding
private abbrev J := encPair F C
private abbrev W := encPair V E
private abbrev Z := encPair L (encPair L L)

set_option maxHeartbeats 750000
set_option maxRecDepth 4500
attribute [local irreducible] ComputableInPolyTime

private theorem pair_poly : ComputableInPolyTime (fun p : Nat × Nat => Nat.pair p.1 p.2) (encPair N N) N := by
  let a := fst N N
  let b := snd N N
  have less := binary_add' (binary_mul' b b) a
  have more := binary_add' (binary_add' (binary_mul' a a) a) b
  exact ((binary_lt' a b).ite less more).of_enc_eq (fun p => by by_cases h : p.1 < p.2 <;> simp [Nat.pair,h])

theorem key_poly : ComputableInPolyTime key V N := by
  let a := unary_to_binary.comp (fst U L)
  let fields := snd U L
  let pair := pair_poly.comp (a.prod fields.fst')
  let bit := fields.snd'.ite (const (encOut := N) 2) (const 1)
  exact binary_add' (binary_mul' (const 2) pair) bit

private theorem lift_domain_poly : ComputableInPolyTime liftDomain D D := by
  let fields := fst D L
  let name := key_poly.comp (fields.snd'.prod (snd D L))
  have row := mapWithInput (f := fun (d : Domain) l => (key (ChoicePair.offer d l),true))
    (fst R U) (name.prod (const (encOut := B) true))
  exact row.prod (snd R U)

private theorem demand_row_poly : ComputableInPolyTime demandRow D (encAffineEquation N) := by
  let fields := fst D L
  let name := key_poly.comp (fields.snd'.prod (snd D L))
  have names := mapWithInput (f := fun (d : Domain) l => key (ChoicePair.offer d l)) (fst R U) name
  have vars := cons' (const (encOut := N) 0) (cons' (const 0) names)
  have pack : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
      (encPair (encList N) B) (encAffineEquation N) := by fun_prop
  exact pack.comp (vars.prod (const (encOut := B) true))

private theorem fits_poly : ComputableInPolyTime (fun p : CNF Nat × Lit × Choice => fits p.1 p.2.1 p.2.2)
    (encPair C (encPair L V)) B := by
  change ComputableInPolyTime _ (encPair (encList R) (encPair L V)) B
  let args := snd (encList R) (encPair L V)
  let w := args.fst'
  let a := args.snd'
  let row := listGetD_binary (encA := R) [] (fst (encList R) (encPair L V)) w.fst'
  have anchor := bool_or' w.snd' (bne (binary_add' w.fst' (const 1)) (unary_to_binary.comp a.fst'))
  have outside := bool_or' (bool_not.comp w.snd') (bool_not.comp (contains row a.snd'))
  exact ((unary_lt' a.fst' (const 4)).ite anchor outside).of_enc_eq (fun p => by
    by_cases h : p.2.2.1 < 4 <;> simp [fits,h])

private theorem rejects_poly : ComputableInPolyTime (fun p : CNF Nat × (Choice × Choice) => rejects p.1 p.2.1 p.2.2)
    (encPair C E) B := by
  let f := fst C E
  let a := (snd C E).fst'
  let b := (snd C E).snd'
  have left := fits_poly.comp (f.prod (a.snd'.prod b))
  have right := fits_poly.comp (f.prod (b.snd'.prod a))
  have different := bne a.fst' b.fst'
  have allow := (beq a.fst' (const 0)).ite left ((beq b.fst' (const 0)).ite right different)
  exact bool_and' different (bool_not.comp allow)

private theorem pair_denial_poly : ComputableInPolyTime (fun p : Choice × Choice => [(key p.1,false),(key p.2,false)]) E R := by
  let left := (key_poly.comp (fst V V)).prod (const (encOut := B) false)
  let right := (key_poly.comp (snd V V)).prod (const (encOut := B) false)
  exact cons' left (cons' right (const (encOut := R) []))

private theorem negative_pairs_poly : ComputableInPolyTime negativePairs C C := by
  let H := encPair C Vs
  let u := fst (encPair H V) V
  let b := snd (encPair H V) V
  have gate := rejects_poly.comp (u.fst'.fst'.prod (u.snd'.prod b))
  have keep := filterWithInput (test := fun (p : (CNF Nat × List Choice) × Choice) b => rejects p.1.1 p.2 b)
    (fst H V).snd' gate
  have each := mapWithInput (f := fun (p : (CNF Nat × List Choice) × Choice) b => [(key p.2,false),(key b,false)])
    keep (pair_denial_poly.comp (u.snd'.prod b))
  have all := flatMapWithInput (f := fun (p : CNF Nat × List Choice) a =>
    (p.2.filter (rejects p.1 a)).map (fun b => [(key a,false),(key b,false)])) (snd C Vs) each
  exact all.comp (id'.prod (ChoicePair.options_poly.comp Barrier.state_poly.fst'))

theorem job_poly : ComputableInPolyTime job encCNF J := by
  have demands := (map demand_row_poly).comp Barrier.state_poly.fst'
  exact demands.prod (cons' (const (encOut := R) [(0,false)]) negative_pairs_poly)

attribute [local irreducible] BinaryAffine.summary DemandRadius.names DemandRadius.rows ChoicePair.start

theorem shared_poly : ComputableInPolyTime shared encCNF C := by
  have run := BinaryAffine.summary_poly.comp (job_poly.snd'.prod (DemandRadius.names_poly.comp job_poly))
  exact run.of_enc_eq (fun _ => by simp only [Function.comp_apply,shared,job])

theorem compiled_poly : ComputableInPolyTime compiled encCNF C := by
  have run := DemandRadius.rows_poly.comp (job_poly.prod shared_poly)
  exact run.of_enc_eq (fun _ => by simp only [Function.comp_apply,compiled])

theorem initial_poly : ComputableInPolyTime initial encCNF S := by
  apply (ChoicePair.start_poly.comp (shared_poly.prod compiled_poly)).of_enc_eq
  intro f
  simp only [Function.comp_apply,initial,remaining_eq]

attribute [local irreducible] initial shared compiled ChoiceHelly.project ChoicePair.options

theorem initial_data_poly : ComputableInPolyTime initialData encCNF Barrier.encData := by
  have pivot := lift_domain_poly.comp ((headD (encA := D) (encL := G) ([],0)).comp Barrier.state_poly.fst')
  have oldPivot : ComputableInPolyTime (fun f : CNF Nat => liftDomain (Barrier.pivot f)) encCNF D := by
    exact pivot.of_enc_eq (fun _ => by simp only [Function.comp_apply,Barrier.state,Barrier.rows,List.headD_cons])
  let after := ChoiceHelly.project_poly.comp (initial_poly.prod oldPivot)
  exact (initial_poly.snd'.prod oldPivot).prod (after.snd'.prod (ChoicePair.options_poly.comp after.fst'))

theorem initial_query_poly : ComputableInPolyTime initialQuery encCNF Barrier.encData :=
  ShortTail.narrow_poly.comp ((Critical.trim_poly.comp initial_data_poly).prod
    (const (encOut := encPair W Z) (liftTriple anchors,liftWitnesses privateTriple)))

theorem reduce_entry_poly : ComputableInPolyTime reduceEntry encCNF Barrier.encData :=
  initial_query_poly.comp (padded_poly.comp legalize_poly)

theorem uncovered_entry_reduction : PolyTimeReducible encCNF Barrier.encData ThreeSAT Barrier.Uncovered :=
  ⟨reduceEntry,reduce_entry_poly,fun f => (reduce_entry_exact f).symm⟩

theorem entry_wide_poly : ComputableInPolyTime reduceAtEntry encCNF Barrier.encData :=
  MaximalSupports.compress_poly.comp reduce_entry_poly

theorem P_eq_NP_of_entry_wide_solver (solve : Data → Bool)
    (time : ComputableInPolyTime solve Barrier.encData encBool)
    (exactAtEntry : ∀ f, solve (reduceAtEntry f) = true ↔ AllCoherent (reduceAtEntry f))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !solve (reduceAtEntry f))
    (bool_not.comp (time.comp entry_wide_poly)) _ enc
  intro f
  rw [← entry_wide_exact f,← exactAtEntry f]
  cases solve (reduceAtEntry f) <;> simp

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry
