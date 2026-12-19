import ResidualPhaseChoiceHellyProductDistinctCoverage

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice Domain State)
open BinaryAffine (Lit)
open Anchored (Data)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_poly)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R U
private abbrev G := encList D
private abbrev V := encPair U L
private abbrev E := encPair V V
private abbrev S := encPair G (encList E)
private abbrev F := XORSAT.encoding
private abbrev J := encPair F C
private abbrev W := encPair V E
private abbrev Z := encPair L (encPair L L)

set_option maxHeartbeats 780000
set_option maxRecDepth 4800
attribute [local irreducible] ComputableInPolyTime

private theorem name_poly : ComputableInPolyTime (fun p : Nat × Nat => name p.1 p.2) (encPair N N) N :=
  binary_add' (binary_mul' (const 3) (fst N N)) (snd N N)

private theorem alias_lit_poly : ComputableInPolyTime (fun p : Lit × Nat => aliasLit p.1 p.2) (encPair L N) L :=
  (name_poly.comp ((fst L N).fst'.prod (snd L N))).prod (fst L N).snd'

private theorem copies_poly : ComputableInPolyTime copies V Ns := by
  have lift := name_poly.comp ((Entry.key_poly.comp (fst V N)).prod (snd V N))
  exact mapWithInput (f := fun a i => name (Entry.key a) i) (const (encOut := Ns) offsets) lift

private theorem words_poly : ComputableInPolyTime words D Ns := by
  have applyOffer : ComputableInPolyTime (fun p : Domain × Lit => ChoicePair.offer p.1 p.2) (encPair D L) V :=
    (fst D L).snd'.prod (snd D L)
  exact flatMapWithInput (f := fun d l => copies (ChoicePair.offer d l)) (fst R U) (copies_poly.comp applyOffer)

private theorem alias_domain_poly : ComputableInPolyTime aliasDomain D D := by
  have lits : ComputableInPolyTime (fun v : Nat => (v,true)) N L := id'.prod (const (encOut := B) true)
  exact ((map lits).comp words_poly).prod (snd R U)

private theorem demand_poly : ComputableInPolyTime demand D (encAffineEquation N) := by
  have pack : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
    (encPair Ns B) (encAffineEquation N) := by fun_prop
  exact pack.comp (words_poly.prod (const (encOut := B) true))

private theorem aliases_poly : ComputableInPolyTime aliases R C := by
  let H := encPair R N
  let firstLit := headD (encA := L) (encL := R) (0,false)
  let secondLit := firstLit.comp (listTail L)
  let n := length_list L
  have first := alias_lit_poly.comp ((firstLit.comp (fst R N)).prod (snd R N))
  have single := mapWithInput (f := fun (r : Clause Nat) i => [aliasLit (r.headD (0,false)) i]) (const (encOut := Ns) offsets)
    (cons' first (const (encOut := R) []))
  let fixedI := fst H N
  let nextJ := snd H N
  let lhs := first.comp fixedI
  let rhs := alias_lit_poly.comp ((secondLit.comp fixedI.fst').prod nextJ)
  have inner := mapWithInput (f := fun (p : Clause Nat × Nat) j =>
    [aliasLit (p.1.headD (0,false)) p.2,aliasLit (p.1.tail.headD (0,false)) j]) (const (encOut := Ns) offsets)
    (cons' lhs (cons' rhs (const (encOut := R) [])))
  have pair := flatMapWithInput (f := fun (r : Clause Nat) i => offsets.map (fun j =>
    [aliasLit (r.headD (0,false)) i,aliasLit (r.tail.headD (0,false)) j])) (const (encOut := Ns) offsets) inner
  have run := (beq n (const 1)).ite single ((beq n (const 2)).ite pair (const (encOut := C) []))
  refine run.of_enc_eq (fun r => ?_)
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> rfl

theorem job_poly : ComputableInPolyTime job encCNF J := by
  have extended : ComputableInPolyTime (fun f => Entry.base f) encCNF C := Entry.job_poly.snd'
  have rowsAlias := (flatMapWithInput (f := fun (_ : CNF Nat) row => aliases row) extended
    (aliases_poly.comp (snd C R)))
  have system := (map demand_poly).comp Barrier.state_poly.fst'
  exact system.prod rowsAlias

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

attribute [local irreducible] initial compiled shared ChoiceHelly.project ChoicePair.options

theorem initial_data_poly : ComputableInPolyTime initialData encCNF Barrier.encData := by
  have pivot := alias_domain_poly.comp ((headD (encA := D) (encL := G) ([],0)).comp Barrier.state_poly.fst')
  have lifted : ComputableInPolyTime (fun f : CNF Nat => aliasDomain (Barrier.pivot f)) encCNF D :=
    pivot.of_enc_eq (fun _ => by simp only [Function.comp_apply,Barrier.state,Barrier.rows,List.headD_cons])
  let after := ChoiceHelly.project_poly.comp (initial_poly.prod lifted)
  exact (initial_poly.snd'.prod lifted).prod (after.snd'.prod (ChoicePair.options_poly.comp after.fst'))

theorem initial_query_poly : ComputableInPolyTime initialQuery encCNF Barrier.encData :=
  ShortTail.narrow_poly.comp ((Critical.trim_poly.comp initial_data_poly).prod
    (const (encOut := encPair W Z) (mainAnchors,mainPrivate)))

theorem reduce_distinct_poly : ComputableInPolyTime reduceDistinct encCNF Barrier.encData :=
  MaximalSupports.compress_poly.comp (initial_query_poly.comp (padded_poly.comp legalize_poly))

theorem P_eq_NP_of_distinct_entry_solver (solve : Data → Bool)
    (time : ComputableInPolyTime solve Barrier.encData encBool)
    (exactOnImage : ∀ f, solve (reduceDistinct f) = true ↔ AllCoherent (reduceDistinct f))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !solve (reduceDistinct f))
    (bool_not.comp (time.comp reduce_distinct_poly)) _ enc
  intro f
  rw [← reduce_distinct_exact f,← exactOnImage f]
  cases solve (reduceDistinct f) <;> simp

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry
