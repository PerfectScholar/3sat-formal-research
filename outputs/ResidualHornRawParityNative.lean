import ResidualHornRawParityProjection

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open PositiveDefects.OrientedHorn (extract prepare)

set_option maxHeartbeats 2300000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev Q := encPair G C
private abbrev A := encPair E U
private abbrev V := encPair N U
private abbrev Row := encPair G A
private abbrev Step := encPair Row V
private abbrev D := encPair N (encPair N (encPair N B))

theorem even_poly : ComputableInPolyTime evenName N N :=
  binary_mul.comp ((const 2).prod (id' (encIn := N)))

private theorem stride_poly : ComputableInPolyTime stride G N := by
  let names := flatMapWithInput (f := fun (_ : Equations) (e : Eqn) => e.vars)
    (id' (encIn := G)) (encAffineEquation_vars_polyTime N (snd G E))
  exact unary_to_binary.comp (unary_add' ((length_list N).comp names) (const 1))

private theorem carry_poly : ComputableInPolyTime
    (fun p : Equations × (Nat × Nat) => carry p.1 p.2.1 p.2.2) (encPair G (encPair N N)) N := by
  let pair := snd G (encPair N N)
  let width := stride_poly.comp (fst G (encPair N N))
  let address := binary_add' (binary_mul.comp (pair.fst'.prod width)) pair.snd'
  exact binary_add' (even_poly.comp address) (const 1)

theorem ordinary_poly : ComputableInPolyTime ordinary C C :=
  map (map ((even_poly.comp (fst N B)).prod (snd N B)))

private theorem kit_poly : ComputableInPolyTime AffineCertificate.rows D C := by
  let x := fst N (encPair N (encPair N B))
  let yzb := snd N (encPair N (encPair N B))
  let bit := yzb.snd'.snd'
  have clause (a b negate : Bool) : ComputableInPolyTime (fun g : AffineCertificate.Gate =>
      [(g.1,a),(g.2.1,b),(g.2.2.1,if negate then !g.2.2.2 else g.2.2.2)]) D R := by
    have sign : ComputableInPolyTime (fun g : AffineCertificate.Gate =>
        if negate then !g.2.2.2 else g.2.2.2) D B := by
      cases negate
      · exact bit
      · exact bool_not.comp bit
    exact cons' (x.prod (const a)) (cons' (yzb.fst'.prod (const b))
      (cons' (yzb.snd'.fst'.prod sign) (const [])))
  exact cons' (clause true true false) (cons' (clause true false true)
    (cons' (clause false true true) (cons' (clause false false false) (const []))))

private theorem gate_poly : ComputableInPolyTime
    (fun p : (Equations × (Eqn × Nat)) × (Nat × Nat) => gate p.1.1 p.1.2.2 p.2) Step D := by
  let row := fst Row V
  let pos := snd Row V
  let idx := unary_to_binary.comp row.snd'.snd'
  let j := unary_to_binary.comp pos.snd'

  let old := carry_poly.comp (row.fst'.prod (idx.prod j))
  let next := carry_poly.comp (row.fst'.prod (idx.prod (binary_add' j (const 1))))
  exact (even_poly.comp pos.fst').prod (old.prod (next.prod (const (encOut := B) false)))

private theorem rowGates_poly : ComputableInPolyTime
    (fun p : Equations × (Eqn × Nat) => rowGates p.1 p.2) Row C := by
  let names := encAffineEquation_vars_polyTime N (snd G A).fst'
  exact flatMapWithInput
    (f := fun (p : Equations × (Eqn × Nat)) tag => AffineCertificate.rows (gate p.1 p.2.2 tag))
    ((zipIdx N).comp names) (kit_poly.comp gate_poly)

theorem gates_poly : ComputableInPolyTime gates G C :=
  flatMapWithInput (f := rowGates) (zipIdx E) rowGates_poly

private theorem rowPins_poly : ComputableInPolyTime
    (fun p : Equations × (Eqn × Nat) => rowPins p.1 p.2) Row C := by
  let F := fst G A
  let e := (snd G A).fst'
  let idx := unary_to_binary.comp (snd G A).snd'
  let names := encAffineEquation_vars_polyTime N e
  let len := unary_to_binary.comp ((length_list N).comp names)
  let start := carry_poly.comp (F.prod (idx.prod (const 0)))
  let stop := carry_poly.comp (F.prod (idx.prod len))
  let pin1 := cons' (start.prod (const (encOut := B) false)) (const ([] : Clause Nat))
  let pin2 := cons' (stop.prod (encAffineEquation_rhs_polyTime N e)) (const ([] : Clause Nat))
  exact cons' pin1 (cons' pin2 (const []))

theorem pins_poly : ComputableInPolyTime pins G C :=
  flatMapWithInput (f := rowPins) (zipIdx E) rowPins_poly

theorem raw_poly : ComputableInPolyTime raw Q C := by
  let F := fst G C
  exact listAppend' (gates_poly.comp F)
    (listAppend' (pins_poly.comp F) (ordinary_poly.comp (snd G C)))

def fromClique (q : CliqueInstance) : CNF Nat := raw (CliqueRows.encode q)

def rawParameter (f : CNF Nat) : Nat := CliqueRows.projectedRows (extract f)

theorem rawParameter_poly : ComputableInPolyTime rawParameter encCNF U :=
  ((length_list E).comp (fst G C)).comp
    (PositiveDefects.OrientedHorn.prepare_poly.comp PositiveDefects.OrientedHorn.extract_poly)

theorem fromClique_poly : ComputableInPolyTime fromClique encCliqueInstance encCNF :=
  raw_poly.comp CliqueRows.encode_poly

private theorem thin_fromClique (q : CliqueInstance) : Thin (CliqueRows.encode q).2 :=
  fun c hc => (CliqueRows.conflicts_negative q c hc).1

theorem fromClique_width (q : CliqueInstance) : ∀ c ∈ fromClique q,c.length ≤ 3 :=
  raw_width (thin_fromClique q)

theorem fromClique_exact (q : CliqueInstance) : q ∈ Clique ↔ fromClique q ∈ ThreeSAT := by
  change q ∈ Clique ↔ (∀ c ∈ fromClique q,c.length ≤ 3) ∧ (fromClique q).Satisfiable
  rw [and_iff_right (fromClique_width q),fromClique,raw_exact]
  exact (CliqueRows.encode_exact q).trans (and_iff_right (CliqueRows.conflicts_negative q))

theorem fromClique_parameter (q : CliqueInstance) : rawParameter (fromClique q) ≤ q.m :=
  (prepared_rows_bound (thin_fromClique q)).trans ((CliqueRows.row_parameter q).le.trans (min_le_left _ _))

theorem fromClique_horn (q : CliqueInstance) : (extract (fromClique q)).2.IsHorn := by
  apply remaining_horn (thin_fromClique q)
  intro r hr
  have negative := (CliqueRows.conflicts_negative q r hr).2
  have zero : r.filter Prod.snd = [] := List.filter_eq_nil_iff.mpr fun l hl => by simp [negative l hl]
  change (r.filter Prod.snd).length ≤ 1
  simp [zero]

theorem reduction :
    FPTReducible encCliqueInstance encCNF CliqueInstance.m rawParameter Clique ThreeSAT :=
  FPTReducible.of_computableInPolyTime (h := id)
    fromClique_poly fromClique_parameter fromClique_exact

theorem w1_hard : WHard 1 encCNF rawParameter ThreeSAT :=
  Clique_wHard.trans reduction

theorem no_promised_fpt_under_eth (h : ETH) :
    ¬ ∃ solve : CNF Nat → Bool, ComputableInFPTTime solve encCNF encBool rawParameter ∧
      ∀ f, (∀ c ∈ f,c.length ≤ 3) → (extract f).2.IsHorn → (solve f = true ↔ f.Satisfiable) := by
  rintro ⟨solve,fast,exact⟩
  apply h.clique_not_mem_FPT
  refine mem_FPT_iff_computableInFPTTime.mpr ⟨solve ∘ fromClique,
    fast.comp (fromClique_poly.computableInFPTTime CliqueInstance.m) (h := id) fromClique_parameter,?_⟩
  intro q
  exact (fromClique_exact q).trans ((and_iff_right (fromClique_width q)).trans
    (exact (fromClique q) (fromClique_width q) (fromClique_horn q)).symm)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity
