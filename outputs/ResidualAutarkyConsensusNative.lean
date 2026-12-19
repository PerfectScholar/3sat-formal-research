import ResidualAutarkyConsensusErase

namespace CanonicalResidual.SeedAutarky.Consensus

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardImplicationTable (Rows vertices_poly read read_poly encRows recordRows)
open LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic (solve_exact solve_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev G := encPair C R
private abbrev F := encPair L L
private abbrev T := encList F
private abbrev D := encRows

set_option maxHeartbeats 900000

private theorem pool_poly : ComputableInPolyTime pool R T := by
  have row : ComputableInPolyTime (fun p : Marks × Lit => p.1.map (fun q => (p.2,q)))
      (encPair R L) T :=
    mapWithInput (f := fun (p : Marks × Lit) q => (p.2,q)) (fst R L)
      ((fst (encPair R L) L).snd'.prod (snd (encPair R L) L))
  exact flatMapWithInput (f := fun (ls : Marks) p => ls.map (fun q => (p,q))) id' row

private theorem initial_poly : ComputableInPolyTime initial R T := by
  let lr := snd R F
  exact filterWithInput (test := fun (_ : Marks) e => e.1 == e.2) pool_poly (beq lr.fst' lr.snd')

theorem snapshot_poly : ComputableInPolyTime (fun p : Marks × Facts => snapshot p.1 p.2) (encPair R T) D := by
  let K := encPair (encPair R T) L
  let frame := fst K L
  let pair := (fst K L).snd'.prod (snd K L)
  have slice : ComputableInPolyTime
      (fun p : (Marks × Facts) × Lit => p.1.1.filter fun q => p.1.2.contains (p.2,q)) K R :=
    filterWithInput (test := fun (p : (Marks × Facts) × Lit) q => p.1.2.contains (p.2,q))
      (fst (encPair R T) L).fst'
      (contains (frame.fst'.snd') pair)
  exact mapWithInput (f := fun (p : Marks × Facts) l => (l,p.1.filter (fun q => p.2.contains (l,q))))
    (fst R T) ((snd (encPair R T) L).prod slice)

private abbrev Check := (Rows × Marks) × Lit
private abbrev K := encPair (encPair D R) L

private theorem accepts_poly :
    ComputableInPolyTime (fun p : Check × Clause Nat => accepts p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair K R) B := by
  let A := encPair K R
  let ctx := fst A L
  let w := snd A L
  let previous := ctx.fst'.fst'.snd'
  let linked := read_poly.comp (ctx.fst'.fst'.fst'.prod w)
  let away := contains previous (SeedAutarky.negate_poly.comp w)
  let dead := SeedAutarky.clash_poly.comp linked
  let known := contains linked ctx.fst'.snd'
  have all := allWithInput (test := fun (p : Check × Clause Nat) (w : Lit) =>
    p.1.1.2.contains w.negate || clash (read p.1.1.1 w) || (read p.1.1.1 w).contains p.1.2)
      (snd K R) (bool_or' (bool_or' away dead) known)
  exact bool_and' (SeedAutarky.trigger_poly.comp ((fst K R).fst'.snd'.prod (snd K R))) all

private theorem derivesWith_poly :
    ComputableInPolyTime (fun p : ((CNF Nat × Rows) × Fact) × Marks =>
      p.2.contains p.1.2.2 || p.2.any (fun w => (read p.1.1.2 w).contains p.1.2.2) ||
      p.1.1.1.any (accepts p.1.1.2 p.2 p.1.2.2))
      (encPair (encPair (encPair C D) F) R) B := by
  let U := encPair (encPair C D) F
  let A := encPair U R
  let f := (fst U R).fst'.fst'
  let keep := contains (snd U R) (fst U R).snd'.snd'
  let pre := fst A L
  let known := read_poly.comp (pre.fst'.fst'.snd'.prod (snd A L))
  have transit := anyWithInput (test := fun (p : ((CNF Nat × Rows) × Fact) × Marks) w =>
    (read p.1.1.2 w).contains p.1.2.2) (snd U R) (contains known pre.fst'.snd'.snd')
  let preRow := fst A R
  let query := (preRow.fst'.fst'.snd'.prod preRow.snd').prod preRow.fst'.snd'.snd'
  have row := anyWithInput
    (test := fun (p : ((CNF Nat × Rows) × Fact) × Marks) r => accepts p.1.1.2 p.2 p.1.2.2 r)
      f (accepts_poly.comp (query.prod (snd A R)))
  exact bool_or' (bool_or' keep transit) row

private theorem derives_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Rows) × Fact => derives p.1.1 p.1.2 p.2) (encPair (encPair C D) F) B := by
  let ctx := encPair (encPair C D) F
  have current := read_poly.comp ((fst (encPair C D) F).snd'.prod (snd (encPair C D) F).fst')
  exact (derivesWith_poly.comp ((id' (encIn := ctx)).prod current)).of_enc_eq (fun _ => rfl)

theorem grow_poly : ComputableInPolyTime (fun p : Context × Facts => grow p.1 p.2) (encPair G T) T := by
  let A := encPair G T
  let S := encPair A D
  let current := snapshot_poly.comp ((fst G T).snd'.prod (snd G T))
  let pre := fst S F
  have check := derives_poly.comp ((pre.fst'.fst'.fst'.prod pre.snd').prod (snd S F))
  have next := filterWithInput (test := fun (p : (Context × Facts) × Rows) e =>
    derives p.1.1.1 p.2 e) (pool_poly.comp (fst A D).fst'.snd') check
  exact (next.comp ((id' (encIn := A)).prod current)).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close G T := by
  let all := pool_poly.comp (snd C R)
  have count := (length_list F).comp all
  have init := initial_poly.comp (snd C R)
  have bound : PolyBounded (fun g : Context => (G g).length) (fun g => (T (pool g.2)).length) :=
    all.polyBounded_length
  exact iterateWith_of_bounded_growth (step := grow) id' count init grow_poly bound
    (fun g t => (length_encList_sublist F (grow_sublist g t)).trans (Nat.le_add_left _ _))

theorem table_poly : ComputableInPolyTime table C D :=
  snapshot_poly.comp (vertices_poly.prod (close_poly.comp SeedAutarky.setup_poly))

private theorem accepted_poly :
    ComputableInPolyTime (fun p : CNF Nat × Rows => accepted p.1 p.2) (encPair C D) (encList R) :=
  filterWithInput (test := fun (p : CNF Nat × Rows) s => passes p.1 s)
    ((map (snd L R)).comp (snd C D))
    (SeedAutarky.passes_poly.comp ((fst (encPair C D) R).fst'.prod (snd (encPair C D) R)))

theorem domain_poly : ComputableInPolyTime domain C (encList N) :=
  flatMapWithInput (f := fun (_ : CNF Nat) s => markNames s) (accepted_poly.comp (id'.prod table_poly))
    ((map (fst N B)).comp (snd C R))

attribute [local irreducible] domain in
theorem step_poly : ComputableInPolyTime step C C := by
  have pack : ComputableInPolyTime (fun f : CNF Nat => (f,domain f)) C (encPair C (encList N)) :=
    id'.prod domain_poly
  exact (UniformAutarky.erase_poly.comp pack).of_enc_eq (fun _ => rfl)

def process (f : CNF Nat) : Option Bool :=
  LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.solve (step f)

theorem process_exact {f : CNF Nat} {b : Bool} (h : process f = some b) :
    b = true ↔ f.Satisfiable := (solve_exact h).trans (step_sat f)

theorem process_poly : ComputableInPolyTime process C (encOption B) :=
  solve_poly.comp step_poly

end CanonicalResidual.SeedAutarky.Consensus
