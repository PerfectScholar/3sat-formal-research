import ResidualSeedAutarkyClosure
import ResidualThreeGuardMatchingScheduleNative

namespace CanonicalResidual.SeedAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_poly)
open LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic (solve_exact solve_poly)

set_option maxHeartbeats 800000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat
private abbrev G := encPair C R
private abbrev SS := encList R

theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem trigger_poly : ComputableInPolyTime (fun p : Marks × Clause Nat => trigger p.1 p.2)
    (encPair R R) B :=
  anyWithInput (test := fun (p : Marks × Clause Nat) (l : Lit) => p.1.contains l.negate)
    (snd R R) (contains (fst (encPair R R) L).fst' (negate_poly.comp (snd (encPair R R) L)))

private theorem pays_poly : ComputableInPolyTime (fun p : Marks × Clause Nat => pays p.1 p.2)
    (encPair R R) B :=
  anyWithInput (test := fun (p : Marks × Clause Nat) l => p.1.contains l)
    (snd R R) (contains (fst (encPair R R) L).fst' (snd (encPair R R) L))

private theorem picks_poly :
    ComputableInPolyTime (fun p : (Marks × Lit) × Clause Nat => picks p.1.1 p.1.2 p.2)
      (encPair (encPair R L) R) B := by
  let A := encPair (encPair R L) R
  let seen := (fst (encPair R L) R).fst'
  let l := (fst (encPair R L) R).snd'
  let r := snd (encPair R L) R
  let q := snd A L
  let pre := fst A L
  have rest := allWithInput (test := fun (p : (Marks × Lit) × Clause Nat) q =>
    q == p.1.2 || p.1.1.contains q.negate) r
      (bool_or' (beq q (l.comp pre)) (contains (seen.comp pre) (negate_poly.comp q)))
  exact bool_and' (bool_and' (contains r l) (trigger_poly.comp (seen.prod r))) rest

private theorem grow_poly : ComputableInPolyTime (fun p : Context × Marks => growOn p.1 p.2)
    (encPair G R) R := by
  let A := encPair G R
  let Q := encPair A L
  let ctx := fst A L
  let l := snd A L
  have rowScan := anyWithInput (test := fun (p : (Context × Marks) × Lit) r => picks p.1.2 p.2 r)
    ctx.fst'.fst' (picks_poly.comp (((fst Q R).fst'.snd'.prod (fst Q R).snd').prod (snd Q R)))
  exact filterWithInput (test := fun (p : Context × Marks) l => p.2.contains l || p.1.1.any (picks p.2 l))
    (fst G R).snd' (bool_or' (contains ctx.snd' l) rowScan)

theorem setup_poly : ComputableInPolyTime setup C G := id'.prod vertices_poly

theorem traceOn_poly : ComputableInPolyTime (fun p : Context × Lit => traceOn p.1 p.2)
    (encPair G L) R := by
  let A := encPair G L
  let active := (fst G L).snd'
  have fuel := (length_list L).comp active
  have seed := filterWithInput (test := fun (p : Context × Lit) l => l == p.2) active
    (beq (snd A L) (fst A L).snd')
  have size : PolyBounded (fun p : Context × Lit => (A p).length) (fun p => (R p.1.2).length) :=
    active.polyBounded_length
  have growth (g : Context) (s : Marks) : (R (growOn g s)).length ≤ (R s).length + (R g.2).length :=
    (length_encList_sublist L List.filter_sublist).trans (Nat.le_add_left _ _)
  exact iterateWith_of_bounded_growth (step := growOn) (fst G L) fuel seed grow_poly size
    (fun p s => growth p.1 s)

theorem clash_poly : ComputableInPolyTime clash R B :=
  anyWithInput (test := fun (s : Marks) (l : Lit) => s.contains l.negate) id'
    (contains (fst R L) (negate_poly.comp (snd R L)))

theorem passes_poly : ComputableInPolyTime (fun p : CNF Nat × Marks => passes p.1 p.2)
    (encPair C R) B := by
  let A := encPair C R
  let arg := (fst A R).snd'.prod (snd A R)
  have accepted := bool_or' (bool_not.comp (trigger_poly.comp arg)) (pays_poly.comp arg)
  have complete := allWithInput (test := fun (p : CNF Nat × Marks) r => !(trigger p.2 r) || pays p.2 r)
    (fst C R) accepted
  exact bool_and' (bool_not.comp (clash_poly.comp (snd C R))) complete

theorem certificates_poly : ComputableInPolyTime certificates G SS := by
  have collect := mapWithInput (f := fun (g : Context) l => traceOn g l) (snd C R) traceOn_poly
  exact filterWithInput (test := fun (g : Context) s => passes g.1 s) collect
    (passes_poly.comp ((fst G R).fst'.prod (snd G R)))

theorem domain_poly : ComputableInPolyTime domain C (encList N) :=
  flatMapWithInput (f := fun (_ : CNF Nat) s => markNames s)
    (certificates_poly.comp setup_poly) ((map (fst N B)).comp (snd C R))

attribute [local irreducible] domain in
theorem step_poly : ComputableInPolyTime step C C := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,domain f)) C (encPair C (encList N)) :=
    (id' (encIn := C)).prod domain_poly
  exact (UniformAutarky.erase_poly.comp input).of_enc_eq (fun _ => rfl)

def process (f : CNF Nat) : Option Bool :=
  LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.solve (step f)

theorem process_exact {f : CNF Nat} {b : Bool} (h : process f = some b) :
    b = true ↔ f.Satisfiable := (solve_exact h).trans (step_sat f)

theorem process_poly : ComputableInPolyTime process encCNF (encOption encBool) :=
  solve_poly.comp step_poly

end CanonicalResidual.SeedAutarky
