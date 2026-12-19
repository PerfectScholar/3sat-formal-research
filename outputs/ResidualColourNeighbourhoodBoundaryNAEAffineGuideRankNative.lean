import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankSearch
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open PhaseJoin.AffineClauseLearning (pin pin_poly)
open RetainedBoundary (Boundary)
open TwoTerminal (localRows outsideRows)

set_option maxRecDepth 21700
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Q := encPair C K
private abbrev O := encOption B

private theorem feasible_pin_poly :
    ComputableInPolyTime (fun p : System × Lit => feasiblePin p.1 p.2) (encPair G L) B :=
  XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp (snd G L)) (fst G L))

private theorem equality_poly :
    ComputableInPolyTime (fun p : Lit × Lit => AffineSubsumption.equal p.1 p.2) (encPair L L) E := by
  let l := fst L L
  let r := snd L L
  let vars := cons' l.fst' (cons' r.fst' (const []))
  exact encAffineEquation_mk_polyTime N vars (bool_not.comp (beq l.snd' r.snd'))

private theorem same_pin_poly :
    ComputableInPolyTime (fun p : (System × Lit) × Lit => samePin p.1.1 p.1.2 p.2)
      (encPair (encPair G L) L) B := by
  let p := fst (encPair G L) L
  exact PhaseJoin.AffineWidthTwo.implies_poly.comp
    (p.fst'.prod (equality_poly.comp (p.snd'.prod (snd (encPair G L) L))))

theorem representatives_poly :
    ComputableInPolyTime (fun p : System × Row => representatives p.1 p.2) (encPair G R) R := by
  let D := encPair G R
  let p := fst D L
  let take := listTakeWithInput (snd G R) (const (encOut := encUnary) 3)
  let live := filterWithInput (test := fun (p : System × Row) l => feasiblePin p.1 l) take
    (feasible_pin_poly.comp (p.fst'.prod (snd D L)))
  let q := fst (encPair D L) L
  have same : ComputableInPolyTime (fun p : ((System × Row) × Lit) × Lit => samePin p.1.1.1 p.1.2 p.2)
      (encPair (encPair D L) L) B :=
    same_pin_poly.comp ((q.fst'.fst'.prod q.snd').prod (snd (encPair D L) L))
  exact eraseDupsByWithInput live same

private theorem remaining_poly : ComputableInPolyTime remaining M C :=
  AffineSubsumption.trim_poly.snd'

theorem check_poly (k : Nat) : ComputableInPolyTime (check k) M B := by
  induction k with
  | zero => exact reported_poly
  | succ k ih =>
    let base := XORSAT.computableInPolyTime_solve.comp (fst G C)
    let empty := (listIsEmpty' R).comp remaining_poly
    let head := listHeadDWithInput remaining_poly (const ([] : Row))
    let offers := representatives_poly.comp ((fst G C).prod head)
    let sys := cons' (pin_poly.comp (snd M L)) (fst M L).fst'
    let childCode := sys.prod (remaining_poly.comp (fst M L))
    have eval : ComputableInPolyTime (fun p : Board × Lit => check k (child p.1 (remaining p.1) p.2))
        (encPair M L) B := ih.comp childCode
    let recurse := anyWithInput (test := fun (s : Board) l => check k (child s (remaining s) l)) offers eval
    exact (base.ite (empty.ite (const true) recurse) (const false)).of_enc_eq (fun s => by
      cases has : XORSAT.solve s.1 <;> cases rem : remaining s <;> simp [check,has,rem])

theorem accepts_poly (k : Nat) : ComputableInPolyTime (accepts k) C B :=
  (check_poly k).comp (chart_poly.prod id')

def acceptsScope (k : Nat) (f : Formula) (h : List Nat) : Bool := accepts k (localBody f h)

def mask (k : Nat) (f : Formula) : List Nat :=
  ((scopes f).filter (acceptsScope k f)).flatten

def reduce (k : Nat) (f : Formula) : Formula := outsideRows f (mask k f)

theorem accepts_neutral {k : Nat} {f : Formula} {h : List Nat}
    (pass : acceptsScope k f h = true) : PrefixAutarky.Neutral f h := by
  obtain ⟨a,model⟩ := accepts_sat k (localBody f h) pass
  refine ⟨a,fun b => (models_iff ..).mpr ?_⟩
  intro r used
  have projected := (models_iff ..).mp model _ (List.mem_map_of_mem (f := GuidedAutarky.project h) used)
  have equal (l : Lit) (inside : l ∈ GuidedAutarky.project h r) :
      RetainedBoundary.merge h b a l.1 = a l.1 := by
    simp [RetainedBoundary.merge,(GuidedAutarky.mem_project.mp inside).2]
  exact GuidedAutarky.grows_mix (fun _ hl => (GuidedAutarky.mem_project.mp hl).1)
    ((PrefixAutarky.mix_congr equal).mpr projected)

private theorem mask_neutral (k : Nat) (f : Formula) : PrefixAutarky.Neutral f (mask k f) := by
  have groups (hs : List (List Nat)) (valid : ∀ h ∈ hs, PrefixAutarky.Neutral f h) :
      PrefixAutarky.Neutral f hs.flatten := by
    induction hs with
    | nil => exact PrefixAutarky.empty_neutral f
    | cons h hs ih =>
      exact PrefixAutarky.neutral_append (valid h List.mem_cons_self)
        (ih (fun h seen => valid h (List.mem_cons_of_mem _ seen)))
  exact groups _ (fun _ used => accepts_neutral (List.mem_filter.mp used).2)

theorem reduce_projects (k : Nat) (f : Formula) (a : Assignment) :
    (reduce k f).evalNAE a = true ↔ Boundary f (mask k f) a :=
  PrefixAutarky.erase_projects (mask_neutral k f) a

theorem reduce_sat (k : Nat) (f : Formula) : (reduce k f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,yes,_⟩ := (reduce_projects k f a).mp good
    exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(reduce_projects k f a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

private theorem body_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => localBody p.1 p.2) Q C := by
  let ctx := (fst Q R).snd'
  exact mapWithInput (f := fun (p : Formula × List Nat) r => GuidedAutarky.project p.2 r)
    TwoTerminal.localRows_poly (RetainedBoundary.interior_poly.comp (ctx.prod (snd Q R)))

theorem reduce_poly (k : Nat) : ComputableInPolyTime (reduce k) C C := by
  let tests := (accepts_poly k).comp body_poly
  let found := filterWithInput (test := acceptsScope k) scopes_poly tests
  exact TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp found))

def solve (k : Nat) (f : Formula) : Option Bool :=
  (AffineGuide.solve (reduce k f)).orElse (fun _ => AffineGuide.solve f)

theorem solve_exact {k : Nat} {f : Formula} {b : Bool} (found : solve k f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases fresh : AffineGuide.solve (reduce k f) with
  | none => exact AffineGuide.solve_exact (by simpa [solve,fresh] using found)
  | some y =>
    have eq : y = b := by simpa [solve,fresh] using found
    subst y
    exact (AffineGuide.solve_exact fresh).trans (reduce_sat k f)

theorem solves_prior {k : Nat} {f : Formula} {b : Bool} (old : AffineGuide.solve f = some b) :
    solve k f = some b := by
  cases fresh : AffineGuide.solve (reduce k f) with
  | none => simpa [solve,fresh] using old
  | some y =>
    have same := ((AffineGuide.solve_exact fresh).trans (reduce_sat k f)).trans
      (AffineGuide.solve_exact old).symm
    cases y <;> cases b <;> simp_all [solve]

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly
    (AffineGuide.solve_poly.comp (reduce_poly k)) AffineGuide.solve_poly

def decision (k : Nat) (f : Formula) : Bool := FiveBoundary.widthCheck f && (solve k f).getD false

theorem P_eq_NP_of_total_ternary {k : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve k f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (decision k) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (solve_poly k) (const false))
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision k,time,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision k f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have width := (FiveBoundary.widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,width,found] using (solve_exact found).symm
  · have invalid : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,invalid]

#print axioms representatives_poly
#print axioms check_poly
#print axioms reduce_projects
#print axioms reduce_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch
