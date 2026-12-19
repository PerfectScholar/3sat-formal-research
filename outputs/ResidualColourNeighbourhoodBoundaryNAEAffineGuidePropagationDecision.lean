import ResidualColourNeighbourhoodBoundaryNAEAffineGuidePropagationNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board BoardSat)
open RetainedBoundary (Boundary)
open TwoTerminal (localRows outsideRows)
open RankSearch (Guides Charted append_holds)

set_option maxRecDepth 21900
set_option maxHeartbeats 3100000
attribute [local irreducible] ComputableInPolyTime

def check (k : Nat) (s : Board) : Bool := RankSearch.check k (close s)

def recognize (k : Nat) (f : Formula) : Bool := check k (init f)

theorem check_sound {k : Nat} {s : Board} (yes : check k s = true) : BoardSat s := by
  obtain ⟨es,_,⟨a,valid⟩,all⟩ := RankSearch.check_sound k (close s) yes
  exact ⟨a,(close_exact s a).mp ⟨((append_holds ..).mp valid).2,all a valid⟩⟩

theorem close_retains_guides {k : Nat} {s : Board} (has : Guides k s) : Guides k (close s) := by
  obtain ⟨es,limit,⟨a,model⟩,all⟩ := has
  obtain ⟨pins,base⟩ := (append_holds ..).mp model
  have whole := (close_exact s a).mpr ⟨base,all a model⟩
  refine ⟨es,limit,⟨a,(append_holds ..).mpr ⟨pins,whole.1⟩⟩,fun b live => ?_⟩
  obtain ⟨guides,newBase⟩ := (append_holds ..).mp live
  have oldBase : s.1.Holds b := fun e used => newBase e (close_extends s used)
  exact (models_iff ..).mpr (fun r used => (models_iff ..).mp (all b
    ((append_holds ..).mpr ⟨guides,oldBase⟩)) r ((close_raw_sublist s).subset used))

theorem check_complete {k : Nat} {s : Board} (charted : Charted s)
    (short : ∀ r ∈ s.2,r.length ≤ 3) (has : Guides k s) : check k s = true := by
  have sub := (close_raw_sublist s).subset
  have learned : Charted (close s) := by
    intro eq listed
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp listed
    exact close_extends s (charted (List.mem_map_of_mem (sub inside)))
  exact RankSearch.check_complete k (close s) learned
    (fun r used => short r (sub used)) (close_retains_guides has)

theorem recognize_retains_prior {k : Nat} {f : Formula} (width : ∀ r ∈ f,r.length ≤ 3)
    (old : RankSearch.accepts k f = true) : recognize k f = true :=
  check_complete (fun _ used => used) width (RankSearch.check_sound k (init f) old)

theorem recognize_zero (f : Formula) : recognize 0 f = accepts f := rfl

theorem recognize_sat {k : Nat} {f : Formula} (pass : recognize k f = true) : f.NAESatisfiable := by
  obtain ⟨a,_,good⟩ := check_sound (s := init f) pass
  exact ⟨a,good⟩

def acceptsScope (k : Nat) (f : Formula) (h : List Nat) : Bool := recognize k (localBody f h)

def mask (k : Nat) (f : Formula) : List Nat := ((scopes f).filter (acceptsScope k f)).flatten

def reduce (k : Nat) (f : Formula) : Formula := outsideRows f (mask k f)

private theorem accepts_neutral {k : Nat} {f : Formula} {h : List Nat}
    (pass : acceptsScope k f h = true) : PrefixAutarky.Neutral f h := by
  obtain ⟨a,model⟩ := recognize_sat (f := localBody f h) pass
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

theorem reduce_projects (k : Nat) (f : Formula) (a : Nat → Bool) :
    (reduce k f).evalNAE a = true ↔ Boundary f (mask k f) a :=
  PrefixAutarky.erase_projects (mask_neutral k f) a

theorem reduce_sat (k : Nat) (f : Formula) : (reduce k f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,yes,_⟩ := (reduce_projects k f a).mp good
    exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(reduce_projects k f a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

theorem reduce_empty_of_full {k : Nat} {f : Formula} (present : ∀ r ∈ f, r ≠ [])
    (yes : recognize k f = true) : reduce k f = [] := by
  have live (r : Row) (used : r ∈ f) (l : Lit) (there : l ∈ r) : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,l.eta ▸ there⟩)
  have same : localBody f f.distinctVars = f := by
    have full : localRows f f.distinctVars = f := by
      apply List.filter_eq_self.mpr
      intro r used
      obtain ⟨l,there⟩ := List.exists_mem_of_ne_nil _ (present r used)
      exact PrefixAutarky.touches_iff.mpr ⟨l,there,live r used l there⟩
    unfold localBody
    rw [full]
    calc
      f.map (GuidedAutarky.project f.distinctVars) = f.map id := by
        apply List.map_congr_left
        intro r used
        exact List.filter_eq_self.mpr (fun l there => List.contains_iff_mem.mpr (live r used l there))
      _ = f := List.map_id _
  have accepted : f.distinctVars ∈ (scopes f).filter (acceptsScope k f) :=
    List.mem_filter.mpr ⟨List.mem_cons_self,by simpa [acceptsScope,same] using yes⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r raw
  obtain ⟨src,off⟩ := TwoTerminal.mem_outside.mp raw
  obtain ⟨l,there⟩ := List.exists_mem_of_ne_nil _ (present r src)
  exact off l there (List.mem_flatten.mpr ⟨f.distinctVars,accepted,live r src l there⟩)

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev O := encOption B
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Q := encPair C K

theorem check_poly (k : Nat) : ComputableInPolyTime (check k) M B :=
  (RankSearch.check_poly k).comp close_poly

theorem recognize_poly (k : Nat) : ComputableInPolyTime (recognize k) C B :=
  (check_poly k).comp (chart_poly.prod id')

private theorem body_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => localBody p.1 p.2) Q C := by
  let ctx := (fst Q R).snd'
  exact mapWithInput (f := fun (p : Formula × List Nat) r => GuidedAutarky.project p.2 r)
    TwoTerminal.localRows_poly (RetainedBoundary.interior_poly.comp (ctx.prod (snd Q R)))

theorem reduce_poly (k : Nat) : ComputableInPolyTime (reduce k) C C := by
  let tests := (recognize_poly k).comp body_poly
  let found := filterWithInput (test := acceptsScope k) scopes_poly tests
  exact TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp found))

def solve (k : Nat) (f : Formula) : Option Bool :=
  (RankSearch.solve k (reduce k f)).orElse (fun _ => RankSearch.solve k f)

theorem solve_exact {k : Nat} {f : Formula} {b : Bool} (found : solve k f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases fresh : RankSearch.solve k (reduce k f) with
  | none => exact RankSearch.solve_exact (by simpa [solve,fresh] using found)
  | some y =>
    have eq : y = b := by simpa [solve,fresh] using found
    subst y
    exact (RankSearch.solve_exact fresh).trans (reduce_sat k f)

theorem solves_prior {k : Nat} {f : Formula} {b : Bool} (old : RankSearch.solve k f = some b) :
    solve k f = some b := by
  cases fresh : RankSearch.solve k (reduce k f) with
  | none => simpa [solve,fresh] using old
  | some y =>
    have same := ((RankSearch.solve_exact fresh).trans (reduce_sat k f)).trans
      (RankSearch.solve_exact old).symm
    cases y <;> cases b <;> simp_all [solve]

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly
    ((RankSearch.solve_poly k).comp (reduce_poly k)) (RankSearch.solve_poly k)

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

#print axioms check_sound
#print axioms recognize_retains_prior
#print axioms reduce_projects
#print axioms reduce_empty_of_full
#print axioms reduce_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation
