import ResidualHornSharedProductFactoredTransversalTriangleConditionalMass
import ResidualJointParityComponentsNative
import ResidualAffineCollectiveFusionNative

/-! Exact survival probabilities multiply across the joint supports of
    the affine equations and the clauses that remain live on their board. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Bits Covered worlds mem_worlds scopeOf cnfScope eqnsScope)
open ConditionalMass (surviving)
open OverlapPeel (Uses Width)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scopes scaffold rowSupport localState affine_closed ordinary_closed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions componentQuery region_cover region_agree)
open TwoTerminal (mem_local)
open scoped BigOperators

set_option maxRecDepth 19500
set_option maxHeartbeats 5500000

abbrev Names := List Nat
abbrev Ratio := Nat × Nat

def isForcedTrue (F : Equations) (r : Clause Nat) : Bool :=
  r.any fun l => AffineWidthTwo.implies (F,AffineClauseLearning.pin l)

def shorten (q : Query) : CNF Nat :=
  (q.2.filter fun r => !isForcedTrue q.1 r).map fun r => AffineCollectiveFusion.active (q.1,r)

def prepared (q : Query) : Query := (q.1,shorten q)

theorem forced_true_sound {F : Equations} {r : Clause Nat} {a : Assignment}
    (board : F.Holds a) (checked : isForcedTrue F r = true) : r.eval a = true := by
  obtain ⟨l,used,yes⟩ := List.any_eq_true.mp checked
  have sign := ((AffineWidthTwo.implies_exact F _).mp yes) a board
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(AffineClauseVolume.pin_holds ..).mp sign⟩

theorem shorten_exact {q : Query} {a : Assignment} (board : q.1.Holds a) :
    (shorten q).eval a = q.2.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [shorten,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r used
    by_cases already : isForcedTrue q.1 r = true
    · exact forced_true_sound board already
    · have kept : r ∈ q.2.filter (fun r => !isForcedTrue q.1 r) :=
        List.mem_filter.mpr ⟨used,by simp [already]⟩
      exact (AffineCollectiveFusion.active_exact board).symm.trans (yes r kept)
  · intro yes r used
    exact (AffineCollectiveFusion.active_exact board).trans (yes r (List.mem_filter.mp used).1)

theorem shorten_origin {q : Query} {r : Clause Nat} (used : r ∈ shorten q) :
    ∃ c ∈ q.2,r.Sublist c := by
  obtain ⟨c,inFilter,rfl⟩ := List.mem_map.mp used
  exact ⟨c,(List.mem_filter.mp inFilter).1,List.filter_sublist⟩

def Accepts (ordinary : Bool) (q : Query) (a : Assignment) : Prop :=
  q.1.Holds a ∧ (ordinary = true → q.2.eval a = true)

noncomputable def counted (ordinary : Bool) (q : Query) (s : Finset Nat) : Finset (Bits s) :=
  if ordinary then surviving s q.1 q.2 else worlds s q.1

theorem mem_counted {ordinary : Bool} {q : Query} {s : Finset Nat} {a : Bits s} :
    a ∈ counted ordinary q s ↔ Accepts ordinary q (AffineClauseVolume.extend s a) := by
  cases ordinary <;> simp [counted,Accepts,surviving,mem_worlds]

private theorem scaffold_inside {q : Query} {s : Finset Nat} (affine : Covered s q.1) (cnf : Uses s q.2) :
    ∀ v ∈ (scaffold q).vars,v ∈ s := by
  intro v used
  obtain ⟨r,seen,b,literal⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp seen with c | c
  · exact cnf r c (v,b) literal
  · obtain ⟨e,base,rfl⟩ := List.mem_map.mp c
    obtain ⟨w,there,eq⟩ := List.mem_map.mp literal
    have same : w = v := congrArg Prod.fst eq
    exact same ▸ affine e base w there

theorem scope_inside {q : Query} {s : Finset Nat} (affine : Covered s q.1) (cnf : Uses s q.2)
    {ns : Names} (chosen : ns ∈ scopes q) : ∀ v ∈ ns,v ∈ s := by
  let query := componentQuery (scaffold q)
  have found : ns ∈ TwoTerminal.SignedIncidence.Components.discover query := chosen
  have inside := Cofactor.Blocks.block_scope (TwoTerminal.SignedIncidence.Components.discover_mem.mp found)
  exact fun v hv => scaffold_inside affine cnf v
    (CNF.mem_distinctVars.mp ((Cofactor.Blocks.mem_active.mp (inside hv)).1))

theorem scopes_nodup (q : Query) : (scopes q).Nodup :=
  TwoTerminal.SignedIncidence.Components.discover_nodup _

theorem assignment_factor {ordinary : Bool} {q : Query} (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2)
    (a : Assignment) :
    Accepts ordinary q a ↔ ∀ ns ∈ scopes q,Accepts ordinary (localState q ns) a := by
  constructor
  · rintro ⟨board,cnf⟩ ns _
    exact ⟨fun e used => board e (List.mem_of_mem_filter used),fun mode =>
      (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp (cnf mode) r (mem_local.mp used).1)⟩
  · intro factors
    constructor
    · intro e used
      by_cases h : e.vars = []
      · obtain ⟨b,eBase⟩ := live
        have law := eBase e used
        simpa [AffineEquation.Holds,h] using law
      · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil e.vars h
        have inRow : (v,true) ∈ rowSupport e := List.mem_map_of_mem hv
        have src : rowSupport e ∈ scaffold q := List.mem_append_right _ (List.mem_map_of_mem used)
        obtain ⟨ns,seen,atNS⟩ := region_cover (CNF.mem_vars.mpr ⟨_,src,true,inRow⟩)
        have local_ : e ∈ (localState q ns).1 := List.mem_filter.mpr
          ⟨used,List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr atNS⟩⟩
        exact (factors ns seen).1 e local_
    · intro mode
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun eq => noEmpty (eq ▸ used))
      have src : r ∈ scaffold q := List.mem_append_left _ used
      obtain ⟨ns,seen,atNS⟩ := region_cover (CNF.mem_vars.mpr ⟨r,src,l.2,hl⟩)
      exact (CNF.eval_eq_true_iff ..).mp ((factors ns seen).2 mode) r (mem_local.mpr ⟨used,l,hl,atNS⟩)

private theorem local_congr {ordinary : Bool} {q : Query} {ns : Names} (live : ns ∈ scopes q)
    {a b : Assignment} (agree : ∀ v ∈ ns,a v = b v) :
    Accepts ordinary (localState q ns) a ↔ Accepts ordinary (localState q ns) b := by
  have aff (e : AffineEquation Nat) (used : e ∈ (localState q ns).1) : e.Holds a ↔ e.Holds b := by
    have same := List.map_congr_left (l := e.vars) (fun v hv => agree v (affine_closed live used hv))
    simp only [AffineEquation.Holds,same]
  have cnf : (localState q ns).2.eval a = (localState q ns).2.eval b := by
    apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,w,lit⟩ := CNF.mem_vars.mp used
    exact agree v (ordinary_closed live hr (v,w) lit)
  have board : (localState q ns).1.Holds a ↔ (localState q ns).1.Holds b :=
    ⟨fun h e he => (aff e he).mp (h e he),fun h e he => (aff e he).mpr (h e he)⟩
  simp only [Accepts,board,cnf]

abbrev Part (q : Query) := ↥((scopes q).toFinset)
abbrev Free (q : Query) (s : Finset Nat) := {v : ↥s // ¬ ∃ ns ∈ scopes q,v.val ∈ ns}
abbrev Local (ordinary : Bool) (q : Query) (ns : Part q) :=
  ↥(counted ordinary (localState q ns.val) ns.val.toFinset)

private theorem part_known {q : Query} (ns : Part q) : ns.val ∈ scopes q :=
  List.mem_toFinset.mp ns.property

private def readPart {q : Query} {s : Finset Nat}
    (inside : ∀ ns ∈ scopes q,∀ v ∈ ns,v ∈ s) (a : Bits s) (ns : Part q) : Bits ns.val.toFinset :=
  fun v => a ⟨v.val,inside ns.val (part_known ns) v.val (List.mem_toFinset.mp v.property)⟩

private noncomputable def assemble {q : Query} {s : Finset Nat}
    (free : Free q s → Bool) (a : ∀ ns : Part q,Bits ns.val.toFinset) : Bits s := by
  classical
  exact fun v => if h : ∃ ns ∈ scopes q,v.val ∈ ns then
    a ⟨h.choose,List.mem_toFinset.mpr h.choose_spec.1⟩ ⟨v.val,List.mem_toFinset.mpr h.choose_spec.2⟩
    else free ⟨v,h⟩

private theorem assemble_at {q : Query} {s : Finset Nat} (free : Free q s → Bool)
    (a : ∀ ns : Part q,Bits ns.val.toFinset) (ns : Part q) (v : ↥s) (used : v.val ∈ ns.val) :
    assemble free a v = a ns ⟨v.val,List.mem_toFinset.mpr used⟩ := by
  classical
  have has : ∃ names ∈ scopes q,v.val ∈ names := ⟨ns.val,part_known ns,used⟩
  rw [assemble,dite_eq_left has]
  have same : has.choose = ns.val := region_agree has.choose_spec.1 (part_known ns) has.choose_spec.2 used
  cases ns with
  | mk names mem =>
    change has.choose = names at same
    subst names
    rfl

noncomputable def factorEquiv {ordinary : Bool} {q : Query} {s : Finset Nat}
    (affine : Covered s q.1) (uses : Uses s q.2) (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2) :
    ↥(counted ordinary q s) ≃ (Free q s → Bool) × (∀ ns : Part q,Local ordinary q ns) := by
  classical
  let inside (ns : Names) (used : ns ∈ scopes q) := scope_inside affine uses used
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    refine ⟨fun v => a.val v.val,fun ns => ⟨readPart inside a.val ns,mem_counted.mpr ?_⟩⟩
    have localOK := (assignment_factor live noEmpty _).mp (mem_counted.mp a.property) ns.val (part_known ns)
    apply (local_congr (part_known ns) (a := AffineClauseVolume.extend s a.val)
        (b := AffineClauseVolume.extend ns.val.toFinset (readPart inside a.val ns)) ?_).mp localOK
    intro v hv
    simp [AffineClauseVolume.extend,inside ns.val (part_known ns) v hv,List.mem_toFinset.mpr hv,readPart]
  · intro p
    let a := assemble p.1 (fun ns => (p.2 ns).val)
    refine ⟨a,mem_counted.mpr ((assignment_factor live noEmpty _).mpr ?_)⟩
    intro ns active
    let i : Part q := ⟨ns,List.mem_toFinset.mpr active⟩
    have each := mem_counted.mp (p.2 i).property
    apply (local_congr active (a := AffineClauseVolume.extend s a)
        (b := AffineClauseVolume.extend ns.toFinset (p.2 i).val) ?_).mpr each
    intro v hv
    have ambient := inside ns active v hv
    simp only [AffineClauseVolume.extend,dite_eq_left ambient,dite_eq_left (List.mem_toFinset.mpr hv),a]
    exact assemble_at p.1 (fun ns => (p.2 ns).val) i ⟨v,ambient⟩ hv
  · intro a
    apply Subtype.ext
    funext v
    change assemble (fun w => a.val w.val) (readPart inside a.val) v = a.val v
    by_cases h : ∃ ns ∈ scopes q,v.val ∈ ns
    · simp [assemble,h,readPart]
    · simp [assemble,h]
  · intro p
    apply Prod.ext
    · funext v
      change assemble p.1 (fun ns => (p.2 ns).val) v.val = p.1 v
      simp [assemble,v.property]
    · funext ns
      apply Subtype.ext
      funext v
      change readPart inside (assemble p.1 (fun ns => (p.2 ns).val)) ns v = (p.2 ns).val v
      exact assemble_at p.1 (fun ns => (p.2 ns).val) ns _
        (List.mem_toFinset.mp v.property)

noncomputable def freeFactor (q : Query) (s : Finset Nat) : Nat := by
  classical
  exact Fintype.card (Free q s → Bool)

theorem factor_card {ordinary : Bool} {q : Query} {s : Finset Nat}
    (affine : Covered s q.1) (uses : Uses s q.2) (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2) :
    (counted ordinary q s).card = freeFactor q s *
      ∏ ns : Part q,(counted ordinary (localState q ns.val) ns.val.toFinset).card := by
  classical
  calc
    _ = Fintype.card ↥(counted ordinary q s) := (Fintype.card_coe _).symm
    _ = Fintype.card ((Free q s → Bool) × (∀ ns : Part q,Local ordinary q ns)) :=
      Fintype.card_congr (factorEquiv affine uses live noEmpty)
    _ = _ := by simp only [Fintype.card_prod,Fintype.card_pi,Fintype.card_coe,Local,freeFactor]

def replies (q : Query) : List (Option Nat) :=
  (scopes q).map fun ns => ConditionalMass.survival (localState q ns)

def combine (rs : List (Option Nat)) : Option Ratio :=
  if rs.all Option.isSome then some ((rs.map (·.getD 0)).prod,2^(6*rs.length)) else none

def quotient (q : Query) : Option Ratio :=
  if XORSAT.solve q.1 then
    if q.2.contains [] then some (0,1)
    else if AffineClauseVolume.fits q then combine (replies q)
    else none
  else none

def survival (q : Query) : Option Ratio := quotient (prepared q)

theorem quotient_exact {s : Finset Nat} {q : Query} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2) (found : quotient q = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s q.1 q.2).card := by
  classical
  by_cases solvable : XORSAT.solve q.1 = true
  · have live := (XORSAT.solve_eq_true_iff _).mp solvable
    by_cases empty : [] ∈ q.2
    · have eq : (0,1) = r := by simpa [quotient,solvable,List.contains_iff_mem,empty] using found
      subst r
      have erased : surviving s q.1 q.2 = ∅ := by
        ext a
        have no : ¬ q.2.eval (AffineClauseVolume.extend s a) = true := by
          intro yes
          simpa using (CNF.eval_eq_true_iff ..).mp yes [] empty
        simp [surviving,no]
      simp [erased]
    · by_cases short : AffineClauseVolume.fits q = true
      · have width : Width q.2 := by simpa [Width,AffineClauseVolume.fits,List.all_eq_true] using short
        let m ns := (ConditionalMass.survival (localState q ns)).getD 0
        by_cases allHit : (replies q).all Option.isSome = true
        · have eq : (((scopes q).map m).prod,2^(6*(scopes q).length)) = r := by
            have no : q.2.contains [] = false := Bool.eq_false_iff.mpr
              (fun present => empty (List.contains_iff_mem.mp present))
            simp only [quotient,solvable,ite_true,no,Bool.false_eq_true,ite_false,short,combine,
              allHit,Option.some.injEq] at found
            simpa [replies,m,List.map_map,Function.comp_def] using found
          subst r
          have localMass (ns : Part q) :
              m ns.val * (counted false (localState q ns.val) ns.val.toFinset).card =
                64 * (counted true (localState q ns.val) ns.val.toFinset).card := by
            have hit := List.all_eq_true.mp allHit _ (List.mem_map_of_mem (f := fun ns =>
              ConditionalMass.survival (localState q ns)) (part_known ns))
            obtain ⟨w,paid⟩ := Option.isSome_iff_exists.mp hit
            have localAff : Covered ns.val.toFinset (localState q ns.val).1 :=
              fun e he v hv => List.mem_toFinset.mpr (affine_closed (part_known ns) he hv)
            have localUses : Uses ns.val.toFinset (localState q ns.val).2 :=
              fun c hc l hl => List.mem_toFinset.mpr (ordinary_closed (part_known ns) hc l hl)
            have localLive : XORSAT.Satisfiable (localState q ns.val).1 := by
              obtain ⟨a,ha⟩ := live
              exact ⟨a,fun e he => ha e (List.mem_of_mem_filter he)⟩
            have law := ConditionalMass.survival_exact localAff localUses
              (fun c hc => width c (mem_local.mp hc).1) localLive paid
            simpa [counted,m,paid] using law
          have numerators : (∏ ns : Part q,m ns.val) = ((scopes q).map m).prod := by
            rw [Finset.prod_coe_sort,List.prod_toFinset m (scopes_nodup q)]
          have scale : (∏ _ : Part q, (64 : Nat)) = 2^(6*(scopes q).length) := by
            rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,
              List.toFinset_card_of_nodup (scopes_nodup q)]
            change (2^6)^((scopes q).length) = 2^(6*(scopes q).length)
            exact (pow_mul 2 6 (scopes q).length).symm
          have multiplied : ((scopes q).map m).prod *
                (∏ ns : Part q,(counted false (localState q ns.val) ns.val.toFinset).card) =
              2^(6*(scopes q).length) *
                (∏ ns : Part q,(counted true (localState q ns.val) ns.val.toFinset).card) := by
            rw [← numerators,← scale,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun ns _ => localMass ns
          refine ⟨by positivity,?_⟩
          change ((scopes q).map m).prod * (counted false q s).card =
            2^(6*(scopes q).length) * (counted true q s).card
          rw [factor_card affine uses live empty,factor_card affine uses live empty]
          simpa only [Nat.mul_left_comm _ (freeFactor q s),← Nat.mul_assoc, Nat.mul_assoc] using
            congrArg (freeFactor q s * ·) multiplied
        · simp [quotient,solvable,empty,short,combine,allHit] at found
      · simp [quotient,solvable,empty,short] at found
  · simp [quotient,solvable] at found

theorem survival_exact {s : Finset Nat} {q : Query} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2) (found : survival q = some r) :
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (surviving s q.1 q.2).card := by
  have usesShort : Uses s (shorten q) := by
    intro c hc l hl
    obtain ⟨orig,used,csub⟩ := shorten_origin hc
    exact uses orig used l (csub.subset hl)
  have same : surviving s q.1 (shorten q) = surviving s q.1 q.2 := by
    classical
    ext a
    simp only [surviving,Finset.mem_filter]
    exact and_congr_right fun ha => by rw [shorten_exact (mem_worlds.mp ha)]
  have countedShort := quotient_exact (q := prepared q) affine usesShort found
  simpa [prepared,same] using countedShort

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
