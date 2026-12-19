import ResidualPhaseRelativeBorderTwiceInterior
import ResidualPhaseRelativeBorderNeutralCycleDiscoverNative
import ResidualNAEWireSemantics

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open NeutralCycle (Gate left right port rows contained contained_iff)
open TwoTerminal (localRows outsideRows)

def gateNames (g : Gate) : List Nat := [left g,right g,port g]

def touches (g : Gate) (domain : List Nat) : Bool := (gateNames g).any domain.contains

theorem touches_iff {g : Gate} {domain : List Nat} :
    touches g domain=true ↔ ∃ v∈gateNames g, v∈domain := by
  simp only [touches,List.any_eq_true,List.contains_iff_mem]

def around (pool : List Gate) (v : Nat) : List Gate := pool.filter (fun g => (gateNames g).contains v)

theorem mem_around {pool : List Gate} {v : Nat} {g : Gate} :
    g∈around pool v ↔ g∈pool ∧ v∈gateNames g := by
  simp only [around,List.mem_filter,List.contains_iff_mem]

def localCovered (f : CNF Nat) (source : List Gate) (v : Nat) : Bool :=
  (localRows f [v]).all fun r => (rows source).any fun q => contained q r

theorem localCovered_iff {f : CNF Nat} {source : List Gate} {v : Nat} :
    localCovered f source v=true ↔ ∀ r∈localRows f [v], ∃ q∈rows source, q ⊆ r := by
  simp only [localCovered,List.all_eq_true,List.any_eq_true,contained_iff]

def known (f : CNF Nat) (pool : List Gate) (v : Nat) : Bool :=
  let uses := around pool v
  decide (uses.length≤2) &&
    uses.all (fun g => (gateNames g).dedup.length == 3) &&
    localCovered f uses v

theorem known_iff {f : CNF Nat} {pool : List Gate} {v : Nat} :
    known f pool v=true ↔ (around pool v).length≤2 ∧
      (∀g∈around pool v, (gateNames g).Nodup) ∧ localCovered f (around pool v) v=true := by
  simp only [known,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    List.nodup_iff_length_dedup_eq,and_assoc]
  rfl

def seed (f : CNF Nat) (pool : List Gate) : List Nat := f.distinctVars.filter (known f pool)

def room (domain : List Nat) (g : Gate) : Bool :=
  decide (2≤((gateNames g).filter domain.contains).length)

theorem room_mono {before after : List Nat} (sub : before ⊆ after) {g : Gate} (good : room before g=true) :
    room after g=true := by
  have same : (((gateNames g).filter after.contains).filter before.contains)=
      (gateNames g).filter before.contains := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    cases seen : before.contains v
    · simp only [Bool.false_and]
    · have next := List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp seen))
      simp only [next,Bool.true_and]
  have keep : ((gateNames g).filter before.contains).Sublist ((gateNames g).filter after.contains) := by
    rw [← same]
    exact List.filter_sublist
  exact decide_eq_true ((of_decide_eq_true good : 2≤((gateNames g).filter before.contains).length).trans keep.length_le)

def trim (pool : List Gate) (domain : List Nat) : List Nat :=
  domain.filter (fun v => (around pool v).all (room domain))

theorem trim_subset (pool : List Gate) (domain : List Nat) : trim pool domain ⊆ domain :=
  fun _ h => (List.mem_filter.mp h).1

def settled (pool : List Gate) (domain : List Nat) : List Nat := (trim pool)^[domain.length] domain

private theorem trim_fixed_at (pool : List Gate) (k : Nat) (domain : List Nat) (enough : domain.length≤k) :
    trim pool ((trim pool)^[k] domain)=(trim pool)^[k] domain := by
  induction k generalizing domain with
  | zero =>
    have eq : domain=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst domain
    rfl
  | succ k ih =>
    by_cases same : trim pool domain=domain
    · simpa only [Function.iterate_fixed same] using same
    · have sub : (trim pool domain).Sublist domain := List.filter_sublist
      have drop := lt_of_le_of_ne sub.length_le (fun eq => same (sub.eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih (trim pool domain) (by omega)

theorem settled_fixed (pool : List Gate) (domain : List Nat) : trim pool (settled pool domain)=settled pool domain :=
  trim_fixed_at pool _ _ le_rfl

theorem settled_subset (pool : List Gate) (domain : List Nat) : settled pool domain ⊆ domain := by
  have le (k : Nat) : (trim pool)^[k] domain ⊆ domain := by
    induction k with
    | zero => exact List.Subset.refl domain
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => ih ((trim_subset ..) h)
  exact le _

theorem settled_greatest {pool : List Gate} {initial good : List Nat} (sub : good⊆initial)
    (fits : ∀ v∈good, ∀ g∈around pool v, room good g=true) : good ⊆ settled pool initial := by
  have stays (k : Nat) : good ⊆ (trim pool)^[k] initial := by
    induction k with
    | zero => exact sub
    | succ k ih =>
      intro v member
      rw [Function.iterate_succ_apply']
      exact List.mem_filter.mpr ⟨ih member,List.all_eq_true.mpr fun g used =>
        room_mono ih (fits v member g used)⟩
  exact stays _

def privateNames (f : CNF Nat) (pool : List Gate) : List Nat := settled pool (seed f pool)

def prepareWith (f : CNF Nat) (pool : List Gate) : CNF Nat := outsideRows f (privateNames f pool)

private theorem shape_at {f : CNF Nat} {pool : List Gate} {v : Nat} (hv : v∈privateNames f pool) :
    known f pool v=true ∧ ∀ g∈around pool v, room (privateNames f pool) g=true := by
  have present := settled_subset pool (seed f pool) hv
  have tracks : v∈trim pool (privateNames f pool) := settled_fixed pool _ ▸ hv
  exact ⟨(List.mem_filter.mp present).2, List.all_eq_true.mp (List.mem_filter.mp tracks).2⟩

private theorem rows_encode (gs : List Gate) : rows gs = NAE.encodeRows (gs.map gateNames) := by
  simp only [NeutralCycle.rows,NAE.encodeRows,List.flatMap_map]
  rfl

private theorem card_room {g : Gate} {domain : List Nat} (unique : (gateNames g).Nodup)
    (fits : room domain g=true) : 2≤((gateNames g).toFinset∩domain.toFinset).card := by
  let filtered := (gateNames g).filter domain.contains
  have names : filtered.toFinset=(gateNames g).toFinset∩domain.toFinset := by
    ext v
    simp [filtered]
  rw [← names,List.toFinset_card_of_nodup (unique.filter _)]
  exact of_decide_eq_true fits

theorem prepareWith_exact (f : CNF Nat) (pool : List Gate) (a : Nat → Bool) :
    (prepareWith f pool).eval a=true ↔
      ∃ b : Nat → Bool, (∀ v∉privateNames f pool, b v=a v) ∧ f.eval b=true := by
  let domain := privateNames f pool
  let gates := pool.filter (fun g => touches g domain)
  let graph := NAE.edgesOf (gates.map gateNames)
  have getGate {e : Finset Nat} (he : e∈graph) : ∃ g∈gates, e=(gateNames g).toFinset := by
    obtain ⟨r,hr,eq⟩ := NAE.mem_edgesOf.mp he
    obtain ⟨g,hg,same⟩ := List.mem_map.mp hr
    exact ⟨g,hg,eq.symm.trans (congrArg List.toFinset same).symm⟩
  have gateAt {g : Gate} (hg : g∈gates) :
      (gateNames g).Nodup ∧ room domain g=true := by
    obtain ⟨inPool,seen⟩ := List.mem_filter.mp hg
    obtain ⟨v,inGate,inDom⟩ := touches_iff.mp seen
    have used : g∈around pool v := mem_around.mpr ⟨inPool,inGate⟩
    exact ⟨(known_iff.mp (shape_at inDom).1).2.1 g used,(shape_at inDom).2 g used⟩
  have uniform : NAE.ThreeUniform graph := by
    intro e he
    obtain ⟨g,hg,rfl⟩ := getGate he
    rw [List.toFinset_card_of_nodup (gateAt hg).1]
    rfl
  have fit : ∀ e∈graph, 2≤(e∩domain.toFinset).card := by
    intro e he
    obtain ⟨g,hg,rfl⟩ := getGate he
    exact card_room (gateAt hg).1 (gateAt hg).2
  have few : UsesAtMostTwo graph domain.toFinset := by
    intro v hv
    have knownHere := (known_iff.mp (shape_at (List.mem_toFinset.mp hv)).1).1
    have sub : graph.filter (v∈·) ⊆ ((around pool v).map fun g => (gateNames g).toFinset).toFinset := by
      intro e he
      obtain ⟨g,hg,rfl⟩ := getGate (Finset.mem_filter.mp he).1
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,mem_around.mpr
        ⟨(List.mem_filter.mp hg).1,List.mem_toFinset.mp (Finset.mem_filter.mp he).2⟩,rfl⟩)
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rw [List.length_map] at bound
    exact bound.trans knownHere
  constructor
  · intro out
    obtain ⟨b,same,colored⟩ := exterior_extension graph domain.toFinset a uniform fit few
    have agrees (v : Nat) (off : v∉domain) : b v=a v := same v (fun used => off (List.mem_toFinset.mp used))
    have model : (rows gates).eval b=true := by
      rw [rows_encode]
      exact (NAE.encodeRows_coloring _ _).mpr colored
    refine ⟨b,agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases present : TwoTerminal.touches domain r
    · have keep : r∈outsideRows f domain := List.mem_filter.mpr ⟨hr,by simp [present]⟩
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp out r keep)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees l.1 ((TwoTerminal.mem_outside.mp keep).2 l hl)).trans yes⟩
    · obtain ⟨l,hl,seen⟩ := (TwoTerminal.touches_iff ..).mp present
      have nearby : r∈localRows f [l.1] := TwoTerminal.mem_local.mpr ⟨hr,l,hl,List.mem_cons_self⟩
      obtain ⟨q,hq,sub⟩ := localCovered_iff.mp (known_iff.mp (shape_at seen).1).2.2 r nearby
      obtain ⟨g,hg,has⟩ := List.mem_flatMap.mp hq
      have taken : g∈gates := List.mem_filter.mpr ⟨(mem_around.mp hg).1,
        touches_iff.mpr ⟨l.1,(mem_around.mp hg).2,seen⟩⟩
      obtain ⟨entry,insideRow,value⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp model q (List.mem_flatMap.mpr ⟨g,taken,has⟩))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨entry,sub insideRow,value⟩
  · rintro ⟨b,same,yes⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨orig,off⟩ := TwoTerminal.mem_outside.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r orig)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(same l.1 (off l hl)).symm.trans value⟩

theorem prepareWith_sat (f : CNF Nat) (pool : List Gate) : (prepareWith f pool).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (prepareWith_exact f pool a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(prepareWith_exact f pool a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

def prepare (f : CNF Nat) : CNF Nat := prepareWith f (NeutralCycle.ordered f)

theorem prepare_sublist (f : CNF Nat) : (prepare f).Sublist f := List.filter_sublist

def run (f : CNF Nat) : CNF Nat := prepare^[f.length] f

private theorem run_fixed_at (f : CNF Nat) (k : Nat) (enough : f.length≤k) :
    prepare (prepare^[k] f)=prepare^[k] f := by
  induction k generalizing f with
  | zero =>
    have empty : f=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst f
    rfl
  | succ k ih =>
    by_cases same : prepare f=f
    · simpa only [Function.iterate_fixed same] using same
    · have sub := prepare_sublist f
      have drop := lt_of_le_of_ne sub.length_le (fun eq => same (sub.eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih (prepare f) (by omega)

theorem run_fixed (f : CNF Nat) : prepare (run f)=run f :=
  run_fixed_at f _ le_rfl

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  have each (k : Nat) : (prepare^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (prepareWith_sat _ _).trans ih
  exact each _

theorem run_eq_of_steps {f : CNF Nat} {k : Nat} (bound : k≤f.length)
    (fixed : prepare (prepare^[k] f)=prepare^[k] f) : run f=prepare^[k] f := by
  rw [run,show f.length=(f.length-k)+k by omega,Function.iterate_add_apply,Function.iterate_fixed fixed]

def solve (f : CNF Nat) : Option Bool := NeutralCycle.reorderSolve (run f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f=some b) : b=true ↔ f.Satisfiable :=
  (NeutralCycle.reorderSolve_exact hit).trans (run_sat f)

end CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior
