import ResidualAffineObservationRankPrivateGroupExteriorEliminate

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable deny deny_exact)
open AffineRelativeBasis (select)
open PrivateGroupMass (locked locked_exact remainder mem_remainder)
open Phases (Input)
open PrivateRank.Components (parts fibre_exact)

set_option maxHeartbeats 2450000
set_option maxRecDepth 17500

abbrev Context := Input × (List (CNF Nat) × CNF Nat)

def describe (q : Query) (g : CNF Nat) : Context :=
  let rest := remainder q.2 g
  let p : Input := ((q.1,rest.distinctVars),g)
  (p,(parts p,rest))

def ready (cap : Nat) (c : Context) : Bool :=
  c.2.1.all fun g => decide ((PrivateRank.frame (c.1.1,g)).2.length ≤ cap)

theorem ready_exact (cap : Nat) (c : Context) : ready cap c = true ↔
    ∀ g ∈ c.2.1, (PrivateRank.frame (c.1.1,g)).2.length ≤ cap := by
  simp [ready,List.all_eq_true]

def exclusions (cap : Nat) (c : Context) : List Equations :=
  (c.2.1.flatMap (fun g => partRegions cap (c.1.1,g)) ++ c.2.2.map deny).dedup

def presentation (cap : Nat) (c : Context) : Problem := (image c.1.1.1 c.1.1.2,exclusions cap c)

private theorem deny_support {c : Clause Nat} {e : AffineRows.Eqn} (he : e ∈ deny c) :
    e.vars ⊆ c.map Prod.fst := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  have equal : v = l.1 := List.mem_singleton.mp hv
  exact equal.symm ▸ List.mem_map_of_mem hl

private theorem rest_scope {q : Query} {g : CNF Nat} {c : Clause Nat} (hc : c ∈ remainder q.2 g) :
    c.map Prod.fst ⊆ (remainder q.2 g).distinctVars := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)

theorem presentation_support (cap : Nat) (q : Query) (g : CNF Nat) :
    ∀ O ∈ (presentation cap (describe q g)).2, ∀ e ∈ O,
      e.vars ⊆ (remainder q.2 g).distinctVars := by
  intro O used e he
  have listed := List.mem_dedup.mp used
  rcases List.mem_append.mp listed with bad | keep
  · obtain ⟨p,hp,region⟩ := List.mem_flatMap.mp bad
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp region
    exact image_support _ _ e he
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp keep
    exact fun _ hv => rest_scope hc (deny_support he hv)

private theorem holds_read_eq {F : Equations} {ns : List Nat} {a b : Assignment}
    (support : ∀ e ∈ F, e.vars ⊆ ns) (same : ∀ v ∈ ns,b v = a v) :
    F.Holds b ↔ F.Holds a := by
  unfold AffineSystem.Holds
  apply forall₂_congr
  intro e he
  unfold AffineEquation.Holds
  rw [List.map_congr_left (fun v hv => same v (support e he hv))]

theorem blocks_extensional (cap : Nat) (q : Query) (g : CNF Nat)
    {a b : Assignment} (same : ∀ v ∈ (remainder q.2 g).distinctVars, b v = a v) :
    Blocks (presentation cap (describe q g)) b ↔ Blocks (presentation cap (describe q g)) a := by
  unfold Blocks
  exact and_congr (holds_read_eq (image_support q.1 (remainder q.2 g).distinctVars) same)
    (forall₂_congr fun O used => not_congr (holds_read_eq (presentation_support cap q g O used) same))

private theorem avoids_part_regions {cap : Nat} {p : Input} {a : Assignment} (base : p.1.1.Holds a)
    (fits : ∀ b ∈ parts p, (PrivateRank.frame (p.1,b)).2.length ≤ cap) :
    (∀ O ∈ (parts p).flatMap (fun b => partRegions cap (p.1,b)), ¬ O.Holds a) ↔
      Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  rw [fibre_exact base]
  constructor
  · intro avoids b hb
    by_contra no
    obtain ⟨O,hO,held⟩ := (partRegions_exact (fits b hb) base).mpr no
    exact avoids O (List.mem_flatMap.mpr ⟨b,hb,hO⟩) held
  · intro lifts O seen held
    obtain ⟨b,hb,hO⟩ := List.mem_flatMap.mp seen
    exact (partRegions_exact (fits b hb) base).mp ⟨O,hO,held⟩ (lifts b hb)

theorem presentation_on_model {cap : Nat} {q : Query} {g : CNF Nat}
    (fits : ready cap (describe q g) = true) {a : Assignment} (base : q.1.Holds a) :
    Blocks (presentation cap (describe q g)) a ↔ (remainder q.2 g).eval a = true ∧
      Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  let p : Input := (describe q g).1
  have active : (image q.1 (remainder q.2 g).distinctVars).Holds a :=
    (image_exact ..).mpr ⟨a,base,fun _ _ => rfl⟩
  have regions := avoids_part_regions (p := p) base ((ready_exact ..).mp fits)
  have keep : (∀ O ∈ (remainder q.2 g).map deny, ¬ O.Holds a) ↔ (remainder q.2 g).eval a = true := by
    rw [CNF.eval_eq_true_iff]
    simp only [List.forall_mem_map,deny_exact,Bool.not_eq_false]
  simp only [Blocks,presentation,exclusions,describe,active,true_and,List.mem_dedup,
    List.forall_mem_append]
  exact ((regions.and keep).trans and_comm)

theorem presentation_exact {cap : Nat} {q : Query} {g : CNF Nat}
    (sub : g ⊆ q.2) (fits : ready cap (describe q g) = true) :
    HasBlock (presentation cap (describe q g)) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,holds⟩
    obtain ⟨b,hb,views⟩ := (image_exact ..).mp holds.1
    have translated := (blocks_extensional cap q g views).mpr holds
    obtain ⟨other,⟨c,hc,group⟩⟩ := (presentation_on_model fits hb).mp translated
    obtain ⟨base,same⟩ := (locked_exact ..).mp hc
    refine ⟨c,base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases there : r ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group r there
    · have left := mem_remainder.mpr ⟨hr,there⟩
      have agrees : r.eval c = r.eval b := Clause.eval_congr fun l hl => same l.1
        (rest_scope left (List.mem_map_of_mem hl))
      exact agrees.trans ((CNF.eval_eq_true_iff ..).mp other r left)
  · rintro ⟨a,ha,model⟩
    have every := (CNF.eval_eq_true_iff ..).mp model
    have keep : (remainder q.2 g).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun c hc => every c (mem_remainder.mp hc).1
    have repair : Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) :=
      ⟨a,(locked_exact ..).mpr ⟨ha,fun _ _ => rfl⟩,(CNF.eval_eq_true_iff ..).mpr fun r hr => every r (sub hr)⟩
    exact ⟨a,(presentation_on_model fits ha).mpr ⟨keep,repair⟩⟩

/-- A requested group must be contained in the source. Every supported
exterior restriction is retained in the returned mixed query. -/
def reduce (cap : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  let c := describe q g
  if (g.all q.2.contains) && ready cap c then some (Readings.compile (presentation cap c)) else none

theorem reduce_conditions {cap : Nat} {q : Query} {g : CNF Nat} {x : Query} (hit : reduce cap q g = some x) :
    (g ⊆ q.2) ∧ ready cap (describe q g) = true ∧ x = Readings.compile (presentation cap (describe q g)) := by
  by_cases enabled : (g.all q.2.contains && ready cap (describe q g)) = true
  · have same : Readings.compile (presentation cap (describe q g)) = x := by simpa [reduce,enabled] using hit
    obtain ⟨sub,fit⟩ := Bool.and_eq_true_iff.mp enabled
    exact ⟨fun c hc => List.contains_iff_mem.mp (List.all_eq_true.mp sub c hc),fit,same.symm⟩
  · simp [reduce,enabled] at hit

theorem reduce_exact {cap : Nat} {q : Query} {g : CNF Nat} {x : Query} (hit : reduce cap q g = some x) :
    Satisfiable x ↔ Satisfiable q := by
  obtain ⟨sub,fits,rfl⟩ := reduce_conditions hit
  exact (Readings.compile_exact _).trans (presentation_exact sub fits)

theorem image_rank_eq {F : Equations} (ns : List Nat) (live : XORSAT.Satisfiable F) :
    rank (image F ns) ns = rank F ns := by
  have projected (a : Assignment) (ha : F.Holds a) : (image F ns).Holds a :=
    (image_exact ..).mpr ⟨a,ha,fun _ _ => rfl⟩
  have active : XORSAT.Satisfiable (image F ns) := by
    obtain ⟨a,ha⟩ := live
    exact ⟨a,projected a ha⟩
  have within (v : Nat) (h : v ∈ cutBasis F ns) : v ∈ ns :=
    List.mem_dedup.mp ((cutBasis_sublist F ns).subset h)
  apply Nat.le_antisymm
  · apply cutBasis_minimal active ns (cutBasis F ns)
    intro a b ha hb equal v hv
    obtain ⟨x,hx,xreads⟩ := (image_exact ..).mp ha
    obtain ⟨y,hy,yreads⟩ := (image_exact ..).mp hb
    have basisSame : ∀ i ∈ cutBasis F ns, x i = y i :=
      fun i hi => (xreads i (within i hi)).trans ((equal i hi).trans (yreads i (within i hi)).symm)
    exact (xreads v hv).symm.trans ((cutBasis_determines hx hy basisSame v hv).trans (yreads v hv))
  · have writes (want : Assignment) : ∃ a, (image F ns).Holds a ∧
        ∀ v ∈ cutBasis F ns, a v = want v := by
      obtain ⟨a,ha,same⟩ := cutBasis_realizes live ns want
      exact ⟨a,projected a ha,same⟩
    exact free_length_le_rank (cutBasis_nodup F ns) within writes

theorem reduce_rank_bound {cap : Nat} {q : Query} {g : CNF Nat} {x : Query}
    (hit : reduce cap q g = some x) (live : XORSAT.Satisfiable q.1) :
    observationRank x ≤ rank q.1 (remainder q.2 g).distinctVars := by
  obtain ⟨_,_,rfl⟩ := reduce_conditions hit
  obtain ⟨a,ha⟩ := live
  have projected : XORSAT.Satisfiable (presentation cap (describe q g)).1 :=
    ⟨a,(image_exact ..).mpr ⟨a,ha,fun _ _ => rfl⟩⟩
  exact (Readings.observation_rank_bound projected (presentation_support cap q g)).trans_eq
    (image_rank_eq _ ⟨a,ha⟩)

theorem reduce_rank_strict {cap : Nat} {q : Query} {g : CNF Nat} {x : Query}
    (hit : reduce cap q g = some x) (live : XORSAT.Satisfiable q.1)
    (privateChange : PrivateDirection.Varies q.1 q.2.distinctVars (remainder q.2 g).distinctVars) :
    observationRank x < observationRank q := by
  have sub : (remainder q.2 g).distinctVars ⊆ q.2.distinctVars := by
    intro v hv
    obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,(mem_remainder.mp hc).1,b,lit⟩)
  exact (reduce_rank_bound hit live).trans_lt ((PrivateDirection.varies_iff_rank_lt live sub).mp privateChange)

private theorem old_region_of_row {p : Problem} {r : Clause Nat} (used : r ∈ (Readings.compile p).2) :
    ∃ O ∈ p.2, XORSAT.Satisfiable (O ++ p.1) ∧ r.length = (select p.1 O).length := by
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp used
  obtain ⟨O,hO,rfl⟩ := List.mem_map.mp hE
  obtain ⟨seen,live⟩ := List.mem_filter.mp hO
  exact ⟨O,seen,(XORSAT.solve_eq_true_iff _).mp live,List.length_map _⟩

private theorem part_sub {p : Input} {g : CNF Nat} (seen : g ∈ parts p) : g ⊆ p.2 := by
  intro r h
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp seen
  obtain ⟨E,used,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  exact hc

theorem reduce_width {cap width : Nat} {q : Query} {g : CNF Nat} {x : Query}
    (hit : reduce cap q g = some x) (small : ∀ c ∈ q.2, c.length ≤ width) {r : Clause Nat} (used : r ∈ x.2) :
    r.length ≤ width*2^cap := by
  obtain ⟨sub,fits,rfl⟩ := reduce_conditions hit
  obtain ⟨O,seen,live,size⟩ := old_region_of_row used
  rw [size]
  rcases List.mem_append.mp (List.mem_dedup.mp seen) with blockers | unchanged
  · obtain ⟨part,hp,region⟩ := List.mem_flatMap.mp blockers
    let p : Input := ((q.1,(remainder q.2 g).distinctVars),part)
    have fit := (ready_exact cap (describe q g)).mp fits _ hp
    have rowsSmall (c : Clause Nat) (hc : c ∈ part) : c.length ≤ width :=
      small c (sub (part_sub hp hc))
    obtain ⟨D,hD,bound⟩ := partRegions_rank_bound (p := p) region live
    exact bound.trans ((partDenials_width fit rowsSmall hD).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) fit)))
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp unchanged
    have wires : (deny c).length ≤ width := by
      simpa [deny] using small c (mem_remainder.mp hc).1
    exact (AffineRelativeBasis.select_length _ _).trans (wires.trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left width (Nat.one_le_pow _ _ (by decide))))


end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate

