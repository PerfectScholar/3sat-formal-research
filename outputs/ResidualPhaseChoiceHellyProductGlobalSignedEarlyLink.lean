import ResidualPhaseChoiceHellyProductGlobalSignedIncidenceTransfer

/-! Identify the same incidence classes before either representation is erased. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Barrier.DistinctEntry (reduceDistinct)
open Barrier.Entry (key)
open IncidenceAutarky (hasName same same_exact zone touch)

set_option maxHeartbeats 650000
set_option maxRecDepth 10000

attribute [local irreducible] signed input decode

local notation "Raw" => (fun f : CNF Nat => signed (reduceDistinct f))

def RowLink (f : CNF Nat) (q r : Clause Nat) : Prop :=
  (q.map (decode f)).toFinset = r.toFinset

noncomputable def back (f : CNF Nat) (n : Nat) : Nat := (decode f (n,false)).1

theorem encoded_has_source {f : CNF Nat} (plain : Plain f) {q : Clause Nat}
    (hq : q ∈ Raw f) : ∃ r ∈ input f, RowLink f q r := by
  change q ∈ signed (reduceDistinct f) at hq
  rw [signed] at hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  obtain ⟨r,hr,source⟩ := row_source hw
  exact ⟨r,hr,source_clause_roundtrip hr (plain r hr) source⟩

theorem source_has_encoded {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {r : Clause Nat} (hr : r ∈ input f) : ∃ q ∈ Raw f, RowLink f q r :=
  (formula_roundtrip plain antichain r.toFinset).mpr ⟨r,hr,rfl⟩

theorem linked_lit {f : CNF Nat} {q r : Clause Nat} (link : RowLink f q r) (l : Lit) :
    l ∈ r ↔ ∃ m ∈ q, decode f m = l := by
  change (q.map (decode f)).toFinset = r.toFinset at link
  rw [← List.mem_toFinset,← link,List.mem_toFinset,List.mem_map]

theorem back_of_literal {f : CNF Nat} {q : Clause Nat}
    (hq : q ∈ Raw f) {l : Lit} (hl : l ∈ q) : back f l.1 = (decode f l).1 :=
  decode_name_at hq hl

private theorem name_class {f : CNF Nat} {n : Nat} (live : n ∈ (Raw f).vars) :
    ∃ k ∈ classes f, key k = n := by
  obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp live
  exact raw_literal_class hq hb

theorem back_of_bit {f : CNF Nat} {n : Nat} (live : n ∈ (Raw f).vars) (b : Bool) :
    back f n = (decode f (n,b)).1 := by
  obtain ⟨k,hk,eq⟩ := name_class live
  rw [← eq,back,decode_key hk,decode_key hk]
  exact (origin_name_iff hk hk false b).mpr rfl

private theorem back_inj {f : CNF Nat} {n m : Nat}
    (hn : n ∈ (Raw f).vars) (hm : m ∈ (Raw f).vars) (sameName : back f n = back f m) : n = m := by
  obtain ⟨q,hq,a,ha⟩ := CNF.mem_vars.mp hn
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hm
  exact (decode_name_congr hq hr ha hb).mp
    ((back_of_bit hn a).symm.trans (sameName.trans (back_of_bit hm b)))

theorem back_lives {f : CNF Nat} (plain : Plain f) {n : Nat} (hn : n ∈ (Raw f).vars) :
    back f n ∈ (input f).vars := by
  obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp hn
  obtain ⟨r,hr,link⟩ := encoded_has_source plain hq
  have decoded : decode f (n,b) ∈ r := (linked_lit link _).mpr ⟨_,hb,rfl⟩
  rw [back_of_bit hn b]
  exact CNF.mem_vars.mpr ⟨r,hr,(decode f (n,b)).2,decoded⟩

theorem back_finds {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {v : Nat} (hv : v ∈ (input f).vars) : ∃ n ∈ (Raw f).vars, back f n = v := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨q,hq,link⟩ := source_has_encoded plain antichain hr
  obtain ⟨⟨n,c⟩,hn,eq⟩ := (linked_lit link _).mp hb
  refine ⟨n,CNF.mem_vars.mpr ⟨q,hq,c,hn⟩,?_⟩
  exact (back_of_literal hq hn).trans (congrArg Prod.fst eq)

theorem linked_name {f : CNF Nat} {q r : Clause Nat} (hq : q ∈ Raw f)
    (link : RowLink f q r) {n : Nat} (hn : n ∈ (Raw f).vars) :
    hasName q n = hasName r (back f n) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro seen
    obtain ⟨⟨m,b⟩,hm,eq⟩ := row_name seen
    change m = n at eq
    subst m
    have inside : decode f (n,b) ∈ r := (linked_lit link _).mpr ⟨_,hm,rfl⟩
    exact List.any_eq_true.mpr ⟨_,inside,beq_iff_eq.mpr (back_of_bit hn b).symm⟩
  · intro seen
    obtain ⟨l,hl,eq⟩ := row_name seen
    obtain ⟨⟨m,b⟩,hm,decoded⟩ := (linked_lit link l).mp hl
    have oldEq : back f m = back f n := (back_of_literal hq hm).trans ((congrArg Prod.fst decoded).trans eq)
    have newEq : m = n := back_inj (CNF.mem_vars.mpr ⟨q,hq,b,hm⟩) hn oldEq
    exact List.any_eq_true.mpr ⟨(m,b),hm,beq_iff_eq.mpr newEq⟩

theorem linked_variable_class {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {n m : Nat} (hn : n ∈ (Raw f).vars) (hm : m ∈ (Raw f).vars) :
    same (Raw f) n m = same (input f) (back f n) (back f m) := by
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  constructor
  · intro eq r hr
    obtain ⟨q,hq,link⟩ := source_has_encoded plain antichain hr
    rw [← linked_name hq link hn,← linked_name hq link hm]
    exact eq q hq
  · intro eq q hq
    obtain ⟨r,hr,link⟩ := encoded_has_source plain hq
    rw [linked_name hq link hn,linked_name hq link hm]
    exact eq r hr

theorem linked_zone {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {n : Nat} (hn : n ∈ (Raw f).vars) (v : Nat) :
    v ∈ zone (input f) (back f n) ↔ ∃ m ∈ zone (Raw f) n, back f m = v := by
  simp only [zone,List.mem_filter,CNF.mem_distinctVars]
  constructor
  · rintro ⟨hv,his⟩
    obtain ⟨m,hm,eq⟩ := back_finds plain antichain hv
    refine ⟨m,⟨hm,?_⟩,eq⟩
    rwa [linked_variable_class plain antichain hn hm,eq]
  · rintro ⟨m,⟨hm,his⟩,rfl⟩
    exact ⟨back_lives plain hm,(linked_variable_class plain antichain hn hm) ▸ his⟩

theorem linked_zone_mem {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {n m : Nat} (hn : n ∈ (Raw f).vars) (hm : m ∈ (Raw f).vars) :
    back f m ∈ zone (input f) (back f n) ↔ m ∈ zone (Raw f) n := by
  rw [linked_zone plain antichain hn]
  constructor
  · rintro ⟨x,hx,eq⟩
    have live := CNF.mem_distinctVars.mp (List.mem_filter.mp hx).1
    exact (back_inj live hm eq) ▸ hx
  · exact fun hx => ⟨m,hx,rfl⟩

theorem linked_touch {f : CNF Nat} (plain : Plain f) (antichain : Antichain f)
    {n : Nat} (hn : n ∈ (Raw f).vars) {q r : Clause Nat} (hq : q ∈ Raw f)
    (link : RowLink f q r) :
    touch (zone (Raw f) n) q = touch (zone (input f) (back f n)) r := by
  apply Bool.eq_iff_iff.mpr
  simp only [touch,List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨m,b⟩,hm,marked⟩
    have live : m ∈ (Raw f).vars := CNF.mem_vars.mpr ⟨q,hq,b,hm⟩
    refine ⟨decode f (m,b),(linked_lit link _).mpr ⟨_,hm,rfl⟩,?_⟩
    rw [← back_of_bit live b]
    exact (linked_zone_mem plain antichain hn live).mpr marked
  · rintro ⟨l,hl,marked⟩
    obtain ⟨⟨m,b⟩,hm,eq⟩ := (linked_lit link l).mp hl
    have live : m ∈ (Raw f).vars := CNF.mem_vars.mpr ⟨q,hq,b,hm⟩
    rw [← eq,← back_of_bit live b] at marked
    exact ⟨(m,b),hm,(linked_zone_mem plain antichain hn live).mp marked⟩

theorem linked_full_literal {f : CNF Nat} (plain : Plain f)
    {q r : Clause Nat} (hq : q ∈ Raw f) (link : RowLink f q r)
    {n : Nat} (hn : n ∈ (Raw f).vars) (b : Bool) :
    (n,b) ∈ q ↔ decode f (n,b) ∈ r := by
  obtain ⟨k,hk,eq⟩ := name_class hn
  change q ∈ signed (reduceDistinct f) at hq
  rw [signed] at hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  obtain ⟨s,hs,trace⟩ := row_source hw
  have same : s.toFinset = r.toFinset := (source_clause_roundtrip hs (plain s hs) trace).symm.trans link
  rw [← eq, decode_key hk,row_source_spec trace hk b,← List.mem_toFinset,same,List.mem_toFinset]

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
