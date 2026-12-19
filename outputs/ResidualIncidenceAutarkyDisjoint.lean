import ResidualIncidenceAutarky

/-! Separate the incidence eraser across disjoint sets of variables. -/
namespace CanonicalResidual.IncidenceAutarky

open Cslib.Logic.PL

set_option maxHeartbeats 650000
set_option maxRecDepth 9000

theorem has_name_exact {r : Clause Nat} {v : Nat} :
    hasName r v = true ↔ ∃ b : Bool,(v,b) ∈ r := by
  constructor
  · intro seen
    obtain ⟨⟨n,b⟩,hl,same⟩ := List.any_eq_true.mp seen
    have eq : n = v := beq_iff_eq.mp same
    subst n
    exact ⟨b,hl⟩
  · rintro ⟨b,hl⟩
    exact List.any_eq_true.mpr ⟨(v,b),hl,by simp⟩

private theorem names_of_rows {f g h : CNF Nat}
    (rows : ∀ r : Clause Nat, r ∈ f ↔ r ∈ g ∨ r ∈ h) (v : Nat) :
    v ∈ f.vars ↔ v ∈ g.vars ∨ v ∈ h.vars := by
  constructor
  · intro hx
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hx
    rcases (rows r).mp hr with left | right
    · exact Or.inl (CNF.mem_vars.mpr ⟨r,left,b,hl⟩)
    · exact Or.inr (CNF.mem_vars.mpr ⟨r,right,b,hl⟩)
  · rintro (left | right)
    · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp left
      exact CNF.mem_vars.mpr ⟨r,(rows r).mpr (Or.inl hr),b,hl⟩
    · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp right
      exact CNF.mem_vars.mpr ⟨r,(rows r).mpr (Or.inr hr),b,hl⟩

private theorem absent_name {f : CNF Nat} {r : Clause Nat} {v : Nat}
    (used : r ∈ f) (absent : v ∉ f.vars) : hasName r v = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨b,hb⟩ := has_name_exact.mp yes
  exact absent (CNF.mem_vars.mpr ⟨r,used,b,hb⟩)

theorem zone_on_disjoint_side {f g h : CNF Nat}
    (rows : ∀ r : Clause Nat, r ∈ f ↔ r ∈ g ∨ r ∈ h)
    (disjoint : ∀ v ∈ g.vars, v ∉ h.vars) {v : Nat} (live : v ∈ g.vars) (w : Nat) :
    w ∈ zone f v ↔ w ∈ zone g v := by
  simp only [zone,List.mem_filter,CNF.mem_distinctVars,same_exact]
  constructor
  · rintro ⟨_,equal⟩
    have seen : w ∈ g.vars := by
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
      have nameV := has_name_exact.mpr ⟨b,hl⟩
      have nameW := (equal r ((rows r).mpr (Or.inl hr))).symm.trans nameV
      obtain ⟨c,hc⟩ := has_name_exact.mp nameW
      exact CNF.mem_vars.mpr ⟨r,hr,c,hc⟩
    exact ⟨seen,fun r hr => equal r ((rows r).mpr (Or.inl hr))⟩
  · rintro ⟨seen,equal⟩
    refine ⟨(names_of_rows rows _).mpr (Or.inl seen),?_⟩
    intro r hr
    rcases (rows r).mp hr with left | right
    · exact equal r left
    · rw [absent_name right (disjoint v live),absent_name right (disjoint w seen)]

private theorem touch_congr {xs ys : Names} (same : ∀ v, v ∈ xs ↔ v ∈ ys) (r : Clause Nat) :
    touch xs r = touch ys r := by
  apply Bool.eq_iff_iff.mpr
  simp only [touch,List.any_eq_true,List.contains_iff_mem,same]

private theorem inside_congr {xs ys : Names} (same : ∀ v, v ∈ xs ↔ v ∈ ys) (r : Clause Nat) :
    inside xs r = inside ys r := by
  apply List.filter_congr
  intro l _
  exact Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same l.1)

private theorem touch_anchor {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {v : Nat}
    (touched : touch (zone f v) r = true) : hasName r v = true := by
  obtain ⟨l,hl,seen⟩ := List.any_eq_true.mp touched
  have same := (same_exact f v l.1).mp (List.mem_filter.mp (List.contains_iff_mem.mp seen)).2
  exact (same r hr).trans (List.any_eq_true.mpr ⟨l,hl,by simp⟩)

private theorem zone_missing_side {f g h : CNF Nat}
    (rows : ∀ r : Clause Nat, r ∈ f ↔ r ∈ g ∨ r ∈ h)
    (disjoint : ∀ v ∈ g.vars, v ∉ h.vars) {v : Nat} (live : v ∈ g.vars) :
    missing f (zone f v) = true ↔ missing g (zone g v) = true := by
  rw [missing_exact (zone_nodup f v) (zone_covers f v),
    missing_exact (zone_nodup g v) (zone_covers g v)]
  have same := zone_on_disjoint_side rows disjoint live
  constructor
  · rintro ⟨a,cert⟩
    refine ⟨a,fun r hr touchG => ?_⟩
    rw [← inside_congr same r]
    exact cert r ((rows r).mpr (Or.inl hr)) ((touch_congr same r).trans touchG)
  · rintro ⟨a,cert⟩
    refine ⟨a,fun r hr touchF => ?_⟩
    rw [inside_congr same r]
    have touchG := (touch_congr same r).symm.trans touchF
    rcases (rows r).mp hr with left | right
    · exact cert r left touchG
    · have yes := touch_anchor hr touchF
      rw [absent_name right (disjoint v live)] at yes
      contradiction

theorem drops_iff_zone (f : CNF Nat) (r : Clause Nat) :
    (selected f).any (fun ns => touch ns r) = true ↔
      ∃ v ∈ f.vars, missing f (zone f v) = true ∧ touch (zone f v) r = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨ns,used,touched⟩
    obtain ⟨group,admitted⟩ := List.mem_filter.mp used
    obtain ⟨v,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp group)
    exact ⟨v,CNF.mem_distinctVars.mp live,admitted,touched⟩
  · rintro ⟨v,live,admitted,touched⟩
    exact ⟨zone f v,List.mem_filter.mpr
      ⟨List.mem_dedup.mpr (List.mem_map_of_mem (CNF.mem_distinctVars.mpr live)),admitted⟩,touched⟩

private theorem kept_on_side {f g h : CNF Nat}
    (rows : ∀ r : Clause Nat, r ∈ f ↔ r ∈ g ∨ r ∈ h)
    (disjoint : ∀ v ∈ g.vars, v ∉ h.vars) {r : Clause Nat} (used : r ∈ g) :
    kept (selected f) r = kept (selected g) r := by
  have drops : (selected f).any (fun ns => touch ns r) = (selected g).any (fun ns => touch ns r) := by
    apply Bool.eq_iff_iff.mpr
    rw [drops_iff_zone,drops_iff_zone]
    constructor
    · rintro ⟨v,_,admitted,touched⟩
      obtain ⟨b,hb⟩ := has_name_exact.mp (touch_anchor ((rows r).mpr (Or.inl used)) touched)
      have live := CNF.mem_vars.mpr ⟨r,used,b,hb⟩
      have same := zone_on_disjoint_side rows disjoint live
      exact ⟨v,live,(zone_missing_side rows disjoint live).mp admitted,
        (touch_congr same r).symm.trans touched⟩
    · rintro ⟨v,live,admitted,touched⟩
      have inWhole := (names_of_rows rows v).mpr (Or.inl live)
      have same := zone_on_disjoint_side rows disjoint live
      exact ⟨v,inWhole,(zone_missing_side rows disjoint live).mpr admitted,
        (touch_congr same r).trans touched⟩
  simp only [kept,drops]

theorem erase_append_disjoint (f g : CNF Nat) (disjoint : ∀ v ∈ f.vars,v ∉ g.vars) :
    erase (f ++ g) = erase f ++ erase g := by
  simp only [erase,List.filter_append]
  have left : f.filter (kept (selected (f++g))) = f.filter (kept (selected f)) := by
    apply List.filter_congr
    intro r hr
    exact kept_on_side (fun _ => List.mem_append) disjoint hr
  have right : g.filter (kept (selected (f++g))) = g.filter (kept (selected g)) := by
    apply List.filter_congr
    intro r hr
    apply kept_on_side (fun _ => List.mem_append.trans or_comm) _ hr
    exact fun v hv hf => disjoint v hf hv
  rw [left,right]

end CanonicalResidual.IncidenceAutarky
