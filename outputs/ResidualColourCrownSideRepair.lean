import ResidualColourCrownSaturationNative
import ResidualProbeSharedSeedPairBipartite

/-! Repair a three-colour instance by erasing edges strictly inside a region with a dense boundary. -/
namespace CanonicalResidual.ColourApexFold.CrownSideRepair

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
  (Bipartite coloring recognizes_bipartite)
open Cslib.Complexity

def boundary (g : Graph) (r : List Nat) : List Nat :=
  g.1.filter fun x => !r.contains x && r.any (adjacent g x)

def stems (g : Graph) (r : List Nat) : List Nat :=
  r.dedup.filter fun x => (boundary g r).any (adjacent g x)

def interior (g : Graph) (r : List Nat) : List Nat :=
  r.filter fun x => !(stems g r).contains x

def misses (g : Graph) (ss : List Nat) (x : Nat) : List Nat :=
  ss.filter fun s => !adjacent g x s

def erase (g : Graph) (inside : List Nat) : Graph :=
  (g.1,g.2.filter fun e => !(inside.contains e.1 && inside.contains e.2))

def valid (g : Graph) (r : List Nat) : Bool :=
  let ss := stems g r
  let ts := interior g r
  (r.all g.1.contains) &&
  (ss.all fun u => ss.all fun v => !adjacent g u v) &&
  (TwoSAT.solve (coloring (induce g ts).2)) &&
  ((boundary g r).all fun x => decide (3 * (misses g ss x).length < ss.length))

theorem mem_boundary {g : Graph} {r : List Nat} {x : Nat} :
    x ∈ boundary g r ↔ x ∈ g.1 ∧ x ∉ r ∧ ∃ s ∈ r, adjacent g x s = true := by
  simp only [boundary,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
    List.any_eq_true]

theorem mem_stems {g : Graph} {r : List Nat} {x : Nat} :
    x ∈ stems g r ↔ x ∈ r ∧ ∃ s ∈ boundary g r, adjacent g x s = true := by
  simp only [stems,List.mem_filter,List.mem_dedup,List.any_eq_true]

theorem mem_interior {g : Graph} {r : List Nat} {x : Nat} :
    x ∈ interior g r ↔ x ∈ r ∧ x ∉ stems g r := by
  simp only [interior,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

theorem stems_nodup (g : Graph) (r : List Nat) : (stems g r).Nodup :=
  (List.nodup_dedup _).filter _

theorem mem_misses {g : Graph} {ss : List Nat} {x s : Nat} :
    s ∈ misses g ss x ↔ s ∈ ss ∧ adjacent g x s = false := by
  simp only [misses,List.mem_filter,Bool.not_eq_true']

theorem erase_adjacent {g : Graph} {inside : List Nat} {u v : Nat} :
    adjacent (erase g inside) u v = true ↔ adjacent g u v = true ∧ ¬(u ∈ inside ∧ v ∈ inside) := by
  simp only [adjacent_iff,erase,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem,Bool.and_eq_true]
  tauto

theorem valid_iff {g : Graph} {r : List Nat} : valid g r = true ↔
    r ⊆ g.1 ∧
    (∀ u ∈ stems g r,∀ v ∈ stems g r,adjacent g u v = false) ∧
    Bipartite (induce g (interior g r)).2 ∧
    (∀ x ∈ boundary g r,3 * (misses g (stems g r) x).length < (stems g r).length) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,Bool.not_eq_true',
    recognizes_bipartite,decide_eq_true_eq,and_assoc]
  rfl

private theorem common_stem {g : Graph} {r : List Nat} (ok : valid g r = true)
    {a b c : Nat} (ha : a ∈ boundary g r) (hb : b ∈ boundary g r) (hc : c ∈ boundary g r) :
    ∃ s ∈ stems g r,adjacent g a s = true ∧ adjacent g b s = true ∧ adjacent g c s = true := by
  by_contra! absent
  let ss := stems g r
  have cover : ss ⊆ misses g ss a ++ misses g ss b ++ misses g ss c := by
    intro s hs
    cases aFit : adjacent g a s
    · exact List.mem_append_left _ (List.mem_append_left _ (mem_misses.mpr ⟨hs,aFit⟩))
    cases bFit : adjacent g b s
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_misses.mpr ⟨hs,bFit⟩))
    cases cFit : adjacent g c s
    · exact List.mem_append_right _ (mem_misses.mpr ⟨hs,cFit⟩)
    exact (absent s hs aFit bFit cFit).elim
  have bound : ss.length ≤ (misses g ss a).length + (misses g ss b).length + (misses g ss c).length := by
    simpa only [List.length_append] using (stems_nodup g r).length_le_of_subset cover
  have dense := (valid_iff.mp ok).2.2.2
  have first := dense a ha
  have second := dense b hb
  have third := dense c hc
  change 3 * (misses g ss a).length < ss.length at first
  change 3 * (misses g ss b).length < ss.length at second
  change 3 * (misses g ss c).length < ss.length at third
  omega

private theorem free_colour {g : Graph} {r : List Nat} (ok : valid g r = true)
    {paint : Nat → Fin 3} (proper : Proper (erase g (interior g r)) paint) :
    ∃ spare : Fin 3,∀ x ∈ boundary g r,paint x ≠ spare := by
  by_contra! full
  obtain ⟨a,ha,ca⟩ := full 0
  obtain ⟨b,hb,cb⟩ := full 1
  obtain ⟨c,hc,cc⟩ := full 2
  obtain ⟨s,hs,as_,bs,cs⟩ := common_stem ok ha hb hc
  have live : s ∈ g.1 := (valid_iff.mp ok).1 (mem_stems.mp hs).1
  have rules (x : Nat) (hx : x ∈ boundary g r) (hit : adjacent g x s = true) : paint x ≠ paint s := by
    have outside : x ∉ interior g r := fun inside => (mem_boundary.mp hx).2.1 (mem_interior.mp inside).1
    exact proper x (mem_boundary.mp hx).1 s live (erase_adjacent.mpr ⟨hit,fun both => outside both.1⟩)
  have first := rules a ha as_
  have second := rules b hb bs
  have third := rules c hc cs
  rw [ca] at first
  rw [cb] at second
  rw [cc] at third
  have colours : paint s = 0 ∨ paint s = 1 ∨ paint s = 2 := by
    have three (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> decide
    exact three _
  rcases colours with zero | one | two
  · exact first zero.symm
  · exact second one.symm
  · exact third two.symm

private def sideColour (spare : Fin 3) (light : Bool) : Fin 3 := spare + (if light then 1 else 2)

private theorem side_colour_ne (c : Fin 3) (b : Bool) : sideColour c b ≠ c := by
  fin_cases c <;> cases b <;> decide

private theorem side_colour_injective (c : Fin 3) : Function.Injective (sideColour c) := by
  intro a b
  fin_cases c <;> cases a <;> cases b <;> decide

theorem erase_models_of_spare {g : Graph} {r : List Nat}
    (independent : ∀ u ∈ stems g r,∀ v ∈ stems g r,adjacent g u v = false)
    (bipartite : Bipartite (induce g (interior g r)).2)
    {paint : Nat → Fin 3} {spare : Fin 3} (free : ∀ x ∈ boundary g r,paint x ≠ spare)
    (proper : Proper (erase g (interior g r)) paint) :
    ∃ extend : Nat → Fin 3,Proper g extend ∧ ∀ x, x ∉ r → extend x = paint x := by
  obtain ⟨side,two⟩ := bipartite
  let extend (x : Nat) := if x ∈ r then
    if x ∈ stems g r then spare else sideColour spare (side x) else paint x
  have exterior {x : Nat} (outside : x ∉ r) : extend x = paint x := ite_eq_right outside
  have stem {x : Nat} (inside : x ∈ stems g r) : extend x = spare := by
    simp [extend,(mem_stems.mp inside).1,inside]
  have inner {x : Nat} (inside : x ∈ interior g r) : extend x = sideColour spare (side x) := by
    obtain ⟨region,away⟩ := mem_interior.mp inside
    simp [extend,region,away]
  have crossing {x y : Nat} (hx : x ∈ r) (hy : y ∈ g.1) (outside : y ∉ r)
      (edge : adjacent g x y = true) : extend x ≠ extend y := by
    have port := mem_boundary.mpr ⟨hy,outside,x,hx,(adjacent_symm ..).trans edge⟩
    have attach := mem_stems.mpr ⟨hx,y,port,edge⟩
    rw [stem attach,exterior outside]
    exact (free y port).symm
  refine ⟨extend,?_,fun _ => exterior⟩
  intro x hx y hy edge
  by_cases rx : x ∈ r
  · by_cases ry : y ∈ r
    · by_cases sx : x ∈ stems g r
      · by_cases sy : y ∈ stems g r
        · rw [independent x sx y sy] at edge
          contradiction
        · rw [stem sx,inner (mem_interior.mpr ⟨ry,sy⟩)]
          exact (side_colour_ne spare (side y)).symm
      · have ix : x ∈ interior g r := mem_interior.mpr ⟨rx,sx⟩
        by_cases sy : y ∈ stems g r
        · rw [inner ix,stem sy]
          exact side_colour_ne spare (side x)
        · have iy : y ∈ interior g r := mem_interior.mpr ⟨ry,sy⟩
          have e := adjacent_iff.mp ((induced_adjacent (g := g) ix iy).trans edge)
          rw [inner ix,inner iy]
          exact fun same => (e.elim (two (x,y)) (fun back => (two (y,x) back).symm))
            (side_colour_injective spare same)
    · exact crossing rx hy ry edge
  · by_cases ry : y ∈ r
    · exact (crossing ry hx rx ((adjacent_symm ..).trans edge)).symm
    · rw [exterior rx,exterior ry]
      exact proper x hx y hy (erase_adjacent.mpr ⟨edge,fun both => rx (mem_interior.mp both.1).1⟩)

theorem erase_models_exact {g : Graph} {r : List Nat} (ok : valid g r = true) (paint : Nat → Fin 3) :
    Proper (erase g (interior g r)) paint →
    ∃ extend : Nat → Fin 3,Proper g extend ∧ ∀ x, x ∉ r → extend x = paint x := by
  intro proper
  obtain ⟨_,free⟩ := free_colour ok proper
  exact erase_models_of_spare (valid_iff.mp ok).2.1 (valid_iff.mp ok).2.2.1 free proper

theorem erase_exact {g : Graph} {r : List Nat} (ok : valid g r = true) :
    Colourable (erase g (interior g r)) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,fit⟩
    obtain ⟨extend,good,_⟩ := erase_models_exact ok paint fit
    exact ⟨extend,good⟩
  · rintro ⟨paint,fit⟩
    exact ⟨paint,fun u hu v hv edge => fit u hu v hv (erase_adjacent.mp edge).1⟩

theorem erase_exact_of_small_boundary {g : Graph} {r : List Nat}
    (small : (boundary g r).length ≤ 2)
    (independent : ∀ u ∈ stems g r,∀ v ∈ stems g r,adjacent g u v = false)
    (bipartite : Bipartite (induce g (interior g r)).2) :
    Colourable (erase g (interior g r)) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper⟩
    let seen := (boundary g r).map paint
    obtain ⟨spare,absent⟩ : ∃ spare : Fin 3,spare ∉ seen := by
      by_contra! full
      have cover : ([0,1,2] : List (Fin 3)) ⊆ seen := fun c _ => full c
      have count := (by decide : ([0,1,2] : List (Fin 3)).Nodup).length_le_of_subset cover
      simp only [seen,List.length_map,List.length_cons,List.length_nil] at count
      omega
    have free (x : Nat) (hx : x ∈ boundary g r) : paint x ≠ spare := fun same =>
      absent (same ▸ List.mem_map_of_mem hx)
    obtain ⟨filled,good,_⟩ := erase_models_of_spare independent bipartite free proper
    exact ⟨filled,good⟩
  · rintro ⟨paint,fit⟩
    exact ⟨paint,fun u hu v hv e => fit u hu v hv (erase_adjacent.mp e).1⟩

end CanonicalResidual.ColourApexFold.CrownSideRepair
