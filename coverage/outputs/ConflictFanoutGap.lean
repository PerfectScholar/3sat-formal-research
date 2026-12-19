
import ConflictFanoutCap
import ActualRelayForest

/-! A dense graph can be structurally covered yet become unusable at a small
Hall cap. This is a counting obstruction for this particular fan-out. -/
namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL Finset
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit

def positiveCount (f : CNF Nat) : Nat := (f.flatten.filter Prod.snd).length

private def positiveSites (f : CNF Nat) : List Site := (sites f).filter (fun s => s.2.2)

private theorem positive_sites_count (f : CNF Nat) :
    (positiveSites f).length = positiveCount f := by
  have map : (positiveSites f).map Prod.snd = f.flatten.filter Prod.snd := by
    change (((sites f).filter (Prod.snd ∘ Prod.snd)).map Prod.snd) = _
    rw [← List.filter_map,sites_values]
  have eq := congrArg List.length map
  simpa only [List.length_map,positiveCount] using eq

private theorem every_color_from_positive (f : CNF Nat) (pos : ∀ v ∈ f.vars, (v,true) ∈ f.flatten)
    {s : Site} (hs : s ∈ sites f) :
    ∃ p ∈ positiveSites f, color (sites f) p = color (sites f) s := by
  cases sign : s.2.2
  · have old := List.mem_map_of_mem (f := Prod.snd) hs
    rw [sites_values] at old
    have nameIn : s.2.1 ∈ f.vars := List.mem_map_of_mem old
    have found : (s.2.1,true) ∈ (sites f).map Prod.snd := by
      rw [sites_values]
      exact pos _ nameIn
    obtain ⟨p,seen,lit⟩ := List.mem_map.mp found
    have pOn : p ∈ positiveSites f := List.mem_filter.mpr ⟨seen,by simp [lit]⟩
    have x : opposite p s = true := by simp [opposite,lit,sign]
    have y : opposite s p = true := by simp [opposite,lit,sign]
    have x' := List.any_eq_true.mpr ⟨s,hs,x⟩
    have y' := List.any_eq_true.mpr ⟨p,seen,y⟩
    exact ⟨p,pOn,by simp [color,x',y',lit]⟩
  · exact ⟨s,List.mem_filter.mpr ⟨hs,sign⟩,rfl⟩

theorem neighbor_colors_bounded (f : CNF Nat)
    (pos : ∀ v ∈ f.vars, (v,true) ∈ f.flatten) (s : Finset (At (labeled f))) :
    (neighbors (HallProbe.colors (labeled f)) s).card ≤ positiveCount f := by
  let map := (positiveSites f).map (color (sites f))
  have sub : neighbors (HallProbe.colors (labeled f)) s ⊆ map.toFinset := by
    intro c hc
    obtain ⟨i,_,inColor⟩ := mem_biUnion.mp hc
    obtain ⟨x,inMenu,out⟩ := List.mem_map.mp (List.mem_toFinset.mp inColor)
    have row : x ∈ (labeled f).2 := (List.mem_filter.mp inMenu).1
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp row
    have tag : color (sites f) p = c := (congrArg Prod.snd eq).trans out
    obtain ⟨w,hw,eq⟩ := every_color_from_positive f pos hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,eq.trans tag⟩)
  have bound := (card_le_card sub).trans (List.toFinset_card_le map)
  simpa only [map,List.length_map,positive_sites_count] using bound

private theorem positive_append (f g : CNF Nat) :
    positiveCount (f++g) = positiveCount f+positiveCount g := by
  simp [positiveCount,List.flatten_append,List.filter_append]

private theorem positive_route (b : Nat) (t : Tails) (es : List Edge) :
    positiveCount (route b t es) = 2*es.length := by
  induction es generalizing b t with
  | nil => rfl
  | cons e es ih =>
    rw [route,positive_append,ih]
    have head : positiveCount (stepRows b t e) = 2 := rfl
    simp [head]
    omega

private theorem positive_ports (g : Instance Nat) :
    (portRows g).flatten = g.1.flatten.map (fun v => (v,true)) := by
  simp [portRows,List.map_flatten]

private theorem route_all_positive (vs : List Nat) (A : List (Literal Nat)) (b : Nat) (t : Tails)
    (es : List Edge) (scope : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2)
    (ports : ∀ v ∈ vs, (t v,true) ∈ A) :
    ∀ v ∈ (route b t es).vars, (v,true) ∈ A ++ (route b t es).flatten := by
  induction es generalizing b t A with
  | nil => simp [route,CNF.vars]
  | cons e rest ih =>
    obtain ⟨left,right,apart⟩ := scope e List.mem_cons_self
    have pos1 : (b,true) ∈ (stepRows b t e).flatten := by simp [stepRows]
    have pos2 : (b+1,true) ∈ (stepRows b t e).flatten := by simp [stepRows]
    have freshPorts : ∀ v ∈ vs, (next b t e v,true) ∈ A ++ (stepRows b t e).flatten := by
      intro v hv
      by_cases l : v = e.1
      · subst v
        rw [next_left apart]
        exact List.mem_append_right _ pos1
      · by_cases r : v = e.2
        · subst v
          rw [next_right]
          exact List.mem_append_right _ pos2
        · rw [next_other l r]
          exact List.mem_append_left _ (ports v hv)
    intro v hv
    rw [route,CNF.vars_append] at hv
    rw [route,List.flatten_append,← List.append_assoc]
    rcases List.mem_append.mp hv with now | later
    · apply List.mem_append_left
      have row : v ∈ [t e.1,b,t e.2,b+1,b,b+1] := now
      simp only [List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (ports _ left)
      · exact List.mem_append_right _ pos1
      · exact List.mem_append_left _ (ports _ right)
      · exact List.mem_append_right _ pos2
      · exact List.mem_append_right _ pos1
      · exact List.mem_append_right _ pos2
    · exact ih (A ++ (stepRows b t e).flatten) (b+2) (next b t e)
        (fun x hx => scope x (List.mem_cons_of_mem _ hx)) freshPorts v later

theorem compiled_all_positive (g : Instance Nat)
    (scope : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten ∧ e.1 ≠ e.2) :
    ∀ v ∈ (compiled g).vars, (v,true) ∈ (compiled g).flatten := by
  intro v hv
  rw [compiled,CNF.vars_append,port_vars] at hv
  rw [compiled,List.flatten_append]
  have old : ∀ x ∈ g.1.flatten, (id x,true) ∈ (portRows g).flatten := by
    rw [positive_ports]
    exact fun _ h => List.mem_map_of_mem h
  rcases List.mem_append.mp hv with before | after
  · exact List.mem_append_left _ (old v before)
  · exact route_all_positive g.1.flatten (portRows g).flatten (baseOf g) id g.2 scope old v after

theorem compiled_positive_count (g : Instance Nat) :
    positiveCount (compiled g) = g.1.flatten.length + 2*g.2.length := by
  rw [compiled,positive_append,positive_route]
  have p : positiveCount (portRows g) = g.1.flatten.length := by
    rw [positiveCount,positive_ports,List.filter_map]
    simp [Function.comp_def]
  rw [p]

/-- On the full row set, at least R + E - O credits are needed, where
R is the number of retained rows and O the number of original options. -/
theorem necessary_cap (g : Instance Nat)
    (scope : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten ∧ e.1 ≠ e.2)
    (cap : Nat) (hit : within (labeled (compiled g)) cap = true) :
    g.1.length + g.2.length ≤ g.1.flatten.length + cap := by
  let q := labeled (compiled g)
  let s : Finset (At q) := univ
  have count : s.card = g.1.length + 3*g.2.length := by
    simp only [s,Finset.card_univ,At,Fintype.card_fin,q,
      HallForest.countRows,generated_rows]
  have pos := neighbor_colors_bounded (compiled g) (compiled_all_positive g scope) s
  rw [compiled_positive_count] at pos
  change (neighbors (HallProbe.colors q) s).card ≤ _ at pos
  have upper := (HallProbe.within_hall q cap).mp hit s
  simp only [gap,count] at upper
  omega


theorem necessary_cap_on_residual (f : CNF Nat) (cap : Nat)
    (hit : within (input f) cap = true) :
    (directGraph f).1.length + (directGraph f).2.length ≤
      (directGraph f).1.flatten.length + cap := by
  let g := directGraph f
  have scope : ∀ e ∈ (named g).2, e.1 ∈ (named g).1.flatten ∧ e.2 ∈ (named g).1.flatten ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨left,right⟩ := DirectRecognition.direct_endpoints f p hp
    have nodes {x : Vertex} (h : x ∈ g.1.flatten) : name x ∈ (named g).1.flatten := by
      change name x ∈ (g.1.map (List.map name)).flatten
      rw [← List.map_flatten]
      exact List.mem_map_of_mem h
    exact ⟨nodes left,nodes right,fun eq => direct_noLoops f p hp (name_injective eq)⟩
  have limit := necessary_cap (named g) scope cap hit
  change (g.1.map (List.map name)).length + (g.2.map (fun e => (name e.1,name e.2))).length ≤
    (g.1.map (List.map name)).flatten.length + cap at limit
  rw [← List.map_flatten] at limit
  simpa only [List.length_map] using limit

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.necessary_cap

