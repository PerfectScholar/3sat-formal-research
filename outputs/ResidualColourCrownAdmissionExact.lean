import ResidualColourCrownAdmission

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open Plan (output_vertex output_edge)

set_option maxHeartbeats 560000

private theorem repeated_colour (paint : Nat → Fin 3) {xs : List Nat}
    (unique : xs.Nodup) (size : xs.length = 4) :
    ∃ a ∈ xs,∃ b ∈ xs,a ≠ b ∧ paint a = paint b := by
  by_contra missing
  let read (i : Fin xs.length) := paint (xs.get i)
  have injective : Function.Injective read := by
    intro i j same
    apply unique.get_inj_iff.mp
    by_contra different
    exact missing ⟨xs.get i,List.get_mem _ _,xs.get j,List.get_mem _ _,different,same⟩
  have impossible := Fintype.card_le_of_injective read injective
  simp [size] at impossible

private theorem crossings_force_different {g : Graph} {left right : List Nat}
    (checked : crossingOK g left right = true)
    {a b c d : Nat} (ha : a ∈ left) (hb : b ∈ left) (hc : c ∈ right) (hd : d ∈ right)
    (ab : a ≠ b) (cd : c ≠ d) (paint : Nat → Fin 3) (proper : Proper g paint)
    (live : left ⊆ g.1) (other : right ⊆ g.1)
    (abColour : paint a = paint b) (cdColour : paint c = paint d) : paint a ≠ paint c := by
  intro same
  have noEdge {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) (eq : paint u = paint v) :
      adjacent g u v = false := Bool.eq_false_iff.mpr (fun edge => proper u hu v hv edge eq)
  have one : c ∈ misses g a b right := by
    simp [misses,hc,noEdge (live ha) (other hc) same,noEdge (live hb) (other hc) (abColour.symm.trans same)]
  have two : d ∈ misses g a b right := by
    have aD := same.trans cdColour
    simp [misses,hd,noEdge (live ha) (other hd) aD,noEdge (live hb) (other hd) (abColour.symm.trans aD)]
  have pair : ([c,d] : List Nat).Nodup := by simp [cd]
  have count : 2 ≤ (misses g a b right).length := pair.length_le_of_subset (by
    intro x hx
    rcases List.mem_pair.mp hx with rfl | rfl
    · exact one
    · exact two)
  have bound := (crossing_ok_exact.mp checked) a ha b hb ab
  omega

theorem ready_scoped {p : Plan} (ready : Ready p) : PairQuotient.ScopedEdges p.output := by
  intro e he
  obtain ⟨uv,_,a,b,rfl⟩ := output_edge.mp he
  exact ⟨output_vertex.mpr (ready.tagged _ a),output_vertex.mpr (ready.tagged _ b)⟩

theorem admitted_colourable {p : Plan} (ready : Ready p)
    (coreLive : p.core ⊆ p.graph.1) (nd : p.core.Nodup) (disjoint : ∀ x ∈ p.core,x ∉ p.stems) :
    Colourable p.output 3 ↔ Colourable p.graph 3 := by
  constructor
  · rintro ⟨paint,proper⟩
    let stemColour (s : Nat) : Fin 3 := if paint ((p.attachments s).headD 0) = 1 then 2 else 1
    classical
    let a (v : Nat) : Fin 3 := if v ∈ p.core then paint (p.tag v) else if v ∈ p.stems then stemColour v else 0
    have onCore {x : Nat} (hx : x ∈ p.core) : a x = paint (p.tag x) := by simp [a,hx]
    have onStem {x : Nat} (hx : x ∈ p.stems) : a x = stemColour x := by
      have outside : x ∉ p.core := fun h => disjoint x h hx
      simp [a,outside,hx]
    have stemNonzero (s : Nat) : stemColour s ≠ 0 := by
      unfold stemColour
      split <;> decide
    have stemAway {s x : Nat} (stem : s ∈ p.stems) (inside : x ∈ p.core) (edge : adjacent p.graph s x = true) :
        stemColour s ≠ paint (p.tag x) := by
      have assigned : p.tag x ∈ p.attachments s := Plan.attachment_mem.mpr ⟨x,inside,edge,rfl⟩
      have head : (p.attachments s).headD 0 ∈ p.attachments s := by
        cases h : p.attachments s with
        | nil => simp [h] at assigned
        | cons first rest => simp
      have same := ready.attachments s stem _ head _ assigned
      unfold stemColour
      rw [same]
      by_cases one : paint (p.tag x) = 1
      · rw [ite_eq_left one,one]
        decide
      · rw [ite_eq_right one]
        exact Ne.symm one
    have fitsStem {s x : Nat} (stem : s ∈ p.stems) (other : x ∉ p.stems) (edge : adjacent p.graph s x = true) :
        a s ≠ a x := by
      rw [onStem stem]
      by_cases inside : x ∈ p.core
      · rw [onCore inside]
        exact stemAway stem inside edge
      · simpa [a,inside,other] using stemNonzero s
    have fitsEdge (e : Edge) (used : e ∈ p.graph.2) : a e.1 ≠ a e.2 := by
      rcases Plan.edge_ok_exact.mp (ready.edges e used) with ⟨inside,other,_⟩ | ⟨stem,other⟩ | ⟨stem,other⟩
      · rw [onCore inside,onCore other]
        exact proper _ (output_vertex.mpr (ready.tagged _ inside)) _
          (output_vertex.mpr (ready.tagged _ other))
          (adjacent_iff.mpr (.inl (output_edge.mpr ⟨e,used,inside,other,rfl⟩)))
      · exact fitsStem stem other (adjacent_iff.mpr (.inl used))
      · exact (fitsStem stem other (adjacent_iff.mpr (.inr used))).symm
    exact ⟨a,fun u _ v _ edge => (adjacent_iff.mp edge).elim (fun h => fitsEdge (u,v) h)
      (fun h => (fitsEdge (v,u) h).symm)⟩
  · rintro ⟨paint,proper⟩
    have distinct (r : Nat) : (p.quartet r).Nodup :=
      (nd.filter _).sublist (List.take_sublist ..)
    have repeats (r : Nat) (hr : r ∈ p.output.1) :
        ∃ a ∈ p.quartet r,∃ b ∈ p.quartet r,a ≠ b ∧ paint a = paint b :=
      repeated_colour paint (distinct r) (ready.four r hr)
    classical
    let read (r : Nat) : Fin 3 := if hr : r ∈ p.output.1 then paint (repeats r hr).choose else 0
    have witnessed (r : Nat) (hr : r ∈ p.output.1) :
        ∃ a ∈ p.quartet r,∃ b ∈ p.quartet r,a ≠ b ∧ paint a = read r ∧ paint b = read r := by
      let a := (repeats r hr).choose
      obtain ⟨ha,b,hb,ne,same⟩ := (repeats r hr).choose_spec
      have fixed : paint a = read r := by simp [read,hr,a]
      exact ⟨a,ha,b,hb,ne,fixed,same.symm.trans fixed⟩
    have contrast {e : Edge} (used : e ∈ p.output.2) : read e.1 ≠ read e.2 := by
      obtain ⟨first,second⟩ := ready_scoped ready e used
      obtain ⟨a,ha,b,hb,ab,colourA,colourB⟩ := witnessed e.1 first
      obtain ⟨c,hc,d,hd,cd,colourC,colourD⟩ := witnessed e.2 second
      have license := ready.crosses e used
      rw [pick_from_book first,pick_from_book second] at license
      have live (r : Nat) : p.quartet r ⊆ p.graph.1 :=
        fun x hx => coreLive (Plan.quartet_correct hx).1
      have apart := crossings_force_different license ha hb hc hd ab cd paint proper (live _) (live _)
        (colourA.trans colourB.symm) (colourC.trans colourD.symm)
      rwa [colourA,colourC] at apart
    exact ⟨read,fun u _ v _ edge =>
      (adjacent_iff.mp edge).elim (fun h => contrast h) (fun h => (contrast h).symm)⟩

def tryShrink (g : Graph) : Option Graph :=
  let q := (Plan.make (CutFactor.prepare g)).prepare
  if check q && decide (q.2.1.1.length < q.1.graph.1.length) then some q.2.1 else none

def shrink (g : Graph) : Graph := (tryShrink g).getD g

theorem try_shrink_exact {g out : Graph} (hit : tryShrink g = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  dsimp only [tryShrink] at hit
  split at hit
  · rename_i okay
    obtain rfl := (Option.some.inj hit).symm
    let q := CutFactor.prepare g
    have ready := (check_exact (Plan.make q)).mp (Bool.and_eq_true_iff.mp okay).1
    exact (admitted_colourable ready (Plan.make_core_live q) (Plan.make_nodup q)
      (fun _ => Plan.make_disjoint q)).trans (CutFactor.prepare_exact g)
  · contradiction

theorem try_shrink_progress {g out : Graph} (hit : tryShrink g = some out) : out.1.length < g.1.length := by
  dsimp only [tryShrink] at hit
  split at hit
  · rename_i okay
    obtain rfl := (Option.some.inj hit).symm
    have smaller := of_decide_eq_true (Bool.and_eq_true_iff.mp okay).2
    exact smaller.trans_le (List.dedup_sublist _).length_le
  · contradiction

theorem try_shrink_scoped {g out : Graph} (hit : tryShrink g = some out) : PairQuotient.ScopedEdges out := by
  dsimp only [tryShrink] at hit
  split at hit
  · rename_i okay
    obtain rfl := (Option.some.inj hit).symm
    exact ready_scoped ((check_exact _).mp (Bool.and_eq_true_iff.mp okay).1)
  · contradiction

theorem shrink_exact (g : Graph) : Colourable (shrink g) 3 ↔ Colourable g 3 := by
  unfold shrink
  cases found : tryShrink g with
  | none => rfl
  | some q => exact try_shrink_exact found

end CanonicalResidual.ColourApexFold.CrownAdmission
