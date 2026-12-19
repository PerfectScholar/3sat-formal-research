import ResidualProbeSharedSeedPairCoverRookStarGeometry
import ResidualProbeSharedSeedPairBipartite

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery

open RookLayout (Cell places conflict_iff check check_good place_unique)
open CliqueRungs (edgeIn)

def incident (ss : List (List Nat)) (v : Nat) : List Nat :=
  (List.range ss.length).filter fun i => (ss.getD i []).contains v

def pairPorts (ids : List Nat) (v : Nat) : Nat × Nat :=
  (2 * ids.getD 0 0, if 1 < ids.length then 2 * ids.getD 1 0 else 2 * v + 1)

def ends (g : Edges) (v : Nat) : Nat × Nat := pairPorts (incident (stars g) v) v

def root (g : Edges) : RookLayout.Layout :=
  let ss := stars g
  (vertices g).map fun v => (v,pairPorts (incident ss v) v)

def InEnds (p : Nat × Nat) (x : Nat) : Prop := x = p.1 ∨ x = p.2

def Overlap (p q : Nat × Nat) : Prop := ∃ x, InEnds p x ∧ InEnds q x

structure RootCorrect (g : Edges) : Prop where
  separated : ∀ v ∈ vertices g, (ends g v).1 ≠ (ends g v).2
  sharing : ∀ x ∈ vertices g, ∀ y ∈ vertices g, x ≠ y →
    (Overlap (ends g x) (ends g y) ↔ edgeIn g (x,y) = true)
  single : ∀ x ∈ vertices g, ∀ y ∈ vertices g, x ≠ y →
    ¬(InEnds (ends g y) (ends g x).1 ∧ InEnds (ends g y) (ends g x).2)
  bipartite : Bipartite (places (root g))

theorem mem_incident {ss : List (List Nat)} {v i : Nat} :
    i ∈ incident ss v ↔ i < ss.length ∧ v ∈ ss.getD i [] := by
  simp [incident]

theorem incident_nodup (ss : List (List Nat)) (v : Nat) : (incident ss v).Nodup :=
  List.nodup_range.filter _

private noncomputable def bankAt {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) (i : Nat) : Bank :=
  if hi : i < (stars g).length then
    Classical.choose (listed_star_shape cert (List.getElem_mem hi))
  else (false,0)

private theorem bankAt_spec {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) {i : Nat}
    (hi : i < (stars g).length) : (stars g).getD i [] = bankStar g cs (bankAt cert i) := by
  rw [List.getD_eq_getElem _ _ hi]
  simpa [bankAt,hi] using (Classical.choose_spec (listed_star_shape cert (List.getElem_mem hi)))

private theorem incident_key {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {c : Cell} (hc : c ∈ cs) (hv : c.1 ∈ vertices g) {i : Nat} (hi : i ∈ incident (stars g) c.1) :
    bankKey c (bankAt cert i).1 = (bankAt cert i).2 := by
  obtain ⟨bound,inside⟩ := mem_incident.mp hi
  rw [bankAt_spec cert bound] at inside
  exact (bank_member cert hc hv).mp inside

private theorem incident_kind_injective {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v : Nat} (hv : v ∈ vertices g) {i j : Nat}
    (hi : i ∈ incident (stars g) v) (hj : j ∈ incident (stars g) v)
    (sameKind : (bankAt cert i).1 = (bankAt cert j).1) : i = j := by
  obtain ⟨c,hc,rfl⟩ := cell_of_vertex cert hv
  have sameKey : (bankAt cert i).2 = (bankAt cert j).2 := by
    rw [← incident_key cert hc hv hi,← incident_key cert hc hv hj,sameKind]
  have same := Prod.ext sameKind sameKey
  have iBound := (mem_incident.mp hi).1
  have jBound := (mem_incident.mp hj).1
  have values := (bankAt_spec cert iBound).trans (same ▸ bankAt_spec cert jBound).symm
  rw [List.getD_eq_getElem _ _ iBound,List.getD_eq_getElem _ _ jBound] at values
  exact (List.nodup_dedup _).getElem_inj_iff.mp values

private theorem shared_incident {g : Edges} {x y : Nat} (adjacent : edgeIn g (x,y) = true) :
    ∃ i, i ∈ incident (stars g) x ∧ i ∈ incident (stars g) y := by
  have lift (e : Nat × Nat) (he : e ∈ g) :
      ∃ i, i ∈ incident (stars g) e.1 ∧ i ∈ incident (stars g) e.2 := by
    have listed : star g e ∈ stars g := List.mem_dedup.mpr (List.mem_map_of_mem he)
    obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.mp listed
    have endpoints := star_has_endpoints he
    have eq₀ : (stars g).getD i [] = star g e := (List.getD_eq_getElem _ _ inside).trans same
    exact ⟨i,mem_incident.mpr ⟨inside,eq₀.symm ▸ endpoints.1⟩,
      mem_incident.mpr ⟨inside,eq₀.symm ▸ endpoints.2⟩⟩
  have both : (x,y) ∈ g ∨ (y,x) ∈ g := by simpa [edgeIn] using adjacent
  rcases both with direct | reverse
  · exact lift (x,y) direct
  · obtain ⟨i,l,r⟩ := lift (y,x) reverse
    exact ⟨i,r,l⟩

private theorem nonempty_incident {g : Edges} {v : Nat} (hv : v ∈ vertices g) :
    ∃ i, i ∈ incident (stars g) v := by
  obtain ⟨⟨x,y⟩,edge,side⟩ := vertices_iff.mp hv
  have both := shared_incident (g := g) (x := x) (y := y) (by simp [edgeIn,edge])
  obtain ⟨i,l,r⟩ := both
  rcases side with rfl | rfl
  · exact ⟨i,l⟩
  · exact ⟨i,r⟩

private theorem incident_cases {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) {v : Nat} (hv : v ∈ vertices g) :
    (∃ i, incident (stars g) v = [i]) ∨ (∃ i j, incident (stars g) v = [i,j] ∧ i ≠ j) := by
  have distinct : ((incident (stars g) v).map (fun i => (bankAt cert i).1)).Nodup :=
    (incident_nodup _ _).map_on (fun _ hi _ hj same => incident_kind_injective cert hv hi hj same)
  have bound := distinct.length_le_of_subset (l₂ := [false,true]) (by
    intro b _
    cases b <;> simp)
  have limited : (incident (stars g) v).length ≤ 2 := by simpa using bound
  obtain ⟨active,there⟩ := nonempty_incident hv
  have carried := incident_nodup (stars g) v
  cases h : incident (stars g) v with
  | nil => simp [h] at there
  | cons i more =>
    cases more with
    | nil => exact .inl ⟨i,rfl⟩
    | cons j tail =>
      cases tail with
      | nil => exact .inr ⟨i,j,rfl,by simpa [h] using carried⟩
      | cons k tail => simp [h] at limited

private theorem public_iff {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v : Nat} (hv : v ∈ vertices g) (i : Nat) :
    InEnds (ends g v) (2*i) ↔ i ∈ incident (stars g) v := by
  rcases incident_cases cert hv with ⟨j,equal⟩ | ⟨j,k,equal,_⟩
  · simp [InEnds,ends,pairPorts,equal]
    omega
  · simp [InEnds,ends,pairPorts,equal]

private theorem private_owner {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v : Nat} (hv : v ∈ vertices g) {x : Nat} (atPort : InEnds (ends g v) x) (odd : x % 2 ≠ 0) :
    x = 2*v+1 := by
  rcases incident_cases cert hv with ⟨i,h⟩ | ⟨i,j,h,_⟩ <;>
    simp [InEnds,ends,pairPorts,h] at atPort <;> omega

private theorem different_ports {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v : Nat} (hv : v ∈ vertices g) : (ends g v).1 ≠ (ends g v).2 := by
  rcases incident_cases cert hv with ⟨i,h⟩ | ⟨i,j,h,ne⟩ <;>
    simp [ends,pairPorts,h] <;> omega

private theorem common_even {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v w : Nat} (hv : v ∈ vertices g) (hw : w ∈ vertices g) (different : v ≠ w)
    {p : Nat} (atV : InEnds (ends g v) p) (atW : InEnds (ends g w) p) :
    ∃ i, p = 2*i ∧ i ∈ incident (stars g) v ∧ i ∈ incident (stars g) w := by
  have even : p % 2 = 0 := by
    by_contra odd
    have left := private_owner cert hv atV odd
    have right := private_owner cert hw atW odd
    apply different
    omega
  let i := p/2
  have eq : p = 2*i := by unfold i; omega
  exact ⟨i,eq,(public_iff cert hv i).mp (eq ▸ atV),(public_iff cert hw i).mp (eq ▸ atW)⟩

private theorem shares_key {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {a b : Cell} (ha : a ∈ cs) (hb : b ∈ cs) (av : a.1 ∈ vertices g) (bv : b.1 ∈ vertices g)
    {i : Nat} (atA : i ∈ incident (stars g) a.1) (atB : i ∈ incident (stars g) b.1) :
    bankKey a (bankAt cert i).1 = bankKey b (bankAt cert i).1 :=
  (incident_key cert ha av atA).trans (incident_key cert hb bv atB).symm

private theorem rooted_sharing {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v w : Nat} (hv : v ∈ vertices g) (hw : w ∈ vertices g) (ne : v ≠ w) :
    Overlap (ends g v) (ends g w) ↔ edgeIn g (v,w) = true := by
  constructor
  · rintro ⟨p,atV,atW⟩
    obtain ⟨i,_,vi,wi⟩ := common_even cert hv hw ne atV atW
    obtain ⟨a,ha,rfl⟩ := cell_of_vertex cert hv
    obtain ⟨b,hb,rfl⟩ := cell_of_vertex cert hw
    have same := shares_key cert ha hb hv hw vi wi
    apply (raw_collision cert ha hb).mpr
    refine conflict_iff.mpr ⟨ne,?_⟩
    cases h : (bankAt cert i).1
    · exact .inl (by simpa [bankKey,h] using same)
    · exact .inr (by simpa [bankKey,h] using same)
  · intro hit
    obtain ⟨i,vi,wi⟩ := shared_incident hit
    exact ⟨2*i,(public_iff cert hv i).mpr vi,(public_iff cert hw i).mpr wi⟩

private theorem rooted_single {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true)
    {v w : Nat} (hv : v ∈ vertices g) (hw : w ∈ vertices g) (ne : v ≠ w) :
    ¬(InEnds (ends g w) (ends g v).1 ∧ InEnds (ends g w) (ends g v).2) := by
  rintro ⟨first,second⟩
  obtain ⟨i,pi,vi,wi⟩ := common_even cert hv hw ne (.inl rfl) first
  obtain ⟨j,pj,vj,wj⟩ := common_even cert hv hw ne (.inr rfl) second
  have apart : i ≠ j := fun eq => different_ports cert hv (pi.trans ((congrArg (2*·) eq).trans pj.symm))
  have distinctKind : (bankAt cert i).1 ≠ (bankAt cert j).1 :=
    fun same => apart (incident_kind_injective cert hv vi vj same)
  obtain ⟨a,ha,rfl⟩ := cell_of_vertex cert hv
  obtain ⟨b,hb,rfl⟩ := cell_of_vertex cert hw
  have shareI := shares_key cert ha hb hv hw vi wi
  have shareJ := shares_key cert ha hb hv hw vj wj
  have coords : a.2 = b.2 := by
    cases hi : (bankAt cert i).1 <;> cases hj : (bankAt cert j).1 <;> simp [hi,hj] at distinctKind
    · exact Prod.ext (by simpa [bankKey,hi] using shareI) (by simpa [bankKey,hj] using shareJ)
    · exact Prod.ext (by simpa [bankKey,hj] using shareJ) (by simpa [bankKey,hi] using shareI)
  exact ne (congrArg Prod.fst (place_unique (check_good cert) ha hb coords))

private theorem rooted_bipartite {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) :
    Bipartite (places (root g)) := by
  classical
  let paint := fun p => if p % 2 = 0 then (bankAt cert (p/2)).1
    else !(bankAt cert ((incident (stars g) (p/2)).getD 0 0)).1
  have even (i : Nat) : paint (2*i) = (bankAt cert i).1 := by
    simp [paint,show (2*i)%2 = 0 by omega,show (2*i)/2 = i by omega]
  have odd (v : Nat) : paint (2*v+1) = !(bankAt cert ((incident (stars g) v).getD 0 0)).1 := by
    simp [paint,show (2*v+1)%2 = 1 by omega,show (2*v+1)/2 = v by omega]
  refine ⟨paint,?_⟩
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (by simpa [places,root,ends,List.map_map,Function.comp_def] using he :
    e ∈ (vertices g).map fun v => ends g v)
  rcases incident_cases cert hv with ⟨i,single⟩ | ⟨i,j,two,distinct⟩
  · simp only [ends,pairPorts,single,List.getD_cons_zero,List.length_singleton,Nat.lt_irrefl,ite_false,even,odd]
    simp
  · have vi : i ∈ incident (stars g) v := by simp [two]
    have vj : j ∈ incident (stars g) v := by simp [two]
    have different : (bankAt cert i).1 ≠ (bankAt cert j).1 :=
      fun same => distinct (incident_kind_injective cert hv vi vj same)
    simpa [ends,pairPorts,two,even] using different

theorem root_correct {g : Edges} {cs : RookLayout.Layout} (cert : check g cs = true) : RootCorrect g :=
  ⟨fun _ hv => different_ports cert hv,fun _ hx _ hy ne => rooted_sharing cert hx hy ne,
    fun _ hx _ hy ne => rooted_single cert hx hy ne,rooted_bipartite cert⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery
