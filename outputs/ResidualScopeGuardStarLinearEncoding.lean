import ResidualHornPairDepthOneFixtures

/-! Fresh occurrence copies and linear equality blocks preserve arbitrary ternary SAT. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem support_triple)
open HornPair (LinearThree demo)

abbrev Indexed := Clause Nat × Nat

def original (v : Nat) : Nat := 2*v

def address (i j t : Nat) : Nat := 2*(14*(3*i+j)+t)+1

def read (p : Indexed) (j : Nat) : Literal Nat := p.1.getD j (0,false)

def rename (p : Indexed) (j t : Nat) : Nat :=
  if t = 0 then original (read p j).1 else address p.2 j t

def packet (p : Indexed) (j : Nat) : CNF Nat := demo.relabel (rename p j)

def core (p : Indexed) : Clause Nat :=
  (List.range 3).map (fun j => (address p.2 j 1,(read p j).2))

def block (p : Indexed) : CNF Nat := core p :: (List.range 3).flatMap (packet p)

def encode (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap block

private theorem names_apart (v i j t : Nat) : original v ≠ address i j t := by
  unfold original address
  omega

private theorem address_eq {i j t k l u : Nat} (jCap : j < 3) (lCap : l < 3)
    (tCap : t < 14) (uCap : u < 14) (eq : address i j t = address k l u) :
    i = k ∧ j = l ∧ t = u := by
  unfold address at eq
  omega

theorem rename_injective (p : Indexed) (j : Nat) : Function.Injective (rename p j) := by
  intro t u h
  by_cases zt : t = 0 <;> by_cases zu : u = 0
  · exact zt.trans zu.symm
  · exact (names_apart _ _ _ _ (by simpa [rename,zt,zu] using h)).elim
  · exact (names_apart _ _ _ _ (by simpa [rename,zt,zu] using h.symm)).elim
  · simp only [rename,zt,zu,ite_false,address] at h
    omega

theorem support_relabel (r : Clause Nat) (name : Nat → Nat) :
    support (r.relabel name) = (support r).image name := by
  ext v
  simp only [Finset.mem_image,support_mem]
  constructor
  · rintro ⟨l,used,same⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    exact ⟨x.1,⟨x,hx,rfl⟩,same⟩
  · rintro ⟨u,⟨l,used,rfl⟩,same⟩
    exact ⟨(name l.1,l.2),List.mem_map_of_mem used,same⟩

theorem relabel_linear {f : CNF Nat} {name : Nat → Nat} (shape : LinearThree f)
    (injective : Function.Injective name) : LinearThree (f.relabel name) := by
  constructor
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    refine ⟨by simpa [Clause.relabel] using (shape.1 s hs).1,?_⟩
    rw [support_relabel,Finset.card_image_of_injective _ injective]
    exact (shape.1 s hs).2
  · intro r hr q hq apart
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    rw [support_relabel,support_relabel,← Finset.image_inter _ _ injective,
      Finset.card_image_of_injective _ injective]
    exact shape.2 s hs t ht (fun eq => apart (by rw [eq]))

private theorem packet_shape (p : Indexed) (j : Nat) : LinearThree (packet p j) :=
  relabel_linear HornPair.demo_linear (rename_injective p j)

private theorem core_names (p : Indexed) {v : Nat} (used : v ∈ support (core p)) :
    ∃ j < 3, v = address p.2 j 1 := by
  obtain ⟨l,hl,same⟩ := support_mem.mp used
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact ⟨j,List.mem_range.mp hj,same.symm⟩

private theorem packet_names (p : Indexed) (j : Nat) {r : Clause Nat} (used : r ∈ packet p j)
    {v : Nat} (seen : v ∈ support r) :
    v = original (read p j).1 ∨ ∃ t < 14, v = address p.2 j t := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at seen
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp seen
  obtain ⟨l,inside,eq⟩ := support_mem.mp ht
  have names : ∀ q ∈ demo, ∀ k ∈ q, k.1 < 14 := by decide +kernel
  by_cases zero : t = 0
  · exact Or.inl (by simp [rename,zero])
  · exact Or.inr ⟨t,eq ▸ names s hs l inside,by simp [rename,zero]⟩

private theorem core_shape (p : Indexed) : (core p).length = 3 ∧ (support (core p)).card = 3 := by
  have label : support (core p) = {address p.2 0 1,address p.2 1 1,address p.2 2 1} := by
    change support [(address p.2 0 1,(read p 0).2),(address p.2 1 1,(read p 1).2),
      (address p.2 2 1,(read p 2).2)] = _
    exact support_triple .. 
  have d01 : address p.2 0 1 ≠ address p.2 1 1 := by unfold address; omega
  have d02 : address p.2 0 1 ≠ address p.2 2 1 := by unfold address; omega
  have d12 : address p.2 1 1 ≠ address p.2 2 1 := by unfold address; omega
  refine ⟨rfl,?_⟩
  rw [label]
  simp [Finset.card_insert_of_notMem,d01,d02,d12]

private theorem cap_single {r s : Clause Nat} (v : Nat)
    (d : ∀ w, w ∈ support r → w ∈ support s → w = v) : (support r ∩ support s).card ≤ 1 := by
  have sub : support r ∩ support s ⊆ ({v} : Finset Nat) := by
    intro w mem
    have split := Finset.mem_inter.mp mem
    exact Finset.mem_singleton.mpr (d w split.1 split.2)
  exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton v)

private theorem core_packet (p q : Indexed) {j : Nat} (jCap : j < 3) {s : Clause Nat}
    (used : s ∈ packet q j) : (support (core p) ∩ support s).card ≤ 1 := by
  apply cap_single (address q.2 j 1)
  intro w a b
  obtain ⟨k,hk,h⟩ := core_names p a
  rcases packet_names q j used b with eq | ⟨t,ht,eq⟩
  · exact (names_apart _ _ _ _ (eq.symm.trans h)).elim
  · obtain ⟨_,_,same⟩ := address_eq hk jCap (by decide) ht (h.symm.trans eq)
    simpa only [← same] using eq

private theorem packet_packet (p q : Indexed) {j k : Nat} (hj : j < 3) (hk : k < 3)
    (apart : ¬(p.2 = q.2 ∧ j = k)) {r s : Clause Nat}
    (hr : r ∈ packet p j) (hs : s ∈ packet q k) : (support r ∩ support s).card ≤ 1 := by
  apply cap_single (original (read p j).1)
  intro w a b
  rcases packet_names p j hr a with first | ⟨t,ht,first⟩
  · exact first
  · rcases packet_names q k hs b with last | ⟨u,hu,last⟩
    · exact (names_apart _ _ _ _ (last.symm.trans first)).elim
    · obtain ⟨same,idx,_⟩ := address_eq hj hk ht hu (first.symm.trans last)
      exact (apart ⟨same,idx⟩).elim

theorem same_index {f : CNF Nat} {p q : Indexed} (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx)
    (idx : p.2 = q.2) : p = q := by
  rcases p with ⟨r,i⟩
  rcases q with ⟨s,j⟩
  change i = j at idx
  subst j
  have first : f[i]? = some r := List.mem_zipIdx_iff_getElem?.mp hp
  have second : f[i]? = some s := List.mem_zipIdx_iff_getElem?.mp hq
  have rows := Option.some.inj (first.symm.trans second)
  simp [rows]

private theorem origin {f : CNF Nat} {r : Clause Nat} (used : r ∈ encode f) :
    ∃ p ∈ f.zipIdx, r = core p ∨ ∃ j < 3, r ∈ packet p j := by
  obtain ⟨p,hp,there⟩ := List.mem_flatMap.mp used
  refine ⟨p,hp,?_⟩
  rcases List.mem_cons.mp there with rfl | inPackets
  · exact Or.inl rfl
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp inPackets
    exact Or.inr ⟨j,List.mem_range.mp hj,h⟩

theorem encode_linear (f : CNF Nat) : LinearThree (encode f) := by
  constructor
  · intro r used
    obtain ⟨p,_,rfl | ⟨j,_,hr⟩⟩ := origin used
    · exact core_shape p
    · exact (packet_shape p j).1 r hr
  · intro r hr s hs different
    obtain ⟨p,hp,rfl | ⟨j,hj,member⟩⟩ := origin hr
    obtain ⟨q,hq,rfl | ⟨k,hk,other⟩⟩ := origin hs
    · apply cap_single 0
      intro w a b
      obtain ⟨j,hj,first⟩ := core_names p a
      obtain ⟨k,hk,last⟩ := core_names q b
      have same := (address_eq hj hk (by decide) (by decide) (first.symm.trans last)).1
      exact (different (congrArg core (same_index hp hq same))).elim
    · exact core_packet p q hk other
    · obtain ⟨q,_,rfl | ⟨k,hk,other⟩⟩ := origin hs
      · rw [Finset.inter_comm]
        exact core_packet q p hj member
      · by_cases key : p.2 = q.2 ∧ j = k
        · have same := same_index hp ‹q ∈ f.zipIdx› key.1
          subst q
          have idx := key.2
          subst k
          exact (packet_shape p j).2 r member s other different
        · exact packet_packet p q hj hk key member other

private theorem core_exact (p : Indexed) (size : p.1.length = 3) (a b : Nat → Bool)
    (same : ∀ j < 3, a (address p.2 j 1) = b (read p j).1) :
    (core p).eval a = p.1.eval b := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,seen,okay⟩
    obtain ⟨j,listed,rfl⟩ := List.mem_map.mp seen
    have index := List.mem_range.mp listed
    have bound : j < p.1.length := size ▸ index
    have readMem : read p j ∈ p.1 := by
      simp only [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
      exact List.getElem_mem bound
    exact ⟨read p j,readMem,(same j index).symm.trans okay⟩
  · rintro ⟨l,seen,okay⟩
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp seen
    have index : j < 3 := by
      by_contra no
      have off : p.1[j]? = none := List.getElem?_eq_none (by rw [size]; omega)
      rw [off] at found
      contradiction
    have here : read p j = l := by simp only [read,List.getD_eq_getElem?_getD,found,Option.getD_some]
    exact ⟨_,List.mem_map_of_mem (List.mem_range.mpr index), (same j index).trans (here.symm ▸ okay)⟩

private noncomputable def fill (b : Bool) : Nat → Bool :=
  Classical.choose (HornPair.demo_both_equal_values b)

private theorem fill_properties (b : Bool) : demo.eval (fill b) = true ∧ fill b 0 = b ∧ fill b 1 = b :=
  Classical.choose_spec (HornPair.demo_both_equal_values b)

private noncomputable def extend (f : CNF Nat) (a : Nat → Bool) (name : Nat) : Bool :=
  if name%2 = 0 then a (name/2) else
    let cell := (name/2)/14
    let p : Indexed := (f.getD (cell/3) [],cell/3)
    fill (a (read p (cell%3)).1) ((name/2)%14)

private theorem extend_original (f : CNF Nat) (a : Nat → Bool) (v : Nat) :
    extend f a (original v) = a v := by
  have parity : original v % 2 = 0 := by unfold original; omega
  have q : original v / 2 = v := by unfold original; omega
  simp [extend,parity,q]

private theorem extend_address {f : CNF Nat} {p : Indexed} (located : p ∈ f.zipIdx)
    (a : Nat → Bool) {j t : Nat} (hj : j < 3) (ht : t < 14) :
    extend f a (address p.2 j t) = fill (a (read p j).1) t := by
  have quotient : address p.2 j t / 2 = 14*(3*p.2+j)+t := by unfold address; omega
  have odd : address p.2 j t % 2 ≠ 0 := by unfold address; omega
  have q14 : (14*(3*p.2+j)+t)/14 = 3*p.2+j := by omega
  have r14 : (14*(3*p.2+j)+t)%14 = t := by omega
  have q3 : (3*p.2+j)/3 = p.2 := by omega
  have r3 : (3*p.2+j)%3 = j := by omega
  have got : f[p.2]?.getD [] = p.1 := by
    rw [List.mem_zipIdx_iff_getElem?.mp located]
    rfl
  simp [extend,quotient,odd,q14,r14,q3,r3,got]

private theorem extend_packet {f : CNF Nat} {p : Indexed} (located : p ∈ f.zipIdx) (a : Nat → Bool)
    {j : Nat} (bound : j < 3) : (packet p j).eval (extend f a) = true := by
  rw [packet,CNF.eval_relabel]
  have values : demo.eval (extend f a ∘ rename p j) = demo.eval (fill (a (read p j).1)) := by
    apply CNF.eval_congr
    intro t used
    obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp used
    have bounded : ∀ q ∈ demo, ∀ k ∈ q, k.1 < 14 := by decide +kernel
    have ht := bounded r hr (t,b) hit
    by_cases zero : t = 0
    · subst t
      simp [rename,extend_original,(fill_properties (a (read p j).1)).2.1]
    · simpa only [Function.comp_apply,rename,zero,ite_false] using extend_address located a bound ht
  rw [values]
  exact (fill_properties _).1

theorem project_model {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) {a : Nat → Bool}
    (model : (encode f).eval a = true) : f.eval (a ∘ original) = true := by
  let b (v : Nat) := a (original v)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,located⟩ := List.mem_iff_getElem?.mp hr
  let p : Indexed := (r,i)
  have used : p ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr located
  have main := (CNF.eval_eq_true_iff ..).mp model (core p)
    (List.mem_flatMap.mpr ⟨p,used,List.mem_cons_self⟩)
  have same (j : Nat) (below : j < 3) : a (address p.2 j 1) = b (read p j).1 := by
    have sat := (CNF.eval_eq_true_iff ..).mpr fun s hs =>
      (CNF.eval_eq_true_iff ..).mp model s (List.mem_flatMap.mpr ⟨p,used,
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr below,hs⟩)⟩)
    change (packet p j).eval a = true at sat
    rw [packet,CNF.eval_relabel] at sat
    have equal := HornPair.demo_forces_pair sat
    exact equal.symm
  exact (core_exact p (shape r hr) a b same).symm.trans main

theorem lift_model {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) {a : Nat → Bool}
    (model : f.eval a = true) :
    ∃ b : Nat → Bool, (encode f).eval b = true ∧ b ∘ original = a := by
  refine ⟨extend f a,(CNF.eval_eq_true_iff ..).mpr ?_,funext (extend_original f a)⟩
  intro r used
  obtain ⟨p,located,rfl | ⟨j,hj,seen⟩⟩ := origin used
  · have hr := List.fst_mem_of_mem_zipIdx located
    have same (j : Nat) (bound : j < 3) : extend f a (address p.2 j 1) = a (read p j).1 :=
      (extend_address located a bound (by decide)).trans (fill_properties _).2.2
    exact (core_exact p (shape _ hr) _ a same).trans ((CNF.eval_eq_true_iff ..).mp model _ hr)
  · exact (CNF.eval_eq_true_iff ..).mp (extend_packet located a hj) r seen

theorem encode_exact {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) :
    (encode f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a ∘ original,project_model shape model⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := lift_model shape model
    exact ⟨b,yes⟩

theorem encode_nonempty {f : CNF Nat} (nonempty : f ≠ []) : encode f ≠ [] := by
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp [encode,List.zipIdx_cons,block]

theorem encode_rows (f : CNF Nat) : (encode f).length = 49 * f.length := by
  have packetRows (p : Indexed) (j : Nat) : (packet p j).length = 16 := by
    change (demo.map (fun r => r.relabel (rename p j))).length = 16
    rw [List.length_map]
    decide +kernel
  have blockRows (p : Indexed) : (block p).length = 49 := by
    simp [block,List.length_flatMap,packetRows]
  have counts : f.zipIdx.map (fun p => (block p).length) = f.zipIdx.map (fun _ => 49) :=
    List.map_congr_left (fun p _ => blockRows p)
  simp [encode,List.length_flatMap,counts,List.sum_replicate,Nat.mul_comm]

#print axioms project_model
#print axioms lift_model
#print axioms encode_exact

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
