import ResidualHornMinimumSamplesNative
import CslibFrontier.Computability.Complexity.Problems.Clique

/-! Clique transfers to odd parity on disjoint bands with only negative
binary clauses between labels. The number of bands is the parameter. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.CliqueRows

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)

set_option maxHeartbeats 2100000
set_option maxRecDepth 15500

abbrev Copy := Nat × Nat

def width (q : CliqueInstance) : Nat := min q.m (q.graph.vertices.length+1)

def slots (q : CliqueInstance) : List Nat := List.range (width q)

def vertices (q : CliqueInstance) : List Nat := q.graph.vertices.dedup

def copies (q : CliqueInstance) : List Copy :=
  (slots q).flatMap fun i => (vertices q).map fun v => (i,v)

def label (q : CliqueInstance) (p : Copy) : Nat := p.2 * width q + p.1

def band (q : CliqueInstance) (i : Nat) : Eqn :=
  ⟨(vertices q).map (fun v => label q (i,v)),true⟩

def board (q : CliqueInstance) : Equations := (slots q).map (band q)

def bad (q : CliqueInstance) (p r : Copy) : Bool :=
  if p.1 == r.1 then p.2 != r.2 else !q.graph.adjBool p.2 r.2

def denial (q : CliqueInstance) (p r : Copy) : Clause Nat :=
  [(label q p,false),(label q r,false)]

def conflicts (q : CliqueInstance) : CNF Nat :=
  (copies q).flatMap fun p => ((copies q).filter (bad q p)).map (denial q p)

def encode (q : CliqueInstance) : Mixed := (board q,conflicts q)

def NegativeBinary (f : CNF Nat) : Prop :=
  ∀ c ∈ f,c.length ≤ 2 ∧ ∀ l ∈ c,l.2 = false

def Language : Set Mixed := {p | NegativeBinary p.2 ∧ ∃ a,MixedHolds p a}

theorem vertices_mem {q : CliqueInstance} {v : Nat} :
    v ∈ vertices q ↔ v ∈ q.graph.vertices := by simp [vertices]

theorem copies_mem {q : CliqueInstance} {p : Copy} :
    p ∈ copies q ↔ p.1 < width q ∧ p.2 ∈ vertices q := by
  obtain ⟨i,v⟩ := p
  simp only [copies,slots,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨c,hc,w,hw,rfl,rfl⟩
    exact ⟨hc,hw⟩
  · rintro ⟨hi,hv⟩
    exact ⟨i,hi,v,hv,rfl,rfl⟩

theorem label_injective {q : CliqueInstance} {p r : Copy}
    (hp : p.1 < width q) (hr : r.1 < width q) (same : label q p = label q r) : p = r := by
  have mod (a : Copy) (ha : a.1 < width q) : label q a % width q = a.1 := by
    simp [label,Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt ha]
  have i : p.1 = r.1 := (mod p hp).symm.trans ((congrArg (fun v => v % width q) same).trans (mod r hr))
  have prod : p.2 * width q = r.2 * width q := by
    unfold label at same
    omega
  exact Prod.ext i (Nat.eq_of_mul_eq_mul_right (by omega) prod)

theorem row_parameter (q : CliqueInstance) : (board q).length = width q := by
  simp [board,slots]

theorem row_support_disjoint {q : CliqueInstance} {i j : Nat}
    (hi : i < width q) (hj : j < width q) (ne : i ≠ j) :
    ∀ v ∈ (band q i).vars, v ∉ (band q j).vars := by
  intro v hv hw
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  obtain ⟨b,_,same⟩ := List.mem_map.mp hw
  exact ne (congrArg Prod.fst (label_injective hj hi same)).symm

theorem conflicts_negative (q : CliqueInstance) : NegativeBinary (conflicts q) := by
  intro c hc
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  simp [denial]

theorem conflicts_exact (q : CliqueInstance) (a : Assignment) :
    (conflicts q).eval a = true ↔ ∀ p ∈ copies q, ∀ r ∈ copies q,
      bad q p r = true → ¬ (a (label q p) = true ∧ a (label q r) = true) := by
  rw [CNF.eval_eq_true_iff]
  simp only [conflicts,List.forall_mem_flatMap,List.forall_mem_map,List.mem_filter]
  have test (p r : Copy) : (denial q p r).eval a = true ↔
      ¬ (a (label q p) = true ∧ a (label q r) = true) := by
    cases hp : a (label q p) <;> cases hr : a (label q r) <;>
      simp [denial,Clause.eval_cons,Literal.eval,hp,hr]
  simp only [test,and_imp]

private theorem sum_false (vs : List Nat) (a : Nat → Bool) (off : ∀ v ∈ vs,a v = false) :
    (vs.map a).sum = false := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,off v List.mem_cons_self,
      ih (fun w hw => off w (List.mem_cons_of_mem _ hw))]
    rfl

private theorem band_has_pick {q : CliqueInstance} {a : Assignment} (holds : (board q).Holds a)
    {i : Nat} (hi : i < width q) : ∃ v ∈ vertices q,a (label q (i,v)) = true := by
  have seen : band q i ∈ board q := List.mem_map_of_mem (List.mem_range.mpr hi)
  have even : (band q i).Holds a := holds _ seen
  by_contra! no
  have off (v : Nat) (hv : v ∈ vertices q) : a (label q (i,v)) = false :=
    Bool.eq_false_iff.mpr (no v hv)
  have zero := sum_false (vertices q) (fun v => a (label q (i,v))) off
  change (((vertices q).map fun v => label q (i,v)).map a).sum = true at even
  rw [List.map_map] at even
  exact Bool.noConfusion (zero.symm.trans even)

private theorem between {q : CliqueInstance} {a : Assignment} (held : (conflicts q).eval a = true)
    {i j u v : Nat} (hi : i < width q) (hj : j < width q) (hne : i ≠ j)
    (uIn : u ∈ vertices q) (vIn : v ∈ vertices q)
    (x : a (label q (i,u)) = true) (y : a (label q (j,v)) = true) :
    q.graph.toSimpleGraph.Adj u v := by
  apply (Graph.adjBool_eq_true_iff ..).mp
  by_contra off
  have both := (conflicts_exact q a).mp held (i,u) (copies_mem.mpr ⟨hi,uIn⟩)
    (j,v) (copies_mem.mpr ⟨hj,vIn⟩)
  exact both (by simp [bad,hne,Bool.eq_false_iff.mpr off]) ⟨x,y⟩

private theorem clique_of_encoding (q : CliqueInstance) {a : Assignment}
    (affine : (board q).Holds a) (ordinary : (conflicts q).eval a = true) : q ∈ Clique := by
  classical
  let chosen (i : Fin (width q)) : Nat := (band_has_pick affine i.isLt).choose
  have chosenIn (i : Fin (width q)) : chosen i ∈ vertices q :=
    (band_has_pick affine i.isLt).choose_spec.1
  have on (i : Fin (width q)) : a (label q (i.val,chosen i)) = true :=
    (band_has_pick affine i.isLt).choose_spec.2
  have edge (i j : Fin (width q)) (ne : i ≠ j) : q.graph.toSimpleGraph.Adj (chosen i) (chosen j) :=
    between ordinary i.isLt j.isLt (fun h => ne (Fin.ext h)) (chosenIn i) (chosenIn j) (on i) (on j)
  have inj : Function.Injective chosen := fun i j h => by
    by_contra ne
    exact (q.graph.toSimpleGraph.ne_of_adj (edge i j ne)) h
  let S := Finset.univ.map (⟨chosen,inj⟩ : Fin (width q) ↪ Nat)
  have inGraph (v : Nat) (hv : v ∈ S) : v ∈ q.graph.vertices := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact vertices_mem.mp (chosenIn i)
  have count : S.card = width q := by simp [S]
  have enough : width q ≤ q.graph.vertices.length :=
    calc
      width q = S.card := count.symm
      _ ≤ q.graph.vertices.toFinset.card :=
        Finset.card_le_card (fun _ hv => List.mem_toFinset.mpr (inGraph _ hv))
      _ ≤ q.graph.vertices.length := List.toFinset_card_le _
  have exactWidth : width q = q.m := by unfold width at *; omega
  refine mem_Clique_iff.mpr ⟨S,inGraph,?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_,count.trans exactWidth⟩
  intro u hu v hv ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
  exact edge i j (fun h => ne (congrArg chosen h))

private theorem one_sum {vs : List Nat} (distinct : vs.Nodup) (v : Nat) :
    (vs.map fun w => w == v).sum = (vs.contains v) := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,List.sum_cons,ih rest]
    by_cases same : w = v
    · subst w
      simp [absent,Bool.add_eq_xor]
    · have test : (w == v) = false := Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))
      rw [test]
      change 0 + vs.contains v = _
      rw [zero_add]
      apply Bool.eq_iff_iff.mpr
      simp [Ne.symm same]

private theorem encoding_of_clique (q : CliqueInstance) (yes : q ∈ Clique) :
    ∃ a, MixedHolds (encode q) a := by
  classical
  obtain ⟨S,support,clique⟩ := mem_Clique_iff.mp yes
  rw [SimpleGraph.isNClique_iff] at clique
  obtain ⟨adj,count⟩ := clique
  have fits : q.m ≤ q.graph.vertices.length :=
    calc
      q.m = S.card := count.symm
      _ ≤ q.graph.vertices.toFinset.card := Finset.card_le_card (fun _ hv => List.mem_toFinset.mpr (support _ hv))
      _ ≤ q.graph.vertices.length := List.toFinset_card_le _
  have exactWidth : width q = q.m := by unfold width; omega
  let e := (Finset.equivFinOfCardEq (count.trans exactWidth.symm)).symm
  let picked (i : Fin (width q)) : Nat := (e i).val
  have picked_in (i : Fin (width q)) : picked i ∈ vertices q := vertices_mem.mpr (support _ (e i).property)
  have picked_inj : Function.Injective picked := fun i j h => e.injective (Subtype.ext h)
  let a : Assignment := fun u => decide (∃ i : Fin (width q), label q (i.val,picked i) = u)
  have read (i : Fin (width q)) (v : Nat) : a (label q (i.val,v)) = true ↔ v = picked i := by
    simp only [a,decide_eq_true_eq]
    constructor
    · rintro ⟨j,h⟩
      have same := label_injective j.isLt i.isLt h
      have ji : j = i := Fin.ext (congrArg Prod.fst same)
      exact (congrArg Prod.snd same).symm.trans (congrArg picked ji)
    · rintro rfl
      exact ⟨i,rfl⟩
  refine ⟨a,?_,?_⟩
  · intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    let c : Fin (width q) := ⟨i,List.mem_range.mp hi⟩
    change (((vertices q).map fun v => label q (i,v)).map a).sum = true
    rw [List.map_map]
    change ((vertices q).map fun v => a (label q (i,v))).sum = true
    have bits (v : Nat) : a (label q (i,v)) = (v == picked c) :=
      Bool.eq_iff_iff.mpr ((read c v).trans beq_iff_eq.symm)
    have nodup : (vertices q).Nodup := List.nodup_dedup _
    rw [List.map_congr_left (fun v _ => bits v),one_sum nodup]
    exact List.contains_iff_mem.mpr (picked_in c)
  · apply (conflicts_exact q a).mpr
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj clash ⟨left,right⟩
    let ci : Fin (width q) := ⟨i,(copies_mem.mp hi).1⟩
    let cj : Fin (width q) := ⟨j,(copies_mem.mp hj).1⟩
    have eu := (read ci u).mp left
    have ev := (read cj v).mp right
    by_cases same : i = j
    · have eq : ci = cj := Fin.ext same
      have values : u = v := eu.trans ((congrArg picked eq).trans ev.symm)
      simp [bad,same,values] at clash
    · have different : picked ci ≠ picked cj := fun h => same (congrArg Fin.val (picked_inj h))
      have edge : q.graph.adjBool u v = true := (Graph.adjBool_eq_true_iff ..).mpr
        (eu.symm ▸ ev.symm ▸ adj (e ci).property (e cj).property different)
      simp [bad,same,edge] at clash

theorem encode_exact (q : CliqueInstance) : q ∈ Clique ↔ encode q ∈ Language :=
  ⟨fun h => ⟨conflicts_negative q,encoding_of_clique q h⟩,
    fun ⟨_,_a,affine,ordinary⟩ => clique_of_encoding q affine ordinary⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.CliqueRows
