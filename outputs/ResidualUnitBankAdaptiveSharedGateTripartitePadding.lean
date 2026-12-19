import ResidualUnitBankAdaptiveSharedGateTripartite
import ResidualScopeGuardStarLinearEncoding

/-! Attach a private tripartite table at each occurring input name. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

set_option maxHeartbeats 1700000

def home (v : Nat) : Nat := 32*v
def address (v k : Nat) : Nat := home v + k
def InBlock (v w : Nat) : Prop := ∃ k < 27, w = address v k

def gadget (v : Nat) : CNF Nat := table.relabel (address v)
def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap gadget

theorem home_injective : Function.Injective home := by
  intro u v eq
  unfold home at eq
  omega

theorem address_injective (v : Nat) : Function.Injective (address v) :=
  fun _ _ eq => Nat.add_left_cancel eq

private theorem clause_relabel_injective {name : Nat → Nat} (unique : Function.Injective name) :
    Function.Injective (Clause.relabel name) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  change (name x,a) = (name y,b) at eq
  obtain ⟨names,signs⟩ := Prod.mk.inj eq
  have same := unique names
  subst y
  subst b
  rfl

theorem blocks_disjoint {u v w : Nat} (first : InBlock u w) (second : InBlock v w) : u = v := by
  obtain ⟨k,hk,rfl⟩ := first
  obtain ⟨j,hj,eq⟩ := second
  unfold address home at eq
  omega

theorem block_root {u v : Nat} (inside : InBlock v (home u)) : u = v :=
  blocks_disjoint ⟨0,by decide,by simp [address]⟩ inside

theorem gadget_lits {v : Nat} {r : Clause Nat} (hr : r ∈ gadget v) {l : Literal Nat} (hl : l ∈ r) :
    InBlock v l.1 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact ⟨k.1,literal_range hq hk,rfl⟩

theorem gadget_homogeneous {v : Nat} {r : Clause Nat} (hr : r ∈ gadget v) :
    ∃ color : Bool, ∀ l ∈ r, l.2 = color := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,all⟩ := homogeneous hq
  refine ⟨b,?_⟩
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact all k hk

private theorem gadget_support {v : Nat} {r : Clause Nat} (hr : r ∈ gadget v) {w : Nat} (hw : w ∈ support r) :
    InBlock v w := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hw
  exact gadget_lits hr hl

theorem main_lits {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f.relabel home) {l : Literal Nat} (hl : l ∈ r) :
    ∃ v ∈ f.distinctVars, l.1 = home v := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact ⟨k.1,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,k.2,hk⟩),rfl⟩

private theorem main_support {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f.relabel home) {w : Nat} (hw : w ∈ support r) :
    ∃ v ∈ f.distinctVars, w = home v := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hw
  exact main_lits hr hl

theorem gadget_in_pad {f : CNF Nat} {v : Nat} (live : v ∈ f.distinctVars) : gadget v ⊆ pad f :=
  fun _ listed => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,live,listed⟩)

theorem owner {f : CNF Nat} {w : Nat} (live : w ∈ (pad f).vars) : ∃ v ∈ f.distinctVars, InBlock v w := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp hr with main | extra
  · obtain ⟨v,hv,rfl⟩ := main_lits main hb
    exact ⟨v,hv,0,by decide,by simp [address]⟩
  · obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp extra
    exact ⟨v,hv,gadget_lits inside hb⟩

private theorem main_overlap {f : CNF Nat} {r q : Clause Nat} (hr : r ∈ f.relabel home) {v : Nat}
    (hq : q ∈ gadget v) : (support r ∩ support q).card ≤ 1 := by
  have atRoot : support r ∩ support q ⊆ {home v} := by
    intro w hw
    obtain ⟨hMain,hGadget⟩ := Finset.mem_inter.mp hw
    obtain ⟨u,_,rfl⟩ := main_support hr hMain
    exact Finset.mem_singleton.mpr (congrArg home (block_root (gadget_support hq hGadget)))
  simpa using Finset.card_le_card atRoot

theorem pad_linear {f : CNF Nat} (linear : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
  have main := relabel_linear linear home_injective
  have attached (v : Nat) := relabel_linear table_linear (address_injective v)
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with a | a
    · exact main.1 r a
    · obtain ⟨v,_,ha⟩ := List.mem_flatMap.mp a
      exact (attached v).1 r ha
  · intro p hp q hq different
    rcases List.mem_append.mp hp with a | a <;> rcases List.mem_append.mp hq with b | b
    · exact main.2 p a q b different
    · obtain ⟨v,_,hb⟩ := List.mem_flatMap.mp b
      exact main_overlap a hb
    · obtain ⟨v,_,ha⟩ := List.mem_flatMap.mp a
      rw [Finset.inter_comm]
      exact main_overlap b ha
    · obtain ⟨u,_,ha⟩ := List.mem_flatMap.mp a
      obtain ⟨v,_,hb⟩ := List.mem_flatMap.mp b
      by_cases eq : u = v
      · subst v
        exact (attached u).2 p ha q hb different
      · have apart : Disjoint (support p) (support q) := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
          eq (blocks_disjoint (gadget_support ha h₁) (gadget_support hb h₂))
        simp [Finset.disjoint_iff_inter_eq_empty.mp apart]

theorem same_sign_in_block {f : CNF Nat} (linear : HornPair.LinearThree f) {v : Nat} {q : Clause Nat}
    (listed : q ∈ pad f) {l k : Literal Nat} (hl : l ∈ q) (hk : k ∈ q)
    (ownsL : InBlock v l.1) (ownsK : InBlock v k.1) : l.2 = k.2 := by
  rcases List.mem_append.mp listed with main | extra
  · obtain ⟨u,_,rootL⟩ := main_lits main hl
    obtain ⟨w,_,rootK⟩ := main_lits main hk
    have lHome : l.1 = home v := rootL.trans (congrArg home (block_root (rootL ▸ ownsL)))
    have kHome : k.1 = home v := rootK.trans (congrArg home (block_root (rootK ▸ ownsK)))
    obtain ⟨len,count⟩ := (pad_linear linear).1 q listed
    have card : (q.map Prod.fst).toFinset.card = (q.map Prod.fst).length := by
      change (support q).card = (q.map Prod.fst).length
      simpa only [List.length_map,len] using count
    have distinct : (q.map Prod.fst).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp card
    have eq := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst distinct)).mp distinct
      l hl k hk (lHome.trans kHome.symm)
    exact congrArg Prod.snd eq
  · obtain ⟨u,_,inGadget⟩ := List.mem_flatMap.mp extra
    obtain ⟨color,all⟩ := gadget_homogeneous inGadget
    exact (all l hl).trans (all k hk).symm

private theorem address_literal_iff {v k : Nat} {b : Bool} {r : Clause Nat} :
    (address v k,b) ∈ r.relabel (address v) ↔ (k,b) ∈ r := by
  constructor
  · intro used
    obtain ⟨⟨j,a⟩,hj,eq⟩ := List.mem_map.mp used
    change (address v j,a) = (address v k,b) at eq
    obtain ⟨names,rfl⟩ := Prod.mk.inj eq
    exact (address_injective v names) ▸ hj
  · exact List.mem_map_of_mem (f := Prod.map (address v) id)

theorem gadget_degree {v k : Nat} (bound : k < 27) (b : Bool) :
    (incident (gadget v) (address v k) b).card = if b then 4 else 5 := by
  have eq : incident (gadget v) (address v k) b =
      (incident table k b).image (Clause.relabel (address v)) := by
    ext r
    rw [mem_incident,Finset.mem_image]
    constructor
    · rintro ⟨listed,lit⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
      exact ⟨q,mem_incident.mpr ⟨hq,address_literal_iff.mp lit⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨listed,lit⟩ := mem_incident.mp hq
      exact ⟨List.mem_map_of_mem listed,address_literal_iff.mpr lit⟩
  rw [eq,Finset.card_image_of_injective _ (clause_relabel_injective (address_injective v)),signed_degree bound b]

def lift (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 32 = 0 then a (v / 32) else privateValue (v % 32)

private theorem lift_home (a : Nat → Bool) (v : Nat) : lift a (home v) = a v := by
  have rem : home v % 32 = 0 := by unfold home; omega
  have div : home v / 32 = v := by unfold home; omega
  simp [lift,rem,div]

theorem pad_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same] at good
    exact good.1
  · intro good
    have same : lift a ∘ home = a := funext (lift_home a)
    refine ⟨lift a,same,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same]
    refine ⟨good,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨v,_,inGadget⟩ := List.mem_flatMap.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inGadget
    rw [Clause.eval_relabel]
    obtain ⟨l,hl,positive,yes⟩ := private_true_literal hq
    have range := literal_range hq hl
    have slot : address v l.1 % 32 = l.1 := by unfold address home; omega
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by
      simpa [Function.comp_def,lift,slot,Nat.ne_of_gt positive] using yes⟩

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,good⟩
    exact ⟨b ∘ home,(pad_pointwise f _).mp ⟨b,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,yes⟩ := (pad_pointwise f a).mpr good
    exact ⟨b,yes⟩

theorem pad_rows (f : CNF Nat) : (pad f).length = f.length + 81 * f.numVars := by
  have blocks (xs : List Nat) : (xs.flatMap gadget).length = 81 * xs.length := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      have size : (gadget v).length = 81 := by simpa [gadget,CNF.relabel] using table_count
      simp [List.flatMap_cons,size,ih,Nat.mul_succ,Nat.add_comm]
  simp [pad,CNF.relabel,blocks,CNF.length_distinctVars]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite
