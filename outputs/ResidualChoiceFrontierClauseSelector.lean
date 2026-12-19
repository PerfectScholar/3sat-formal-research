import ResidualChoiceFrontierMajorityNative
import PvsNPNativeBridge

/-! Express clausal satisfaction by binary factors on Boolean channels and ternary selectors. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.ClauseSelector

open Cslib.Logic.PL

abbrev Lit := Literal Nat
abbrev ClauseAt := Clause Nat × Nat
abbrev Tagged := Lit × Value

def truthName (v : Nat) : Nat := 2*v
def selectorName (i : Nat) : Nat := 2*i+1
def truth (x : Value) : Bool := x.getD false
def readTruth (a : Assignment) (v : Nat) : Bool := truth (a (truthName v))

def tagged (c : Clause Nat) : List Tagged := c.zip palette

private theorem tagged_lit {c : Clause Nat} {l : Lit} (small : c.length ≤ 3) (used : l ∈ c) :
    ∃ k, (l,k) ∈ tagged c := by
  obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp used
  have second : i < palette.length := by change i < 3; omega
  have pair : (c[i],palette[i]) ∈ tagged c := List.mem_iff_getElem?.mpr
    ⟨i,List.getElem?_zip_eq_some.mpr ⟨getElem?_pos ..,getElem?_pos ..⟩⟩
  exact ⟨palette[i],eq ▸ pair⟩

private theorem zip_right_unique {A B : Type} {xs : List A} {ys : List B} (keys : ys.Nodup)
    {p q : A × B} (hp : p ∈ xs.zip ys) (hq : q ∈ xs.zip ys) (same : p.2 = q.2) : p.1 = q.1 := by
  induction ys generalizing xs with
  | nil => simp at hp
  | cons b ys ih =>
    cases xs with
    | nil => simp at hp
    | cons a xs =>
      have ⟨fresh,distinct⟩ := List.nodup_cons.mp keys
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · have eq : q.2 = b := same.symm
          exact (fresh (eq ▸ (List.of_mem_zip hq).2)).elim
      · rcases List.mem_cons.mp hq with rfl | hq
        · have eq : p.2 = b := same
          exact (fresh (eq ▸ (List.of_mem_zip hp).2)).elim
        · exact ih distinct hp hq

def allowed (c : Clause Nat) : List Word := (tagged c).map fun p => [p.2]

def gates (sign : Bool) (selected : Value) : List Word :=
  palette.flatMap fun x => (palette.filter fun y => x != selected || truth y == sign).map fun y => [x,y]

def pin (r : ClauseAt) : Table := ([selectorName r.2],allowed r.1)
def edge (i : Nat) (p : Tagged) : Table :=
  ([selectorName i,truthName p.1.1],gates p.1.2 p.2)

private theorem value_palette (v : Value) : v ∈ palette := by
  cases v with
  | none => simp [palette]
  | some b => cases b <;> simp [palette]

theorem edge_exact (i : Nat) (p : Tagged) (a : Assignment) :
    eval (edge i p) a = true ↔ (a (selectorName i) = p.2 → readTruth a p.1.1 = p.1.2) := by
  rw [eval,List.contains_iff_mem]
  have useful :
      [a (selectorName i),a (truthName p.1.1)] ∈ gates p.1.2 p.2 ↔
        (a (selectorName i) != p.2 || truth (a (truthName p.1.1)) == p.1.2) = true := by
    constructor
    · intro yes
      obtain ⟨x,_,haveY⟩ := List.mem_flatMap.mp yes
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp haveY
      have first : x = a (selectorName i) := (List.cons.inj eq).1
      have second : y = a (truthName p.1.1) := (List.cons.inj (List.cons.inj eq).2).1
      exact first ▸ second ▸ (List.mem_filter.mp hy).2
    · intro yes
      exact List.mem_flatMap.mpr ⟨a (selectorName i),value_palette _,List.mem_map.mpr
        ⟨a (truthName p.1.1),List.mem_filter.mpr ⟨value_palette _,yes⟩,rfl⟩⟩
  change [a (selectorName i),a (truthName p.1.1)] ∈ gates p.1.2 p.2 ↔ _
  rw [useful]
  by_cases selected : a (selectorName i) = p.2 <;> simp [readTruth,selected]

theorem pin_exact (r : ClauseAt) (a : Assignment) :
    eval (pin r) a = true ↔ ∃ l, (l,a (selectorName r.2)) ∈ tagged r.1 := by
  simp only [pin,allowed,eval,List.map_cons,List.map_nil,List.contains_iff_mem,List.mem_map,List.cons.injEq,
    and_true]
  constructor
  · rintro ⟨⟨l,k⟩,present,same⟩
    exact ⟨l,same ▸ present⟩
  · rintro ⟨l,h⟩
    exact ⟨(l,a (selectorName r.2)),h,rfl⟩

def block (r : ClauseAt) : Network := pin r :: (tagged r.1).map (edge r.2)

theorem block_exact_forward {r : ClauseAt} {a : Assignment} (valid : Holds (block r) a) :
    r.1.eval (readTruth a) = true := by
  obtain ⟨l,hit⟩ := (pin_exact r a).mp (valid _ List.mem_cons_self)
  have good := (edge_exact r.2 (l,a (selectorName r.2)) a).mp
    (valid _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hit))) rfl
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.of_mem_zip hit).1,by simpa [Literal.eval] using good⟩

def picked (c : Clause Nat) (a : Nat → Bool) : Option Tagged :=
  (tagged c).find? fun p => p.1.eval a

theorem picked_exists {c : Clause Nat} {a : Nat → Bool} (small : c.length ≤ 3) (valid : c.eval a = true) :
    ∃ p,picked c a = some p := by
  obtain ⟨l,used,good⟩ := (Clause.eval_eq_true_iff ..).mp valid
  obtain ⟨k,marked⟩ := tagged_lit small used
  cases h : picked c a with
  | none => exact ((List.find?_eq_none.mp h) (l,k) marked (by simpa [Literal.eval] using good)).elim
  | some p => exact ⟨p,rfl⟩

def lift (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Value :=
  if v%2 = 0 then some (a (v/2))
  else ((picked (f.getD (v/2) []) a).map Prod.snd).getD none

theorem lift_reads (f : CNF Nat) (a : Nat → Bool) : readTruth (lift f a) = a := by
  funext v
  have even : (2*v)%2 = 0 := by omega
  have back : (2*v)/2 = v := by omega
  simp [readTruth,truth,truthName,lift,even,back]

private theorem lift_picks {f : CNF Nat} {a : Nat → Bool} {r : ClauseAt} {p : Tagged}
    (source : r ∈ f.zipIdx) (choice : picked r.1 a = some p) : lift f a (selectorName r.2) = p.2 := by
  have odd : (2*r.2+1)%2 ≠ 0 := by omega
  have back : (2*r.2+1)/2 = r.2 := by omega
  have row : f.getD r.2 [] = r.1 := by
    rw [List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp source]
    rfl
  rw [lift,selectorName,ite_eq_right odd,back,row,choice]
  rfl

theorem block_lift {f : CNF Nat} {a : Nat → Bool} {r : ClauseAt} {p : Tagged}
    (source : r ∈ f.zipIdx) (choice : picked r.1 a = some p) : Holds (block r) (lift f a) := by
  have hit : p ∈ tagged r.1 := List.mem_of_find?_eq_some choice
  have good : Literal.eval a p.1 = true := List.find?_some (p := fun p : Tagged => p.1.eval a) choice
  have tag := lift_picks source choice
  intro t ht
  rcases List.mem_cons.mp ht with rfl | rest
  · exact (pin_exact r _).mpr ⟨p.1,by rw [tag]; exact hit⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
    apply (edge_exact r.2 q _).mpr
    intro chosen
    have lit := zip_right_unique (show palette.Nodup by decide) hit hq (tag.symm.trans chosen)
    rw [lift_reads,← lit]
    simpa [Literal.eval] using good

def compile (f : CNF Nat) : Network := f.zipIdx.flatMap block

theorem compile_rank (f : CNF Nat) : ∀ t ∈ compile f,t.1.length ≤ 2 := by
  intro t ht
  obtain ⟨r,_,within⟩ := List.mem_flatMap.mp ht
  rcases List.mem_cons.mp within with rfl | more
  · exact Nat.le_succ 1
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp more
    exact Nat.le_refl 2

theorem compile_reads {f : CNF Nat} {a : Assignment} (valid : Holds (compile f) a) :
    f.eval (readTruth a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c member
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp member
  have index : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr h
  exact block_exact_forward (r := (c,i)) (fun t ht => valid t (List.mem_flatMap.mpr ⟨(c,i),index,ht⟩))

theorem compile_lifts {f : CNF Nat} (small : ∀ c ∈ f,c.length ≤ 3) {a : Nat → Bool}
    (valid : f.eval a = true) : Holds (compile f) (lift f a) := by
  intro t ht
  obtain ⟨r,index,within⟩ := List.mem_flatMap.mp ht
  have member := List.fst_mem_of_mem_zipIdx index
  obtain ⟨p,choice⟩ := picked_exists (small r.1 member) ((CNF.eval_eq_true_iff ..).mp valid r.1 member)
  exact block_lift index choice t within

theorem compile_pointwise {f : CNF Nat} (small : ∀ c ∈ f,c.length ≤ 3) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Assignment,Holds (compile f) b ∧ readTruth b = a := by
  constructor
  · exact fun valid => ⟨lift f a,compile_lifts small valid,lift_reads f a⟩
  · rintro ⟨b,valid,eq⟩
    exact eq ▸ compile_reads valid

theorem compile_exact {f : CNF Nat} (small : ∀ c ∈ f,c.length ≤ 3) :
    Sat (compile f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,valid⟩
    exact ⟨readTruth a,compile_reads valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨lift f a,compile_lifts small valid⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.ClauseSelector
