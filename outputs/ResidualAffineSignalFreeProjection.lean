import ResidualAffineSignalProjection

/-! An affine signal can be forgotten if a shift toggles it and fixes every
other signal. Unit-image tests find all such coordinates before binary
projection and allow their labels to be filled independently. -/
namespace CanonicalResidual.AffineSignalProjection.FreeProjection

open Cslib Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 5800
set_option maxHeartbeats 1900000

abbrev Formula := CNF Signal

def supports (f : Formula) : List Signal := (f.flatten.map Prod.fst).dedup
def vocabulary (f : Formula) : List Nat := (supports f).flatten.dedup

def normalizeSupport (p : List Nat × Signal) : Signal := p.1.filter (XORSAT.coefficient p.2)
def normalize (f : Formula) : Formula := f.relabel fun s => normalizeSupport (vocabulary f,s)

theorem mem_supports {f : Formula} {s : Signal} :
    s ∈ supports f ↔ ∃ r ∈ f, ∃ l ∈ r,l.1 = s := by
  simp only [supports,List.mem_dedup,List.mem_map,List.mem_flatten]
  constructor
  · rintro ⟨l,⟨r,hr,hl⟩,rfl⟩
    exact ⟨r,hr,l,hl,rfl⟩
  · rintro ⟨r,hr,l,hl,rfl⟩
    exact ⟨l,⟨r,hr,hl⟩,rfl⟩

private theorem known_support {f : Formula} {s : Signal} (h : s ∈ f.vars) : s ∈ supports f :=
  List.mem_dedup.mpr h

private theorem norm_value {f : Formula} {s : Signal} (used : s ∈ supports f) (a : Nat → Bool) :
    value a (normalizeSupport (vocabulary f,s)) = value a s := by
  let eqn : AffineEquation Nat := ⟨s,value a s⟩
  have contained : eqn.vars ⊆ vocabulary f :=
    fun n hn => List.mem_dedup.mpr (List.mem_flatten.mpr ⟨s,used,hn⟩)
  exact (PhaseJoin.AffineRows.canonical_eval eqn (List.nodup_dedup _) contained a).mpr rfl

theorem normalize_eval (f : Formula) (a : Nat → Bool) :
    (normalize f).eval (value a) = f.eval (value a) := by
  rw [normalize,CNF.eval_relabel]
  apply CNF.eval_congr
  intro s used
  exact norm_value (known_support used) a

def unitRows (q : List Signal × Signal) : List (AffineEquation Nat) :=
  q.1.map fun s => ⟨s,s == q.2⟩

def UnitImage (ss : List Signal) (t : Signal) : Prop :=
  ∃ p : Nat → Bool, ∀ s ∈ ss,value p s = (s == t)

def free (q : List Signal × Signal) : Bool := XORSAT.solve (unitRows q)
def residue (ss : List Signal) : List Signal := ss.filter fun s => !free (ss,s)
def released (ss : List Signal) : List Signal := ss.filter fun s => free (ss,s)

theorem free_exact (ss : List Signal) (s : Signal) :
    free (ss,s) = true ↔ UnitImage ss s := by
  simp only [free,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,UnitImage,unitRows,
    AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,value]

theorem residue_exact {ss : List Signal} {s : Signal} :
    s ∈ residue ss ↔ s ∈ ss ∧ ¬ UnitImage ss s := by
  simp [residue,List.mem_filter,Bool.eq_false_iff,free_exact]

private theorem distribute (a b : Nat → Bool) (s : Signal) :
    value (fun n => a n ^^ b n) s = (value a s ^^ value b s) := by
  induction s with
  | nil => rfl
  | cons n ns ih =>
    change (a n ^^ b n) + value (fun n => a n ^^ b n) ns =
      ((a n + value a ns) ^^ (b n + value b ns))
    rw [ih]
    generalize a n = x
    generalize b n = y
    generalize value a ns = u
    generalize value b ns = v
    cases x <;> cases y <;> cases u <;> cases v <;> rfl

private theorem zero_value (s : Signal) : value (fun _ => false) s = false := by
  induction s with
  | nil => rfl
  | cons x tail ih =>
    change false + value (fun _ => false) tail = false
    rw [ih]
    rfl

theorem fill_free_coordinates (ss moving : List Signal) (a : Nat → Bool) (wanted : Signal → Bool)
    (independent : ∀ s ∈ moving, UnitImage ss s) :
    ∃ b : Nat → Bool, ∀ s ∈ ss,value b s = if s ∈ moving then wanted s else value a s := by
  induction moving with
  | nil => exact ⟨a,by simp⟩
  | cons t todo ih =>
    obtain ⟨p,old⟩ := ih (fun s used => independent s (List.mem_cons_of_mem _ used))
    obtain ⟨flip,toggle⟩ := independent t List.mem_cons_self
    let need := value p t != wanted t
    let b := fun n => p n ^^ (if need then flip n else false)
    refine ⟨b,?_⟩
    intro s used
    change value (fun n => p n ^^ (if need then flip n else false)) s = _
    rw [distribute]
    by_cases eq : s = t
    · subst s
      rw [ite_eq_left List.mem_cons_self]
      have on := toggle t used
      simp only [beq_self_eq_true] at on
      unfold need
      generalize hv : value p t = w
      generalize hg : wanted t = g
      cases w <;> cases g <;> simp [on,zero_value]
    · have off : value flip s = false := by
        rw [toggle s used]
        exact Bool.eq_false_iff.mpr (fun yes => eq (beq_iff_eq.mp yes))
      have same : value (fun n => if need then flip n else false) s = false := by
        by_cases yes : need = true
        · simpa only [yes,↓reduceIte] using off
        · have no := Bool.eq_false_iff.mpr yes
          simp [no,zero_value]
      rw [same,Bool.xor_false,old s used]
      simp only [List.mem_cons,eq,false_or]

theorem unit_exact {ss : List Signal} {s : Signal} (used : s ∈ ss) :
    UnitImage ss s ↔ ∀ a : Nat → Bool,∀ bit : Bool,∃ b : Nat → Bool,
      value b s = bit ∧ ∀ t ∈ ss,t ≠ s → value b t = value a t := by
  constructor
  · intro free a bit
    obtain ⟨b,hb⟩ := fill_free_coordinates ss [s] a (fun _ => bit) (fun _ hu => by
      obtain rfl := List.mem_singleton.mp hu
      exact free)
    exact ⟨b,by simpa using hb s used,fun t ht apart => by simpa [apart] using hb t ht⟩
  · intro h
    obtain ⟨p,one,rest⟩ := h (fun _ => false) true
    refine ⟨p,fun t ht => ?_⟩
    by_cases eq : t = s
    · subst t
      simpa using one
    have off : (t == s) = false := Bool.eq_false_iff.mpr (fun yes => eq (beq_iff_eq.mp yes))
    rw [off]
    exact (rest t ht eq).trans (zero_value t)

theorem complete_profile (ss : List Signal) (a : Nat → Bool) (wanted : Signal → Bool)
    (h : ∀ s ∈ residue ss,value a s = wanted s) :
    ∃ b : Nat → Bool,∀ s ∈ ss,value b s = wanted s := by
  obtain ⟨b,hb⟩ := fill_free_coordinates ss (released ss) a wanted
    (fun t ht => (free_exact ss t).mp (List.mem_filter.mp ht).2)
  refine ⟨b,fun s used => ?_⟩
  by_cases remove : s ∈ released ss
  · simpa [remove] using hb s used
  · have core : s ∈ residue ss := by
      have no : free (ss,s) ≠ true := fun yes => remove (List.mem_filter.mpr ⟨used,yes⟩)
      exact residue_exact.mpr ⟨used,fun hu => no ((free_exact ss s).mpr hu)⟩
    exact (by simpa [remove] using hb s used : value b s = value a s).trans (h s core)

theorem residue_idempotent (ss : List Signal) : residue (residue ss) = residue ss := by
  apply List.filter_eq_self.mpr
  intro s hs
  have unable := (residue_exact.mp hs).2
  have stay : free (residue ss,s) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,profile⟩ := (free_exact _ _).mp yes
    exact unable (complete_profile ss a (fun t => t == s) profile)
  simp [stay]

def number (p : List Signal × Signal) : Nat := @List.idxOf Signal instBEqOfDecidableEq p.2 p.1
def binding (p : List Signal × Signal) : Binding := (number p,⟨p.2,false⟩)

def prepare (f : Formula) : Request :=
  let norm := normalize f
  let ss := supports norm
  (norm.relabel (fun s => number (ss,s)),(residue ss).map fun s => binding (ss,s))

def strip (f : Formula) : Option Formula := project (prepare f)

def Agrees (ss : List Signal) (a b : Nat → Bool) : Prop := ∀ s ∈ ss,value a s = value b s

private theorem internal_exact (f : Formula) (u : Nat → Bool) :
    (prepare f).1.eval u = (normalize f).eval (fun s => u (number (supports (normalize f),s))) := by
  simp [prepare,CNF.eval_relabel,Function.comp_def]

theorem boundary_exact (f : Formula) (a : Nat → Bool) :
    Boundary (prepare f) a ↔
      ∃ b : Nat → Bool,f.eval (value b) = true ∧ Agrees (residue (supports (normalize f))) b a := by
  let ss := supports (normalize f)
  constructor
  · rintro ⟨u,hu,bindings⟩
    have pins (s : Signal) (hs : s ∈ residue ss) : value a s = u (number (ss,s)) := by
      have bound := bindings (binding (ss,s)) (List.mem_map_of_mem hs)
      simpa [binding,read] using bound.symm
    obtain ⟨b,hb⟩ := complete_profile ss a (fun s => u (number (ss,s))) pins
    refine ⟨b,?_,fun s hs => (hb s (List.mem_filter.mp hs).1).trans (pins s hs).symm⟩
    rw [internal_exact] at hu
    rw [← normalize_eval f b]
    rwa [CNF.eval_congr (fun s used => hb s (known_support used))]
  · rintro ⟨b,hb,agree⟩
    let u := fun n => value b (ss.getD n [])
    have label (s : Signal) (used : s ∈ ss) : u (number (ss,s)) = value b s := by
      have found : ss[@List.idxOf Signal instBEqOfDecidableEq s ss]? = some s := by
        let : BEq Signal := instBEqOfDecidableEq
        exact List.getElem?_idxOf used
      simp [u,number,List.getD_eq_getElem?_getD,found]
    refine ⟨u,?_,?_⟩
    · rw [internal_exact,CNF.eval_congr (fun s used => label s (known_support used)),normalize_eval]
      exact hb
    · intro e he
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
      have same := label s (List.mem_filter.mp hs).1
      simpa [binding,read] using same.trans (agree s hs)

theorem strip_exact {f out : Formula} (done : strip f = some out) (a : Nat → Bool) :
    out.eval (value a) = true ↔
      ∃ b : Nat → Bool,f.eval (value b) = true ∧ Agrees (residue (supports (normalize f))) b a :=
  (project_exact done a).trans (boundary_exact f a)

theorem strip_sat {f out : Formula} (done : strip f = some out) :
    (∃ a,out.eval (value a) = true) ↔ ∃ a,f.eval (value a) = true := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,live,_⟩ := (strip_exact done a).mp yes
    exact ⟨b,live⟩
  · rintro ⟨b,yes⟩
    exact ⟨b,(strip_exact done b).mpr ⟨b,yes,fun _ _ => rfl⟩⟩

theorem strip_some {f : Formula} (width : ∀ r ∈ f,r.length ≤ 2) : ∃ out,strip f = some out := by
  have fit : fits (prepare f).1 = true := by
    apply List.all_eq_true.mpr
    intro r used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    simpa [Clause.relabel] using width c hc
  simp [strip,project,fit]

theorem strip_size {f out : Formula} (done : strip f = some out) :
    let m := (residue (supports (normalize f))).length
    out.length ≤ 1 + 2*m + 4*m^2 := by
  let bs := (prepare f).2
  have numberOfGroups : (groups bs).length ≤ bs.length := by
    simpa only [groups,normalized,List.length_map] using
      (List.dedup_sublist ((normalized bs).map Prod.fst)).length_le
  have len : bs.length = (residue (supports (normalize f))).length := by
    simp [bs,prepare]
  dsimp only
  rw [← len]
  have leSq := Nat.pow_le_pow_left numberOfGroups 2
  have bound := project_size done
  change out.length ≤ 1 + 2*(groups bs).length + 4*(groups bs).length^2 at bound
  omega

end CanonicalResidual.AffineSignalProjection.FreeProjection
