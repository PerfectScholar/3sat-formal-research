import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySolver
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open Gram (Vector Weight)
set_option maxHeartbeats 3100000

abbrev BindingTable := Kernel.BindingTable

def testEquation (x y : Nat) (flip : Bool) : Eqn := ⟨mask x++mask y,flip⟩

theorem test_exact (x y : Nat) (flip : Bool) (a : Nat→Bool) :
    (testEquation x y flip).Holds a↔productPaint a x=(if flip then !(productPaint a y) else productPaint a y) := by
  change ((mask x++mask y).map a).sum=flip↔_
  rw [List.map_append,List.sum_append,paint_mask,paint_mask,Bool.add_eq_xor]
  cases flip <;> cases ((mask x).map a).sum <;> cases ((mask y).map a).sum <;> decide

def compare (g : Equations) (x y : Nat) : Option Bool :=
  if AffineWidthTwo.implies (g,testEquation x y false) then some false
  else if AffineWidthTwo.implies (g,testEquation x y true) then some true else none

theorem compare_refl (g : Equations) (x : Nat) : compare g x x=some false := by
  have eq : AffineWidthTwo.implies (g,testEquation x x false)=true :=
    (AffineWidthTwo.implies_exact _ _).mpr (fun a _=>(test_exact x x false a).mpr rfl)
  simp [compare,eq]

theorem compare_sound (g : Equations) (x y : Nat) (b : Bool) (h : compare g x y=some b)
    (a : Nat→Bool) (fit : g.Holds a) : productPaint a x=(if b then !(productPaint a y) else productPaint a y) := by
  unfold compare at h
  split at h
  · rename_i yes
    have eq : b=false := (Option.some.inj h).symm
    subst b
    exact (test_exact x y false a).mp ((AffineWidthTwo.implies_exact _ _).mp yes a fit)
  · split at h
    · rename_i yes
      have eq : b=true := (Option.some.inj h).symm
      subst b
      exact (test_exact x y true a).mp ((AffineWidthTwo.implies_exact _ _).mp yes a fit)
    · contradiction

def chooseKey (g : Equations) (ks : List Nat) (x : Nat) : Nat×Bool :=
  let y := (ks.find? fun y=>(compare g x y).isSome).getD x
  (y,(compare g x y).getD false)

theorem choose_key_sound (g : Equations) (ks : List Nat) (x : Nat) (xm : x∈ks) :
    (chooseKey g ks x).1∈ks ∧ compare g x (chooseKey g ks x).1=some (chooseKey g ks x).2 := by
  unfold chooseKey
  cases h : ks.find? (fun y=>(compare g x y).isSome) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h x xm) (by simp [compare_refl]))
  | some y =>
    have ym := List.mem_of_find?_eq_some h
    have hit := List.find?_some (p:=fun y=>(compare g x y).isSome) h
    simp only [Option.getD_some]
    cases eq : compare g x y with
    | none => simp [eq] at hit
    | some b => simp [ym]

def bindings (g : Equations) (ks : List Nat) : BindingTable := ks.map fun x=>(x,chooseKey g ks x)

theorem cached_binding (g : Equations) (ks : List Nat) (x : Nat) (xm : x∈ks) :
    cached (bindings g ks) x=chooseKey g ks x := by
  unfold cached
  cases h : (bindings g ks).find? (fun p=>p.1==x) with
  | none =>
    have mem : (x,chooseKey g ks x)∈bindings g ks := List.mem_map_of_mem xm
    exact False.elim ((List.find?_eq_none.mp h _ mem) (by simp))
  | some p =>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have eq : y=x := beq_iff_eq.mp (List.find?_some (p:=fun p : Nat×(Nat×Bool)=>p.1==x) h)
    simp [eq]

def recover (bt : BindingTable) (a : Nat→Bool) (x : Nat) : Bool :=
  let p := cached bt x
  if p.2 then !(a p.1) else a p.1

theorem cached_read (bt : BindingTable) (v : Vector) (a : Nat→Bool) :
    Gram.read a (v.map (movedCached bt))=Gram.read (recover bt a) v := by
  induction v with
  | nil => rfl
  | cons w ws ih =>
    change Gram.entryValue a (movedCached bt w)+Gram.read a (ws.map (movedCached bt))=
      Gram.entryValue (recover bt a) w+Gram.read (recover bt a) ws
    rw [ih]
    cases flip : (cached bt w.1).2 <;> cases chosen : a (cached bt w.1).1 <;>
      simp [movedCached,recover,Gram.entryValue,Gram.spinVal,flip,chosen]

def quotientPrepared (g : Equations) (ls : System) : System :=
  let bt := bindings g (names ls)
  ls.map fun v=>canonical (v.map (movedCached bt))

def quotient (vs : System) (g : Equations) : System := quotientPrepared g (liftSystem vs)

theorem quotient_read (g : Equations) (ls : System) (v : Vector) (a : Nat→Bool) :
    Gram.read a (canonical (v.map (movedCached (bindings g (names ls)))))=
      Gram.read (recover (bindings g (names ls)) a) v := by
  rw [canonical_read,cached_read]

theorem quotient_model (vs : System) (g : Equations) (a : Nat→Bool)
    (fit : Satisfies vs a) (base : g.Holds a) :
    Satisfies (quotient vs g) (productPaint a) := by
  let ls := liftSystem vs
  let p := productPaint a
  have live := lift_model vs a fit
  intro v vm
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp vm
  rw [quotient_read]
  have same : Gram.read (recover (bindings g (names ls)) p) old=Gram.read p old := by
    apply TallyProject.read_agree
    intro w wm
    have xm := names_cover ls old om (List.mem_map_of_mem wm)
    have rel := (choose_key_sound g (names ls) w.1 xm).2
    change (if (cached (bindings g (names ls)) w.1).2 then !(p (cached (bindings g (names ls)) w.1).1)
      else p (cached (bindings g (names ls)) w.1).1)=p w.1
    rw [cached_binding g (names ls) w.1 xm]
    exact (compare_sound g _ _ _ rel a base).symm
  exact same.trans (live old om)

theorem quotient_lift_model (vs : System) (g : Equations) (a : Nat→Bool)
    (fit : Satisfies (quotient vs g) a) :
    Satisfies (liftSystem vs) (recover (bindings g (names (liftSystem vs))) a) := by
  intro v vm
  rw [←quotient_read]
  exact fit _ (List.mem_map_of_mem vm)

theorem quotient_exact (vs : System) (g : Equations) (sound : ∀ a,Satisfies vs a → g.Holds a) :
    (∃ a,Satisfies (quotient vs g) a)↔∃ a,Satisfies vs a := by
  constructor
  · rintro ⟨a,fit⟩
    exact (lift_exact vs).mp ⟨_,quotient_lift_model vs g a fit⟩
  · rintro ⟨a,fit⟩
    exact ⟨productPaint a,quotient_model vs g a fit (sound a fit)⟩

theorem quotient_names (vs : System) (g : Equations) :
    names (quotient vs g)⊆names (liftSystem vs) := by
  intro x xm
  obtain ⟨v,vm,here⟩ := List.mem_flatMap.mp (List.mem_dedup.mp xm)
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp vm
  obtain ⟨w,wm,eq⟩ := List.mem_map.mp (Feedback.canonical_names _ here)
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp wm
  have pm' := names_cover (liftSystem vs) old om (List.mem_map_of_mem pm)
  have chosen := (choose_key_sound g (names (liftSystem vs)) p.1 pm').1
  change (cached (bindings g (names (liftSystem vs))) p.1).1=x at eq
  rw [cached_binding g (names (liftSystem vs)) p.1 pm'] at eq
  exact eq ▸ chosen

theorem pair_rows_sound_general (ls : System) (a : Nat→Bool) (fit : Satisfies ls (productPaint a)) :
    (pairRows (Kernel.prepare ls)).Holds a := by
  intro e em
  obtain ⟨key,km,rfl⟩ := List.mem_map.mp em
  let ctx := (names ls,basis ls)
  let p := binding ctx key
  let z := ctx.1.getD p.1 0
  have eq := lift_solution ls (productPaint a) fit key km
  change (if p.2 then !(productPaint a z) else productPaint a z)=productPaint a key at eq
  rw [paint_mask,paint_mask] at eq
  change ((mask key++mask z).map a).sum=p.2
  rw [List.map_append,List.sum_append,Bool.add_eq_xor]
  cases h : p.2 <;> cases x : ((mask key).map a).sum <;> cases y : ((mask z).map a).sum <;>
    simp [h,x,y] at eq ⊢

theorem learned_scope (vs : System) (g : Equations) (e : Eqn)
    (em : e∈pairRows (Kernel.prepare (quotient vs g))) : e.vars⊆names vs := by
  let q := quotient vs g
  obtain ⟨key,km,rfl⟩ := List.mem_map.mp em
  let i := (names q).idxOf key
  have ilt : i<(names q).length := List.idxOf_lt_length_of_mem km
  let j := (representative (basis q) (names q).length i).1
  have jlt : j<(names q).length := (representative_sound (basis q) (names q).length i ilt).1
  have jm : (names q).getD j 0∈names q := by
    rw [List.getD_eq_getElem _ _ jlt]
    exact List.getElem_mem jlt
  intro x xm
  change x∈mask key++mask ((names q).getD j 0) at xm
  rcases List.mem_append.mp xm with first|second
  · exact mask_source vs key (quotient_names vs g km) first
  · exact mask_source vs _ (quotient_names vs g jm) second

#print axioms compare_sound
#print axioms choose_key_sound
#print axioms cached_binding
#print axioms quotient_model
#print axioms quotient_lift_model
#print axioms quotient_exact
#print axioms quotient_names
#print axioms pair_rows_sound_general
#print axioms learned_scope

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

