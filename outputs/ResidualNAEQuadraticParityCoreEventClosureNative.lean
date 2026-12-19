import ResidualNAEQuadraticParityCoreEventClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace.EventClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev D := encDomain
private abbrev Ds := encDomains
abbrev encConfig := encPair Ps Ds
private abbrev C := encConfig
private abbrev X := encPair Ps C

theorem refine_poly : ComputableInPolyTime (fun p : Pins×Domains×Domain=>refine p.1 p.2.1 p.2.2)
    (encPair Ps (encPair Ds D)) D := by
  let Y := encPair Ps (encPair Ds D)
  let Q := encPair Y Ps
  let src := fst Q D
  let args := src.fst'.fst'.prod ((snd Q D).prod src.snd')
  let all := allWithInput (test:=fun (p : (Pins×Domains×Domain)×Pins) t=>supports p.1.1 t p.2)
    (fst Y Ps).snd'.fst' (supports_poly.comp args)
  exact filterWithInput (test:=fun (p : Pins×Domains×Domain) q=>p.2.1.all (fun t=>supports p.1 t q))
    (snd Ps (encPair Ds D)).snd' all

theorem sweep_poly : ComputableInPolyTime (fun p : Config=>sweep p.1 p.2) C Ds := by
  let src := fst C D
  let args := src.fst'.prod (src.snd'.prod (snd C D))
  exact mapWithInput (f:=fun (p : Config) d=>refine p.1 p.2 d)
    (snd Ps Ds) (refine_poly.comp args)

private theorem invert_poly : ComputableInPolyTime invert P P :=
  (fst (encPair N N) B).prod (bool_not.comp (snd (encPair N N) B))

theorem denies_poly : ComputableInPolyTime (fun p : Pins×Pins×Pin=>denies p.1 p.2.1 p.2.2)
    (encPair Ps (encPair Ps P)) B := by
  let front := fst Ps (encPair Ps P)
  let tail := snd Ps (encPair Ps P)
  let one := cons' (invert_poly.comp tail.snd') (const [])
  exact bool_not.comp (pins_solver_poly.comp (listAppend' (listAppend' front tail.fst') one))

theorem common_poly : ComputableInPolyTime (fun p : Pins×Domain×Pin=>common p.1 p.2.1 p.2.2)
    (encPair Ps (encPair D P)) B := by
  let Y := encPair Ps (encPair D P)
  let src := fst Y Ps
  let args := src.fst'.prod ((snd Y Ps).prod src.snd'.snd')
  exact allWithInput (test:=fun (p : Pins×Domain×Pin) q=>denies p.1 q p.2.2)
    (snd Ps (encPair D P)).fst' (denies_poly.comp args)

theorem fresh_poly : ComputableInPolyTime (fun p : Config×Pin=>fresh p.1.1 p.1.2 p.2)
    (encPair C P) B := by
  let Y := encPair C P
  let src := fst Y D
  let args := src.fst'.fst'.prod ((snd Y D).prod src.snd')
  let any := anyWithInput (test:=fun (p : Config×Pin) d=>common p.1.1 d p.2)
    (fst C P).snd' (common_poly.comp args)
  exact bool_and' (bool_not.comp (contains (fst C P).fst' (snd C P))) any

theorem new_pins_poly : ComputableInPolyTime (fun p : Pins×Config=>newPins p.1 p.2.1 p.2.2) X Ps := by
  let src := fst X P
  let kept := filterWithInput (test:=fun (p : Pins×Config) q=>fresh p.2.1 p.2.2 q)
    (fst Ps C) (fresh_poly.comp (src.snd'.prod (snd X P)))
  let empty := anyWithInput (test:=fun (_ : Domains) d=>d.isEmpty) (id' (encIn:=Ds))
    ((listIsEmpty' Ps).comp (snd Ds D))
  exact (empty.comp ((snd Ps C).snd')).ite (const []) ((AutarkyProfile.dedup_poly P).comp kept)

theorem step_poly : ComputableInPolyTime (fun p : Pins×Config=>step p.1 p.2) X C := by
  let pool := fst Ps C
  let s := snd Ps C
  let newDs := sweep_poly.comp s
  let cfg := s.fst'.prod newDs
  let add := new_pins_poly.comp (pool.prod cfg)
  exact (listAppend' s.fst' add).prod newDs

theorem start_poly : ComputableInPolyTime start C C :=
  ((AutarkyProfile.dedup_poly P).comp (fst Ps Ds)).prod (snd Ps Ds)

theorem choice_count_eq (ds : Domains) : choiceCount ds=ds.flatten.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [choiceCount,List.length_flatten]

theorem count_poly : ComputableInPolyTime choiceCount Ds U := by
  rw [show choiceCount=(fun ds : Domains=>ds.flatten.length) from funext choice_count_eq]
  exact (length_list Ps).comp (flatten Ps)

private theorem sweep_bits (base : Pins) (ds : Domains) :
    (Ds (sweep base ds)).length≤(Ds ds).length :=
  length_encList_map_le _ _ (fun _ _=>length_encList_sublist Ps List.filter_sublist)

private theorem encoded_perm {α : Type} (enc : α ↪ List Bool) {xs ys : List α} (perm : xs.Perm ys) :
    (encList enc xs).length=(encList enc ys).length := by
  rw [length_encList,length_encList]
  exact (perm.map _).sum_eq

private theorem nodup_bits {xs ys : Pins} (unique : xs.Nodup) (sub : xs⊆ys) :
    (Ps xs).length≤(Ps ys).length := by
  obtain ⟨zs,perm,listed⟩ := List.subperm_iff.mp (unique.subperm sub)
  exact (length_encList_sublist P listed).trans (encoded_perm P perm).le

theorem trace_bits (pool : Pins) (s : Config) (i : Nat) :
    (C ((step pool)^[i] (start s))).length≤2*(Ps (s.1++pool)).length+1+(Ds s.2).length := by
  let stock := s.1++pool
  have inv (j : Nat) :
      ((step pool)^[j] (start s)).1.Nodup ∧ ((step pool)^[j] (start s)).1⊆stock ∧
      (Ds ((step pool)^[j] (start s)).2).length≤(Ds s.2).length := by
    induction j with
    | zero =>
      refine ⟨List.nodup_dedup _,?_,le_rfl⟩
      exact fun _ h=>List.mem_append_left _ (List.mem_dedup.mp h)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨step_nodup _ _ ih.1,step_subset _ _ _ ih.2.1 (fun _ h=>List.mem_append_right _ h),
        (sweep_bits _ _).trans ih.2.2⟩
  have b := nodup_bits (inv i).1 (inv i).2.1
  have d := (inv i).2.2
  rw [length_encPair]
  change 2*(Ps ((step pool)^[i] (start s)).1).length+1+(Ds ((step pool)^[i] (start s)).2).length≤_
  change (Ps ((step pool)^[i] (start s)).1).length≤(Ps (s.1++pool)).length at b
  omega

theorem close_with_poly : ComputableInPolyTime (fun p : Pins×Config=>closeWith p.1 p.2) X C := by
  let s := snd Ps C
  let pool := fst Ps C
  let count := unary_add' (count_poly.comp s.snd') (length_list P |>.comp pool)
  let stock := listAppend' s.fst' pool
  have bound : PolyBounded (fun p : Pins×Config=>(X p).length)
      (fun p=>2*(Ps (p.2.1++p.1)).length+1+(Ds p.2.2).length) :=
    (((PolyBounded.const 2).mul stock.polyBounded_length).add (.const 1)).add s.snd'.polyBounded_length
  exact iterateWith (step:=fun (p : Pins×Config) g=>step p.1 g)
    (id' (encIn:=X)) count (start_poly.comp s)
    (step_poly.comp ((fst X C).fst'.prod (snd X C)))
    bound (fun p i _=>trace_bits p.1 p.2 i)

def scope (s : Config) : List Nat :=
  ((s.1++s.2.flatten.flatten).flatMap (fun p=>[p.1.1,p.1.2])).dedup

def keyPool (ns : List Nat) : Pins :=
  ns.flatMap (fun x=>(ns.filter (fun y=>decide (x<y))).flatMap (fun y=>[((x,y),false),((x,y),true)]))

def poolOf (s : Config) : Pins := keyPool (scope s)

def close (s : Config) : Config := closeWith (poolOf s) s

theorem close_models (s : Config) (a : Nat→Bool) : Models (close s) a↔Models s a :=
  close_exact _ _ _

theorem close_stable (s : Config) : step (poolOf s) (close s)=close s := close_fixed _ _

theorem scope_poly : ComputableInPolyTime scope C Ns := by
  let tail := (flatten P).comp ((flatten Ps).comp (snd Ps Ds))
  let all := listAppend' (fst Ps Ds) tail
  let row := (snd Ps P).fst'
  let names := flatMapWithInput (f:=fun (_ : Pins) p=>[p.1.1,p.1.2]) (id' (encIn:=Ps))
    (cons' row.fst' (cons' row.snd' (const [])))
  exact (AutarkyProfile.dedup_poly N).comp (names.comp all)

theorem key_pool_poly : ComputableInPolyTime keyPool Ns Ps := by
  let X := encPair Ns N
  let x := (fst X N).snd'
  let y := snd X N
  let key := x.prod y
  let two := cons' (key.prod (const (encOut:=B) false)) (cons' (key.prod (const (encOut:=B) true)) (const (encOut:=Ps) []))
  let keep := filterWithInput (test:=fun (p : List Nat×Nat) y=>decide (p.2<y))
    (fst Ns N) (binary_lt' x y)
  let inner := flatMapWithInput (f:=fun (p : List Nat×Nat) y=>[((p.2,y),false),((p.2,y),true)])
    keep two
  exact flatMapWithInput (f:=fun (ns : List Nat) x=>(ns.filter (fun y=>decide (x<y))).flatMap (fun y=>[((x,y),false),((x,y),true)]))
    id' inner

theorem pool_poly : ComputableInPolyTime poolOf C Ps := key_pool_poly.comp scope_poly

theorem close_poly : ComputableInPolyTime close C C :=
  close_with_poly.comp (pool_poly.prod id')

#print axioms step_poly
#print axioms trace_bits
#print axioms close_with_poly
#print axioms close_models
#print axioms close_stable
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace.EventClosure
