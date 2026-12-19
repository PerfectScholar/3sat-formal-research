import ResidualGuardedParityDelayedSyndromeReduced

/-! Arbitrary CNF enters the actual block checker through clause copies and shared equalities. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open AffineRows (Equations Eqn)
open Cofactor (Assignment)
open AffineClauseLearning (pin)
open Cslib.Logic.PL

abbrev master := SignatureImage.original
abbrev copy := SignatureImage.coordinate

def symbols (f : CNF Nat) : List Nat := f.flatMap (fun c => c.map Prod.fst)

def baseFactor (f : CNF Nat) : Factor := ((symbols f).map master,[[]])

def clauseFactor (p : Clause Nat × Nat) : Factor :=
  (p.1.map (fun l => copy p.2 l.1),p.1.map (fun l => [pin (copy p.2 l.1,l.2)]))

def link (i v : Nat) : Eqn := ⟨[master v,copy i v],false⟩

def links (p : Clause Nat × Nat) : Equations := p.1.map (fun l => link p.2 l.1)

def encode (f : CNF Nat) : BlockPacket :=
  (f.zipIdx.flatMap links,baseFactor f :: f.zipIdx.map clauseFactor)

theorem clauseFactor_exact (p : Clause Nat × Nat) (a : Assignment) :
    Local (clauseFactor p) a ↔ ∃ l ∈ p.1, a (copy p.2 l.1) = l.2 := by
  constructor
  · rintro ⟨F,inList,h⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inList
    exact ⟨l,hl,(AffineClauseVolume.pin_holds ..).mp (h _ List.mem_cons_self)⟩
  · rintro ⟨l,hl,correct⟩
    refine ⟨_,List.mem_map_of_mem hl,?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact (AffineClauseVolume.pin_holds ..).mpr correct

theorem link_exact (i v : Nat) (a : Assignment) : (link i v).Holds a ↔ a (master v) = a (copy i v) := by
  simp only [link,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact (show ∀ x y : Bool, x+y=false ↔ x=y from fun x y => by cases x <;> cases y <;> decide) _ _

private theorem clauseFactor_scoped (p : Clause Nat × Nat) : Scoped (clauseFactor p) := by
  intro F hF e he v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hF
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp hv
  exact List.mem_map_of_mem hl

private theorem apart_copies {p q : Clause Nat × Nat} (apart : p.2 ≠ q.2) : Apart (clauseFactor p) (clauseFactor q) := by
  intro v hv hq
  obtain ⟨l,_,hl⟩ := List.mem_map.mp hv
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hq
  exact apart (SignatureImage.coordinate_inj (hl.trans hr.symm)).1

private theorem apart_base (f : CNF Nat) (p : Clause Nat × Nat) : Apart (baseFactor f) (clauseFactor p) := by
  intro v hv hq
  obtain ⟨w,_,hw⟩ := List.mem_map.mp hv
  obtain ⟨l,_,hl⟩ := List.mem_map.mp hq
  have mismatch := hw.trans hl.symm
  change 2*w = 2*Nat.pair p.2 l.1+1 at mismatch
  omega

theorem encode_valid (f : CNF Nat) : Valid (encode f).2 := by
  apply valid_cons.mpr
  refine ⟨?_,?_,?_,?_⟩
  · intro F hF
    obtain rfl := List.mem_singleton.mp hF
    simp [Affine.scope]
  · intro g hg
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
    exact apart_base f p
  · intro g hg
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
    exact clauseFactor_scoped p
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply apart_copies
    simp only [List.getElem_zipIdx,Nat.zero_add]
    exact Nat.ne_of_lt lt

def lift (a : Assignment) : Assignment := fun k =>
  if k%2=0 then a (k/2) else a (Symbolic.index k)

private theorem lift_main (a : Assignment) (v : Nat) : lift a (master v) = a v := by
  change (if (2*v)%2=0 then a (2*v/2) else a (Symbolic.index (2*v))) = a v
  rw [ite_eq_left (by omega),show 2*v/2=v by omega]

theorem lift_copy (a : Assignment) (i v : Nat) : lift a (copy i v) = a v := by
  have odd : ¬ (copy i v)%2=0 := by change ¬ (2*Nat.pair i v+1)%2=0; omega
  unfold lift
  rw [ite_eq_right odd,Symbolic.index_coordinate]

theorem lift_guard (f : CNF Nat) (a : Assignment) : (encode f).1.Holds (lift a) := by
  intro e he
  obtain ⟨p,_,inside⟩ := List.mem_flatMap.mp he
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp inside
  exact (link_exact ..).mpr ((lift_main ..).trans (lift_copy ..).symm)

theorem read_model (f : CNF Nat) (a : Assignment) (body : Holds (encode f).2 a) (guard : (encode f).1.Holds a) :
    f.eval (fun v => a (master v)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,hi,whereClause⟩ := List.mem_iff_getElem.mp hc
  have used : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by rw [List.getElem?_eq_getElem hi,whereClause])
  have picked : Local (clauseFactor (c,i)) a := body _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
  obtain ⟨l,hl,sat⟩ := (clauseFactor_exact ..).mp picked
  have row : link i l.1 ∈ (encode f).1 := List.mem_flatMap.mpr ⟨(c,i),used,List.mem_map_of_mem hl⟩
  have join := (link_exact ..).mp (guard _ row)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,join.trans sat⟩

private theorem lift_model (f : CNF Nat) (a : Assignment) (model : f.eval a = true) :
    Holds (encode f).2 (lift a) ∧ (encode f).1.Holds (lift a) := by
  constructor
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      have sat := (CNF.eval_eq_true_iff ..).mp model p.1 (List.fst_mem_of_mem_zipIdx hp)
      obtain ⟨l,hl,picked⟩ := (Clause.eval_eq_true_iff ..).mp sat
      exact (clauseFactor_exact ..).mpr ⟨l,hl,(lift_copy ..).trans picked⟩
  · exact lift_guard f a

theorem encode_exact (f : CNF Nat) :
    (∃ a, Holds (encode f).2 a ∧ (encode f).1.Holds a) ↔ f.Satisfiable := by
  exact ⟨fun ⟨a,body,guard⟩ => ⟨fun v => a (master v),read_model f a body guard⟩,
    fun ⟨a,model⟩ => ⟨lift a,lift_model f a model⟩⟩

theorem encode_guard_width (f : CNF Nat) : ∀ e ∈ (encode f).1, e.vars.length = 2 := by
  intro e seen
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp seen
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem encode_factor_width (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    ∀ g ∈ (encode f).2, g.2.length ≤ 3 ∧ ∀ F ∈ g.2, F.length ≤ 1 ∧ ∀ e ∈ F, e.vars.length = 1 := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | tail
  · simp [baseFactor]
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp tail
    refine ⟨by simpa only [clauseFactor,List.length_map] using width p.1 (List.fst_mem_of_mem_zipIdx hp),?_⟩
    intro F hF
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hF
    simp [pin]

theorem encoded_checker_exact (f : CNF Nat) :
    acceptsComponentRows (encode f).1 (encode f).2 = true ↔ f.Satisfiable :=
  (acceptsComponentRows_exact _ _ (encode_valid f)).trans (encode_exact f)

def pinned (f : CNF Nat) (a : Assignment) : Equations :=
  (encode f).1 ++ (symbols f).map (fun v => pin (master v,a v))

private theorem symbol_used {f : CNF Nat} {c : Clause Nat} {l : Literal Nat}
    (hc : c ∈ f) (hl : l ∈ c) : l.1 ∈ symbols f :=
  List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem hl⟩

private theorem pinned_bit (f : CNF Nat) (target w : Assignment) (guard : (pinned f target).Holds w)
    {v : Nat} (hv : v ∈ symbols f) : w (master v) = target v :=
  (AffineClauseVolume.pin_holds ..).mp (guard _ (List.mem_append_right _ (List.mem_map_of_mem hv)))

theorem pinned_exact (f : CNF Nat) (target : Assignment) :
    (∃ a, (pinned f target).Holds a ∧ Holds (encode f).2 a) ↔ f.eval target = true := by
  constructor
  · rintro ⟨a,guard,body⟩
    have copied := read_model f a body (fun e he => guard e (List.mem_append_left _ he))
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp copied c hc)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(pinned_bit f target a guard (symbol_used hc hl)).symm.trans sign⟩
  · intro sat
    obtain ⟨body,old⟩ := lift_model f target sat
    refine ⟨lift target,?_,body⟩
    intro e he
    rcases List.mem_append.mp he with shared | pins
    · exact old e shared
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp pins
      exact (AffineClauseVolume.pin_holds ..).mpr (lift_main ..)

private theorem pinned_owns (f : CNF Nat) (target w : Assignment) (guard : (pinned f target).Holds w)
    (g : Factor) (used : g ∈ (encode f).2) (v : Nat) (hv : v ∈ g.1) : w v = lift target v := by
  rcases List.mem_cons.mp used with rfl | copied
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact (pinned_bit f target w guard hx).trans (lift_main ..).symm
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp copied
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    have row : link p.2 l.1 ∈ (encode f).1 := List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hl⟩
    have mirror := (link_exact ..).mp (guard _ (List.mem_append_left _ row))
    exact mirror.symm.trans ((pinned_bit f target w guard (symbol_used (List.fst_mem_of_mem_zipIdx hp) hl)).trans
      (lift_copy ..).symm)

theorem pinned_probe (f : CNF Nat) (target : Assignment) :
    Target.probe (pinned f target) (Target.close (pinned f target) (encode f).2) = some (f.eval target) := by
  let G := pinned f target
  let fs := (encode f).2
  let q := Target.close G fs
  obtain ⟨fixed,_,correct,valid⟩ := Target.close_properties G fs
  have agrees : ∀ a b, (Target.context G q).Holds a → (Target.context G q).Holds b →
      ∀ g ∈ q, ∀ v ∈ g.1, a v = b v := by
    intro a b haveA haveB g used v nv
    have names : g.1 ∈ q.map Prod.fst := List.mem_map_of_mem used
    rw [show q.map Prod.fst = fs.map Prod.fst from Target.close_scopes G fs] at names
    obtain ⟨old,seen,same⟩ := List.mem_map.mp names
    have hv : v ∈ old.1 := same.symm ▸ nv
    exact (pinned_owns f target a (fun e he => haveA e (List.mem_append_left _ he)) old seen v hv).trans
      (pinned_owns f target b (fun e he => haveB e (List.mem_append_left _ he)) old seen v hv).symm
  obtain ⟨bit,found⟩ := Target.probe_complete_if_fixed G q (valid (encode_valid f)) fixed agrees
  have result := (Target.probe_exact G q found).trans ((exists_congr correct).trans (pinned_exact f target))
  change Target.probe G q = some (f.eval target)
  rw [found,Bool.eq_iff_iff.mpr result]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encode_valid
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encode_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encoded_checker_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.pinned_probe
