import ResidualAffineEmptyThreeEncodingWidth

/-! Fill nonempty clauses of length at most three using both signs of private
variables. Both this padding and the subsequent affine-empty encoding preserve
ordinary resolution width thresholds from three upward. -/
namespace CanonicalResidual.AffineEmptyThreeEncoding.Padding

open Cslib.Logic.PL
open UnitCutWidth (Covered covered_resolve)

set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

def Shape (f : CNF Nat) : Prop :=
  ∀ r ∈ f, r ≠ [] ∧ r.length ≤ 3 ∧ (r.map Prod.fst).Nodup

def fork (v : Nat) (r : Clause Nat) : CNF Nat := [(v,true)::r,(v,false)::r]

def fill (p : Entry) : CNF Nat :=
  match p.1 with
  | [a] => fork (link p.2) [(pad p.2,true),visible a] ++ fork (link p.2) [(pad p.2,false),visible a]
  | [a,b] => fork (link p.2) [visible a,visible b]
  | r => [r.map visible]

def padded (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap fill

def build (f : CNF Nat) : CNF Nat := encode (padded f)

private theorem fill_length (p : Entry) : (fill p).length ≤ 4 := by
  rcases p with ⟨r,i⟩
  match r with
  | [] => simp [fill]
  | [_] => simp [fill,fork]
  | [_,_] => simp [fill,fork]
  | _::_::_::_ => simp [fill]

theorem build_length_le (f : CNF Nat) : (build f).length ≤ 12*f.length := by
  have count (ps : List Entry) : (ps.flatMap fill).length ≤ 4*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have room := fill_length p
      omega
  have bound : (padded f).length ≤ 4*f.length := by simpa [padded] using count f.zipIdx
  change (encode (padded f)).length ≤ 12*f.length
  rw [encode_length]
  omega

private theorem visible_link_ne (l : Literal Nat) (i : Nat) : (visible l).1 ≠ link i := by
  dsimp [visible,link]
  omega

private theorem visible_pad_ne (l : Literal Nat) (i : Nat) : (visible l).1 ≠ pad i := by
  dsimp [visible,pad]
  omega

private theorem link_pad_ne (i : Nat) : link i ≠ pad i := by
  dsimp [link,pad]
  omega

private theorem visible_names_ne {a b : Literal Nat} (distinct : a.1 ≠ b.1) : (visible a).1 ≠ (visible b).1 := by
  dsimp [visible]
  omega

private theorem names_pair {a b : Literal Nat} (unique : ([a,b].map Prod.fst).Nodup) : a.1 ≠ b.1 := by
  simpa using (List.nodup_cons.mp unique).1

private theorem fork_shape {v : Nat} {a b : Literal Nat} (first : v ≠ a.1) (second : v ≠ b.1)
    (other : a.1 ≠ b.1) : (fork v [a,b]).IsExactThreeDistinct := by
  intro r used
  simp only [fork,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,first,second,other⟩

theorem fill_shape {p : Entry} (ne : p.1 ≠ []) (size : p.1.length ≤ 3) (unique : (p.1.map Prod.fst).Nodup) :
    (fill p).IsExactThreeDistinct := by
  rcases p with ⟨c,i⟩
  intro r used
  match c, ne, size with
  | [], h, _ => exact (h rfl).elim
  | [a], _, _ =>
    have both (b : Bool) : (fork (link i) [(pad i,b),visible a]).IsExactThreeDistinct :=
      fork_shape (link_pad_ne i) (Ne.symm (visible_link_ne a i)) (Ne.symm (visible_pad_ne a i))
    exact (List.mem_append.mp used).elim (both true r) (both false r)
  | [a,b], _, _ =>
    exact fork_shape (Ne.symm (visible_link_ne a i)) (Ne.symm (visible_link_ne b i))
      (visible_names_ne (names_pair unique)) r used
  | [a,b,c], _, _ =>
    have eq : r = [visible a,visible b,visible c] := List.mem_singleton.mp used
    subst r
    have ⟨ab,ac,bc⟩ : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
      simpa [List.nodup_cons,not_or,and_assoc] using unique
    exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,visible_names_ne ab,visible_names_ne ac,visible_names_ne bc⟩
  | a::b::c::d::rs, _, large =>
    simp only [List.length_cons] at large
    omega

theorem padded_shape {f : CNF Nat} (shape : Shape f) : (padded f).IsExactThreeDistinct := by
  intro r used
  obtain ⟨p,indexed,body⟩ := List.mem_flatMap.mp used
  obtain ⟨ne,size,unique⟩ := shape _ (List.fst_mem_of_mem_zipIdx indexed)
  exact fill_shape ne size unique r body

private theorem fork_eval (v : Nat) (r : Clause Nat) (a : Nat → Bool) : (fork v r).eval a = r.eval a := by
  cases bit : a v <;> simp [fork,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit]

private theorem visible_lit (l : Literal Nat) (a : Nat → Bool) : (visible l).eval a = l.eval (project a) := rfl

private theorem visible_eval (r : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (r.map visible) = r.eval (project a) := by
  induction r with
  | nil => rfl
  | cons l rest ih => simp only [List.map_cons,Clause.eval_cons,visible_lit,ih]

theorem fill_eval (p : Entry) (a : Nat → Bool) : (fill p).eval a = p.1.eval (project a) := by
  rcases p with ⟨r,i⟩
  match r with
  | [] => rfl
  | [l] =>
    change CNF.eval a (fork (link i) [(pad i,true),visible l] ++ fork (link i) [(pad i,false),visible l]) =
      Clause.eval (project a) [l]
    cases bit : a (pad i) <;> simp [CNF.eval_append,fork_eval,Clause.eval_cons,Literal.eval,bit,visible,project]
  | [l,k] =>
    change (fork (link i) [visible l,visible k]).eval a = Clause.eval (project a) [l,k]
    simp [fork_eval,Clause.eval_cons,visible_lit]
  | l::k::m::rs =>
    change CNF.eval a [List.map visible (l::k::m::rs)] = Clause.eval (project a) (l::k::m::rs)
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,visible_eval]

theorem padded_eval (f : CNF Nat) (a : Nat → Bool) : (padded f).eval a = f.eval (project a) := by
  apply Bool.eq_iff_iff.mpr
  rw [padded,CNF.eval_flatMap_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro all r hr
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hr
    exact (fill_eval (r,i) a).symm.trans (all _ (List.mk_mem_zipIdx_iff_getElem?.mpr atIndex))
  · intro all p hp
    exact (fill_eval p a).trans (all _ (List.fst_mem_of_mem_zipIdx hp))

theorem padded_satisfiable (f : CNF Nat) : (padded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨project a,(padded_eval f a).symm.trans model⟩
  · rintro ⟨a,model⟩
    let lift (v : Nat) := a (v/2)
    refine ⟨lift,(padded_eval f lift).trans ?_⟩
    have same : project lift = a := by
      funext v
      have index : (2*v)/2 = v := by omega
      simp [project,lift,index]
    rwa [same]

private theorem subset_fork {v : Nat} {r s : Clause Nat} (used : s ∈ fork v r) : r ⊆ s := by
  simp only [fork,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact fun _ present => List.mem_cons_of_mem _ present

theorem subset_fill {p : Entry} {r : Clause Nat} (used : r ∈ fill p) : p.1.map visible ⊆ r := by
  rcases p with ⟨c,i⟩
  match c with
  | [] => intro l used; exact (List.not_mem_nil used).elim
  | [a] =>
    rcases List.mem_append.mp used with first | second
    · exact fun _ h => subset_fork first (List.mem_cons_of_mem _ h)
    · exact fun _ h => subset_fork second (List.mem_cons_of_mem _ h)
  | [a,b] => exact subset_fork used
  | a::b::c::cs =>
    obtain rfl := List.mem_singleton.mp used
    exact List.Subset.refl _

private theorem rename_visible (l : Literal Nat) : rename (fun v => (v/2,true)) (visible l) = l := by
  obtain ⟨v,b⟩ := l
  have half : (2*v)/2 = v := by omega
  cases b <;> simp [rename,visible,half]

theorem padded_width_back {f : CNF Nat} {w : Nat} (wide : 3 ≤ w) (shape : Shape f)
    (proof : (padded f).RefutableInWidth w) : f.RefutableInWidth w := by
  apply transfer_refutation (fun v => (v/2,true)) _ proof
  intro c used _
  obtain ⟨p,indexed,body⟩ := List.mem_flatMap.mp used
  have source := List.fst_mem_of_mem_zipIdx indexed
  refine .inr ⟨p.1,.input source ((List.toFinset_card_le _).trans ((shape _ source).2.1.trans wide)),fun l hl => ?_⟩
  exact List.mem_map.mpr ⟨visible l,subset_fill body (List.mem_map_of_mem hl),rename_visible l⟩

private theorem strip_fork {f : CNF Nat} {w v : Nat} {r : Clause Nat}
    (pos : Covered w f ((v,true)::r)) (neg : Covered w f ((v,false)::r)) (small : r.width ≤ w) :
    Covered w f r := by
  apply covered_resolve (v := v) pos neg small
  intro l used
  rcases Clause.mem_resolvent.mp used with ⟨left,off⟩ | ⟨right,off⟩
  · exact (List.mem_cons.mp left).resolve_left off
  · exact (List.mem_cons.mp right).resolve_left off

private theorem fork_inputs {f : CNF Nat} {w v : Nat} {r : Clause Nat}
    (subset : fork v r ⊆ f) (fits : r.length+1 ≤ w) : Covered w f r := by
  have supported (b : Bool) : Covered w f ((v,b)::r) := by
    have used : (v,b)::r ∈ fork v r := by cases b <;> simp [fork]
    exact ⟨_,.input (subset used) ((List.toFinset_card_le _).trans fits),List.Subset.refl _⟩
  exact strip_fork (supported true) (supported false) ((List.toFinset_card_le _).trans (by omega))

private theorem fill_input {g : CNF Nat} {p : Entry} {w : Nat} (wide : 3 ≤ w)
    (small : p.1.length ≤ 3) (sub : fill p ⊆ g) : Covered w g (p.1.map visible) := by
  rcases p with ⟨r,i⟩
  match r, small with
  | [], _ =>
    exact ⟨[],.input (sub (List.mem_singleton_self _)) (by simp),List.Subset.refl _⟩
  | [l], _ =>
    have one : Covered w g [(pad i,true),visible l] := fork_inputs
      (fun _ h => sub (List.mem_append_left _ h)) (by simpa using wide)
    have two : Covered w g [(pad i,false),visible l] := fork_inputs
      (fun _ h => sub (List.mem_append_right _ h)) (by simpa using wide)
    exact strip_fork one two ((List.toFinset_card_le _).trans (by simp; omega))
  | [l,k], _ => exact fork_inputs sub (by simpa using wide)
  | l::k::m::rs, small =>
    exact ⟨_,.input (sub (List.mem_singleton_self _)) ((List.toFinset_card_le _).trans
      ((List.length_map _).trans_le (small.trans wide))),List.Subset.refl _⟩

private theorem right_cover {f : CNF Nat} {p : Entry} {w : Nat} (wide : 3 ≤ w)
    (used : p ∈ f.zipIdx) (b : Bool) :
    Covered w (encode f) [(pad p.2,b),(link p.2,false),read p.1 2] := by
  have inPacket : right p b ∈ packet p := by cases b <;> simp [packet]
  have source : right p b ∈ encode f := List.mem_flatMap.mpr ⟨p,used,inPacket⟩
  exact ⟨right p b,.input source ((List.toFinset_card_le _).trans wide),by simp [right]⟩

private theorem encode_input {f : CNF Nat} {r : Clause Nat} {i w : Nat} (wide : 3 ≤ w)
    (used : (r,i) ∈ f.zipIdx) (shape : r.IsExactThreeDistinct) : Covered w (encode f) (r.map visible) := by
  have two : Covered w (encode f) [(link i,false),read r 2] :=
    strip_fork (right_cover wide used true) (right_cover wide used false)
      ((List.toFinset_card_le _).trans (by simp; omega))
  have inPacket : left (r,i) ∈ packet (r,i) := by simp [packet]
  have member : left (r,i) ∈ encode f := List.mem_flatMap.mpr ⟨(r,i),used,inPacket⟩
  have first : Covered w (encode f) (left (r,i)) :=
    ⟨_,.input member ((List.toFinset_card_le _).trans wide),List.Subset.refl _⟩
  obtain ⟨a,b,c,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  apply covered_resolve (v := link i) (r := [visible a,visible b,visible c]) first two
    ((List.toFinset_card_le _).trans wide)
  intro l taken
  rcases Clause.mem_resolvent.mp taken with ⟨head,off⟩ | ⟨tail,off⟩
  · simp only [left,read,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl | rfl | same
    · simp
    · simp
    · exact (off same).elim
  · rcases List.mem_cons.mp tail with same | third
    · exact (off same).elim
    · obtain rfl := List.mem_singleton.mp third
      simp [read]

private theorem rename_double (r : Clause Nat) : r.map (rename (fun v => (2*v,true))) = r.map visible := by
  apply List.map_congr_left
  intro l _
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem padded_width_forward {f : CNF Nat} {w : Nat} (wide : 3 ≤ w) (shape : Shape f)
    (proof : f.RefutableInWidth w) : (padded f).RefutableInWidth w := by
  apply transfer_refutation (fun v => (2*v,true)) _ proof
  intro r used _
  rw [rename_double]
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
  have indexed := List.mk_mem_zipIdx_iff_getElem?.mpr atIndex
  exact .inr (fill_input wide (shape r used).2.1
    (fun c hc => List.mem_flatMap.mpr ⟨(r,i),indexed,hc⟩))

theorem encode_width_forward {f : CNF Nat} {w : Nat} (wide : 3 ≤ w) (shape : f.IsExactThreeDistinct)
    (proof : f.RefutableInWidth w) : (encode f).RefutableInWidth w := by
  apply transfer_refutation (fun v => (2*v,true)) _ proof
  intro r used _
  rw [rename_double]
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
  exact .inr (encode_input wide (List.mk_mem_zipIdx_iff_getElem?.mpr atIndex) (shape r used))

theorem build_shape {f : CNF Nat} (shape : Shape f) :
    (build f).IsExactThreeDistinct ∧ AffineCertificate.extract (build f) = [] :=
  ⟨exact_three (padded_shape shape),extract_empty (padded_shape shape)⟩

theorem build_satisfiable {f : CNF Nat} (shape : Shape f) : (build f).Satisfiable ↔ f.Satisfiable :=
  (satisfiable_iff (padded_shape shape)).trans (padded_satisfiable f)

theorem build_width_iff {f : CNF Nat} {w : Nat} (wide : 3 ≤ w) (shape : Shape f) :
    (build f).RefutableInWidth w ↔ f.RefutableInWidth w :=
  ⟨fun h => padded_width_back wide shape (refutation_width_transfers (padded_shape shape) h),
    fun h => encode_width_forward wide (padded_shape shape) (padded_width_forward wide shape h)⟩

end CanonicalResidual.AffineEmptyThreeEncoding.Padding
