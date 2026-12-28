import Std

/-! Zero-start trajectories, a necessary gain inequality and a safe
order-two construction. Author dIHlHIb. AI-generated, no human review.
The scalar assumptions below are laws of the real ordered ring.
Use p = 1-e, a = 1-2e and b = 1+e. -/
namespace Trajectory
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Neg F] [Mul F] [LE F]

def within (c x : F) := -c ≤ x ∧ x ≤ c
structure Laws (abs : F → F) : Prop where
  refl : ∀ x : F, x ≤ x
  trans : ∀ {x y z : F}, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : F, x ≤ y ∨ y ≤ x
  anti : ∀ {x y : F}, x ≤ y → y ≤ x → x = y
  plus : ∀ {x y u v : F}, x ≤ y → u ≤ v → x+u ≤ y+v
  leRight : ∀ x y z : F, x+z ≤ y+z ↔ x ≤ y
  negLe : ∀ x y : F, -x ≤ -y ↔ y ≤ x
  comm : ∀ x y : F, x+y = y+x
  assoc : ∀ x y z : F, x+y+z = x+(y+z)
  zero : ∀ x : F, x+0 = x
  sub : ∀ x : F, x + -x = 0
  neg : ∀ x : F, - -x = x
  negZero : -(0 : F) = 0
  negAdd : ∀ x y : F, -(x+y) = -x + -y
  onePos : (0 : F) ≤ 1
  one : ∀ x : F, x*1 = x
  mulComm : ∀ x y : F, x*y = y*x
  distrib : ∀ x y z : F, x*(y+z) = x*y + x*z
  mulNeg : ∀ x y : F, x*(-y) = -(x*y)
  mulZero : ∀ x : F, x*0 = 0
  mulLe : ∀ {x y z : F}, 0 ≤ x → y ≤ z → x*y ≤ x*z
  absPos : ∀ {x : F}, 0 ≤ x → abs x = x
  absNeg : ∀ {x : F}, x ≤ 0 → abs x = -x
  absIff : ∀ x y : F, abs x ≤ y ↔ within y x
  absMul : ∀ x y : F, abs (x*y) = abs x * abs y
  triangle : ∀ x y : F, abs (x+y) ≤ abs x + abs y

structure Peak (p a b : F) : Prop where
  nonneg : 0 ≤ p
  below : ¬ (1 : F) ≤ p
  floorPos : 0 ≤ a
  floor : a + 1 = p + p
  limit : b + p = 1 + 1

def Comparator (Q : F → F) :=
  ∀ y, (0 ≤ y ∧ Q y = 1) ∨ (y ≤ 0 ∧ Q y = -1)

-- Newest error first. A missing past sample contributes zero.
def feedback : List F → List F → F
  | h::hs, v::vs => h*v + feedback hs vs
  | [], _ => 0
  | _::_, [] => 0
def gain (abs : F → F) (h : List F) := (h.map abs).sum
def path (p : F) (Q : F → F) (h : List F) : List F → Prop
  | [] => True
  | v::vs =>
    path p Q h vs ∧ ∃ x, within p x ∧
      let y := feedback h vs + x
      v = y + -(Q y)

def SafeTo (p : F) (Q : F → F) (h : List F) (k : Nat) :=
  ∀ vs, vs.length ≤ k → path p Q h vs → ∀ v ∈ vs, within 1 v

def Overload (p : F) (Q : F → F) (h : List F) (k : Nat) :=
  ∃ vs, vs.length ≤ k ∧ path p Q h vs ∧ ∃ v ∈ vs, ¬ within 1 v

def TrajectoryStatement (abs : F → F) : Prop :=
  Laws abs → ∀ p a b : F, Peak p a b → ∀ Q, Comparator Q → ∀ h : List F,
  (gain abs h ≤ b → ∀ k, SafeTo p Q h k) ∧
  (SafeTo p Q h (h.length+1) → a * gain abs h ≤ b) ∧
  (∀ P : List F, (∀ x ∈ P, within 1 x) →
    ¬ a * feedback h P ≤ b → Overload p Q h (h.length+1))

def copies (x : F) : Nat → F
  | 0 => 0
  | i+1 => copies x i + x

-- P(j) = c + j*s on delays 1 through N+1.
def affine (c s : F) (N : Nat) := (List.range N).map fun i => c + copies s (i+1)
def twoTaps (u : F) (N : Nat) := (1+u) :: (List.replicate (N-1) 0 ++ [-u])

def OrderTwoStatement (abs : F → F) : Prop :=
  Laws abs → ∀ p a b : F, Peak p a b → ∀ (u : F) (N : Nat),
  0 < N → 0 ≤ u → copies u N = 1 → 1 + (u+u) ≤ b →
  let h := twoTaps u N
  h.length = N+1 ∧ (∀ c s : F, feedback h (affine c s (N+1)) = c) ∧
  ∀ Q, Comparator Q → ∀ k, SafeTo p Q h k

variable {abs : F → F} (L : Laws abs)
variable {p a b : F} (hp : Peak p a b) {Q : F → F} (hq : Comparator Q)
include L
private theorem zadd (x : F) : 0+x = x := by rw [L.comm,L.zero]
private theorem minusPlus (x y : F) : x + -y + y = x := by
  rw [L.assoc,L.comm (-y),L.sub,L.zero]
private theorem plusMinus (x y : F) : x + y + -y = x := by
  rw [L.assoc,L.sub,L.zero]
private theorem rot (x y z : F) : x+(y+z) = y+(x+z) := by
  rw [← L.assoc,L.comm x y,L.assoc]
private theorem leSub (x y z : F) : x ≤ y + -z ↔ x+z ≤ y := by
  rw [← L.leRight x (y+ -z) z,minusPlus L]
private theorem subLe (x y z : F) : x+ -z ≤ y ↔ x ≤ y+z := by
  rw [← L.leRight (x+ -z) y z,minusPlus L]
private theorem negWithin {x c : F} (hx : within c x) : within c (-x) := by
  refine ⟨(L.negLe _ _).mpr hx.2,?_⟩
  have h := (L.negLe _ _).mpr hx.1
  rwa [L.neg] at h
private theorem symmLe {x y : F} (h : x ≤ y) : -y ≤ -x := (L.negLe _ _).mpr h
private theorem nonnegAbs (x : F) : 0 ≤ abs x := by
  rcases L.total 0 x with h|h
  · rwa [L.absPos h]
  · have t := symmLe L h
    rw [L.negZero] at t
    rwa [L.absNeg h]
private theorem unitNeg : (- (1 : F)) ≤ 1 := by
  have h := symmLe L L.onePos
  rw [L.negZero] at h
  exact L.trans h L.onePos
private theorem absGain (h : List F) : 0 ≤ gain abs h := by
  induction h with
  | nil => exact L.refl _
  | cons x xs ih =>
    have e := L.plus (nonnegAbs L x) ih
    rw [L.zero] at e
    exact e

private theorem dominates (h vs : List F) (hv : ∀ v ∈ vs, within 1 v) :
    abs (feedback h vs) ≤ gain abs h := by
  induction h generalizing vs with
  | nil => rw [feedback,L.absPos (L.refl _)]; exact L.refl _
  | cons x xs ih =>
    cases vs with
    | nil => rw [feedback,L.absPos (L.refl _)]; exact absGain L _
    | cons v vs =>
      have g := L.mulLe (nonnegAbs L x) ((L.absIff _ _).mpr (hv v List.mem_cons_self))
      rw [L.one,← L.absMul] at g
      rw [feedback]
      exact L.trans (L.triangle _ _) (L.plus g
        (ih vs (fun u hu => hv u (List.mem_cons_of_mem _ hu))))

include hp
private theorem pLe : p ≤ 1 := (L.total p 1).resolve_right hp.below
private theorem peakOrder : -p ≤ p := by
  have h := symmLe L hp.nonneg
  rw [L.negZero] at h
  exact L.trans h hp.nonneg
private theorem balance : a + -1 = p + -b := by
  have e : a+b = p+1 := by
    have r : a+b+p = p+1+p := by
      rw [L.assoc,hp.limit,← L.assoc,hp.floor,L.assoc,L.comm p (1 : F),← L.assoc,L.comm p (1 : F)]
    exact L.anti ((L.leRight _ _ p).mp (r ▸ L.refl _)) ((L.leRight _ _ p).mp (r ▸ L.refl _))
  have u : a + -1 + b = p := by
    rw [L.assoc,L.comm (-1 : F),← L.assoc,e,plusMinus L]
  rw [← u] -- normalize the right hand side by cancellation
  rw [plusMinus L]

private theorem pushUp (w : F) (hw : within b w) :
    ∃ x, within p x ∧ ∀ q : F,
      ((0 ≤ w+x ∧ q = 1) ∨ (w+x ≤ 0 ∧ q = -1)) → a ≤ (w+x) + -q := by
  by_cases high : p ≤ w
  · refine ⟨p,⟨peakOrder L hp,L.refl _⟩,?_⟩
    intro q bit
    have hq1 : q ≤ 1 := by
      rcases bit with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact L.refl _
      · exact unitNeg L
    rw [leSub L]
    exact L.trans (L.plus (L.refl _) hq1) (by rw [hp.floor]; exact L.plus high (L.refl _))
  have strict : ¬ (0 : F) ≤ a + -1 := by
    rw [leSub L,zadd L]
    intro h
    have le := L.plus h (L.refl 1)
    rw [hp.floor] at le
    exact hp.below ((L.leRight _ _ 1).mp (L.trans le (L.plus (L.refl _) (pLe L hp))))
  have make (y : F) (lo : w + -p ≤ y) (hi : y ≤ w+p)
      (neg : ¬ 0 ≤ y) (big : a + -1 ≤ y) :
      ∃ x, within p x ∧ ∀ q : F,
        ((0 ≤ w+x ∧ q = 1) ∨ (w+x ≤ 0 ∧ q = -1)) → a ≤ (w+x) + -q := by
    refine ⟨y + -w,⟨?_,?_⟩,?_⟩
    · rw [leSub L,L.comm]; exact lo
    · rw [subLe L,L.comm]; exact hi
    · rw [L.comm w,minusPlus L]
      rintro q (⟨h,_⟩|⟨_,rfl⟩)
      · exact (neg h).elim
      · rwa [leSub L]
  rcases L.total (w + -p) (a + -1) with h|h
  · apply make _ h _ strict (L.refl _)
    rw [balance L hp,L.comm p]
    exact L.plus hw.1 (L.refl _)
  · apply make _ (L.refl _) (L.plus (L.refl _) (peakOrder L hp)) _ h
    rwa [leSub L,zadd L]

include hq
private theorem pushDown (w : F) (hw : within b w) :
    ∃ x, within p x ∧ a ≤ -((w+x) + -(Q (w+x))) := by
  obtain ⟨x,hx,g⟩ := pushUp L hp (-w) (negWithin L hw)
  refine ⟨-x,negWithin L hx,?_⟩
  have ne : -(w + -x) = -w + x := by rw [L.negAdd,L.neg]
  rw [L.negAdd,ne,L.neg]
  have t := g (-(Q (w + -x)))
  rw [L.neg] at t
  apply t
  rw [← ne]
  rcases hq (w + -x) with ⟨h,e⟩|⟨h,e⟩
  · have k := symmLe L h
    rw [L.negZero] at k
    exact Or.inr ⟨k,by rw [e]⟩
  · have k := symmLe L h
    rw [L.negZero] at k
    exact Or.inl ⟨k,by rw [e,L.neg]⟩

private theorem safeStep (w x : F) (hw : within b w) (hx : within p x) :
    within 1 ((w+x) + -(Q (w+x))) := by
  have upper := L.plus hw.2 hx.2
  have lower := L.plus hw.1 hx.1
  rw [hp.limit] at upper
  rw [← L.negAdd,hp.limit,L.negAdd] at lower
  rcases hq (w+x) with ⟨h,e⟩|⟨h,e⟩
  · rw [e,within,leSub L,subLe L,L.comm (-1 : F),L.sub]
    exact ⟨h,upper⟩
  · rw [e,within,leSub L,subLe L (w+x) 1 (-1),L.sub]
    exact ⟨lower,h⟩

private theorem sufficient (h : List F) (hg : gain abs h ≤ b) (k : Nat) : SafeTo p Q h k := by
  intro vs len valid
  clear len
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨past,x,hx,hv⟩ := valid
    have old := ih past
    have hw := (L.absIff _ _).mp (L.trans (dominates L _ vs old) hg)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|mem
    · rw [hv]; exact safeStep L hp hq _ _ hw hx
    · exact old _ mem

-- A fresh peak input tests each side of the feedback bound.
private theorem test {h vs : List F} (safe : SafeTo p Q h (h.length+1))
    (len : vs.length ≤ h.length) (past : path p Q h vs) :
    within b (feedback h vs) := by
  let w := feedback h vs
  have sample (x : F) (hx : within p x) : within (1+1) (w+x) := by
    let q := Q (w+x)
    let v := (w+x) + -q
    have legal : path p Q h (v::vs) := ⟨past,x,hx,rfl⟩
    have hv := safe (v::vs) (Nat.succ_le_succ len) legal v List.mem_cons_self
    have hbit : within 1 q := by
      unfold q
      rcases hq (w+x) with ⟨_,e⟩|⟨_,e⟩
      · rw [e]; exact ⟨unitNeg L,L.refl _⟩
      · rw [e]; exact ⟨L.refl _,unitNeg L⟩
    have lo := L.plus hv.1 hbit.1
    have hi := L.plus hv.2 hbit.2
    unfold v at lo hi
    rw [minusPlus L,← L.negAdd] at lo
    rw [minusPlus L] at hi
    exact ⟨lo,hi⟩
  have hx : within p p := ⟨peakOrder L hp,L.refl _⟩
  have lo := (sample _ (negWithin L hx)).1
  have hi := (sample _ hx).2
  rw [← hp.limit,L.negAdd] at lo
  rw [← hp.limit] at hi
  exact ⟨(L.leRight _ _ _).mp lo,(L.leRight _ _ _).mp hi⟩

-- Build a history from the oldest requested sign to the newest.
private theorem steer (h : List F) (safe : SafeTo p Q h (h.length+1))
    (g : List F) (len : g.length ≤ h.length) :
    ∃ vs : List F, vs.length = g.length ∧ path p Q h vs ∧ a * gain abs g ≤ feedback g vs := by
  induction g with
  | nil =>
    refine ⟨[],rfl,trivial,?_⟩
    change a * 0 ≤ 0
    rw [L.mulZero]; exact L.refl _
  | cons c cs ih =>
    have small : cs.length ≤ h.length := by rw [List.length_cons] at len; omega
    obtain ⟨vs,hl,valid,lower⟩ := ih small
    let w := feedback h vs
    have bound : within b w := test L hp hq safe (by omega) valid
    have step : ∃ x, within p x ∧ a * abs c ≤ c * ((w+x) + -(Q (w+x))) := by
      rcases L.total 0 c with pos|neg
      · obtain ⟨x,hx,big⟩ := pushUp L hp w bound
        exact ⟨x,hx,by rw [L.absPos pos,L.mulComm]; exact L.mulLe pos (big _ (hq _))⟩
      · obtain ⟨x,hx,big⟩ := pushDown L hp hq w bound
        refine ⟨x,hx,?_⟩
        rw [L.mulComm]
        have t := L.mulLe (nonnegAbs L c) big
        rw [L.absNeg neg,L.mulNeg,L.mulComm (-c) (w+x + -(Q (w+x))),L.mulNeg,L.neg,L.mulComm _ c] at t
        rwa [L.absNeg neg]
    obtain ⟨x,hx,contrib⟩ := step
    let v := (w+x) + -(Q (w+x))
    refine ⟨v::vs,by simp [hl],⟨valid,x,hx,rfl⟩,?_⟩
    change a * (abs c + gain abs cs) ≤ c*v + feedback cs vs
    rw [L.distrib]
    exact L.plus contrib lower

omit L hp hq in
theorem trajectories (magnitude : F → F) : TrajectoryStatement magnitude := by
  intro laws p a b peak Q bit h
  have necessary (safe : SafeTo p Q h (h.length+1)) : a * gain magnitude h ≤ b := by
    obtain ⟨vs,len,path1,lo⟩ := steer laws peak bit h safe h (Nat.le_refl _)
    exact laws.trans lo (test laws peak bit safe (Nat.le_of_eq len) path1).2
  refine ⟨sufficient laws peak bit h,necessary,?_⟩
  intro P bounded tooBig
  apply Classical.byContradiction
  intro no
  have safe : SafeTo p Q h (h.length+1) := by
    intro vs len valid v hv
    exact Classical.byContradiction fun bad => no ⟨vs,len,valid,v,hv,bad⟩
  have le := ((laws.absIff _ _).mp (dominates laws h P bounded)).2
  exact tooBig (laws.trans (laws.mulLe peak.floorPos le) (necessary safe))

#print axioms trajectories

omit hp hq
private theorem mulCopies (x y : F) (k : Nat) :
    x * copies y k = copies (x*y) k := by
  induction k with
  | zero => exact L.mulZero _
  | succ k ih => rw [copies,L.distrib,ih,copies]

private theorem evalEnds (u x y : F) (vs : List F) :
    feedback (twoTaps u (vs.length+1)) (x::(vs ++ [y])) =
    (1+u)*x + -(u*y) := by
  have aux (zs : List F) :
      feedback (List.replicate zs.length 0 ++ [-u]) (zs ++ [y]) = -(u*y) := by
    induction zs with
    | nil =>
      simp only [List.length_nil,List.replicate_zero,List.nil_append,feedback,L.zero]
      rw [L.mulComm,L.mulNeg,L.mulComm]
    | cons z zs ih =>
      rw [List.length_cons,List.replicate_succ,List.cons_append,List.cons_append,feedback,
        L.mulComm 0,L.mulZero,zadd L,ih]
  rw [twoTaps,Nat.add_sub_cancel,feedback,aux]

private theorem affineIdentity (u c s : F) (N : Nat) (hu : copies u N = 1) :
    (1+u)*(c+s) + -(u*(c + copies s (N+1))) = c := by
  have t : u * copies s N = s := by
    rw [mulCopies L,L.mulComm,← mulCopies L,hu,L.one]
  have e : c + copies s (N+1) = (c+s) + copies s N := by
    rw [copies,L.comm (copies s N),L.assoc]
  rw [e,L.distrib u,t,L.mulComm (1+u),L.distrib,L.one,L.mulComm (c+s) u,
    L.negAdd,← L.assoc,plusMinus L,plusMinus L]

private theorem affineAll (u c s : F) (N : Nat) (hn : 0 < N) (hu : copies u N = 1) :
    feedback (twoTaps u N) (affine c s (N+1)) = c := by
  cases N with
  | zero => omega
  | succ k =>
    let vs := ((List.range k).map Nat.succ).map (fun i => c + copies s (i+1))
    have len : vs.length = k := by simp [vs]
    have shape : affine c s (k+1+1) =
        (c+s) :: (vs ++ [c + copies s (k+1+1)]) := by
      rw [affine,List.range_succ,List.range_succ_eq_map,List.map_append,List.map_cons]
      change (c + (0+s)) :: _ = _
      rw [zadd L]
      rfl
    have eval := evalEnds L u (c+s) (c + copies s (k+1+1)) vs
    rw [len] at eval
    rw [shape,eval,affineIdentity L u c s (k+1) hu]

private theorem gainTwo (u : F) (hu : 0 ≤ u) (N : Nat) :
    gain abs (twoTaps u N) = 1 + (u+u) := by
  have hz : abs 0 = 0 := L.absPos (L.refl _)
  have hn : abs (-u) = u := by
    have t := symmLe L hu
    rw [L.negZero] at t
    rw [L.absNeg t,L.neg]
  have ht : abs (1+u) = 1+u := by
    have g := L.plus L.onePos hu
    rw [L.zero] at g
    exact L.absPos g
  have mid (k : Nat) : gain abs (List.replicate k 0 ++ [-u]) = u := by
    induction k with
    | zero => simp [gain,hn,L.zero]
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append]
      change abs 0 + gain abs _ = _
      rw [hz,zadd L,ih]
  unfold twoTaps
  change abs (1+u) + gain abs _ = _
  rw [ht,mid,L.assoc]

omit L in
theorem orderTwo (magnitude : F → F) : OrderTwoStatement magnitude := by
  intro laws p a b peak u N hn pos inv size h
  refine ⟨?_,fun c s => affineAll laws u c s N hn inv,?_⟩
  · simp only [h,twoTaps,List.length_cons,List.length_append,List.length_nil,
      List.length_replicate]; omega
  · intro Q bit
    exact sufficient laws peak bit h (by unfold h; rw [gainTwo laws u pos]; exact size)
#print axioms orderTwo
end Trajectory
