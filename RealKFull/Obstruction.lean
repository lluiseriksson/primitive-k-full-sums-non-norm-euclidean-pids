import RealKFull.Minimum
namespace RealKFull
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def obstructionCheck (D : Nat) (C : Chart) : Bool :=
  let u := unit D
  decide (C.centers ≠ [] ∧ 0 < C.H ∧ 0 < C.K ∧ 6 ≤ tr D u ∧
    (N D u).natAbs = 1 ∧ (N D (conj D u)).natAbs = 1 ∧
    u.2.natAbs*u.2.natAbs*C.K.toNat ≤ 32*(C.H.toNat*C.H.toNat) ∧
    4*C.K + D*((4*C.H)*(4*C.H)) ≤ (36*C.H)*(36*C.H)) &&
  C.centers.all fun p =>
    decide (0 ≤ p.1 ∧ p.1 < C.H ∧ 0 ≤ p.2 ∧ p.2 < C.H ∧
      reduced (mul D u p) C.H ∈ C.centers ∧ reduced (mul D (conj D u) p) C.H ∈ C.centers) &&
    (List.range 49).all fun i => (List.range 9).all fun j =>
      decide (C.K.toNat ≤ (N D (rest p C.H ((i:Int)-24,(j:Int)-4))).natAbs)

theorem obstructionTable : entries.all (fun e => obstructionCheck e.D (chart e.D)) = true :=
  by decide +kernel

theorem unitProduct (D : Nat) (u x : Z) :
    (mul D u x).2 * (mul D (conj D u) x).2 =
    N D u*(x.2*x.2) - u.2*u.2*N D x ∧
    (mul D u x).2 + (mul D (conj D u) x).2 = tr D u * x.2 := by
  dsimp only [mul,conj,tr,N,binaryNorm]; expandInt

theorem boundSecond (D : Nat) (u x : Z) (ht : 6 ≤ tr D u) (hn : (N D u).natAbs = 1)
    (l : x.2.natAbs ≤ (mul D u x).2.natAbs)
    (r : x.2.natAbs ≤ (mul D (conj D u) x).2.natAbs) :
    2*(x.2.natAbs*x.2.natAbs) ≤ u.2.natAbs*u.2.natAbs*(N D x).natAbs := by
  obtain ⟨eq,s⟩ := unitProduct D u x
  have a := Int.natAbs_add_le (mul D u x).2 (mul D (conj D u) x).2
  rw [s,Int.natAbs_mul] at a
  have := Nat.mul_le_mul_right x.2.natAbs (show 6 ≤ (tr D u).natAbs by omega)
  have f : 3*(x.2.natAbs*x.2.natAbs) ≤ (mul D u x).2.natAbs*(mul D (conj D u) x).2.natAbs := by
    rw [← Nat.mul_assoc]
    by_cases h : 3*x.2.natAbs ≤ (mul D u x).2.natAbs
    · exact Nat.mul_le_mul h r
    rw [Nat.mul_comm (3*_)]
    exact Nat.mul_le_mul l (by omega)
  have m := Int.natAbs_sub_le (N D u*(x.2*x.2)) (u.2*u.2*N D x)
  rw [← eq,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,hn,Nat.one_mul] at m
  omega

theorem traceSquare (e : Entry) (he : e ∈ entries) (x : Z) :
    tr e.D x*tr e.D x = 4*N e.D x + e.D*(x.2*x.2) := by
  rcases x with ⟨a,b⟩
  have h := normForm e he a b 0 (0,0)
  simp only [remainderForm,Int.mul_zero,Int.sub_zero,rest] at h
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at h
  dsimp only [tr]
  omega

theorem smallCoordinates (e : Entry) (he : e ∈ entries) (x : Z) (H K : Int)
    (hp : 0 < H) (hx : (N e.D x).natAbs < K.toNat)
    (hb : 2*(x.2.natAbs*x.2.natAbs) ≤ 32*(H.toNat*H.toNat))
    (cap : 4*K+e.D*((4*H)*(4*H)) ≤ (36*H)*(36*H)) :
    -24*H < x.1 ∧ x.1 < 24*H ∧ -4*H ≤ x.2 ∧ x.2 ≤ 4*H := by
  have hh : x.2.natAbs ≤ 4*H.toNat := by
    by_cases g : 4*H.toNat < x.2.natAbs
    · have h := Nat.mul_lt_mul_of_pos_left g (show 0 < 4*H.toNat by omega)
      have := Nat.mul_le_mul_right x.2.natAbs (Nat.le_of_lt g)
      rw [Nat.mul_mul_mul_comm] at h
      omega
    omega
  have m := Int.mul_self_le_mul_self (a:=(x.2.natAbs:Int)) (b:=4*H) (by omega) (by omega)
  rw [Int.natAbs_mul_self'] at m
  have k := Int.mul_le_mul_of_nonneg_left m (show 0 ≤ (e.D:Int) by omega)
  have t := traceSquare e he x
  have ht : (tr e.D x).natAbs ≤ (36*H).toNat := by
    by_cases l : 36*H < ((tr e.D x).natAbs:Int)
    · have p := Int.mul_self_lt_mul_self (by omega) l
      rw [Int.natAbs_mul_self'] at p
      omega
    omega
  unfold tr at ht
  have ht' : e.D%2 = 0 ∨ e.D%2 = 1 := by omega
  rcases ht' with a|a <;> rw [a] at ht <;> simp only [Int.natCast_zero,Int.natCast_one,
    Int.zero_mul,Int.one_mul] at ht <;> omega

theorem quotientBox (x h z n : Int) (hp : 0 < h) (hx : 0 ≤ x ∧ x < h)
    (hl : -n*h ≤ x-h*z) (hu : x-h*z ≤ n*h) : -n ≤ z ∧ z ≤ n := by
  rw [Int.mul_comm h z,Int.neg_mul] at hl
  rw [Int.mul_comm h z] at hu
  by_cases f : z < -n
  · have := Int.mul_lt_mul_of_pos_right f hp
    rw [Int.neg_mul] at this
    omega
  by_cases g : n < z
  · have := Int.mul_le_mul_of_nonneg_right (show n+1 ≤ z by omega) (Int.le_of_lt hp)
    rw [Int.add_mul,Int.one_mul] at this
    omega
  omega

def smallResidue (C : Chart) (D : Nat) (x : Z) :=
  (N D x).natAbs < C.K.toNat ∧ ∃ c ∈ C.centers, ∃ z, x = rest c C.H z

theorem residueMove (C : Chart) (D : Nat) (x v : Z) (hx : smallResidue C D x)
    (hv : (N D v).natAbs = 1)
    (closed : ∀ c ∈ C.centers, reduced (mul D v c) C.H ∈ C.centers) :
    smallResidue C D (mul D v x) := by
  refine ⟨by rw [normStep,Int.natAbs_mul,hv,Nat.one_mul]; exact hx.1,?_⟩
  obtain ⟨c,hc,z,rfl⟩ := hx.2
  refine ⟨_,closed c hc,add (mul D v z) (neg (quotient (mul D v c) C.H)),?_⟩
  rw [reduce_eq]
  apply Prod.ext <;> dsimp only [rest,mul,add,neg] <;> expandInt

theorem sharpWitness (e : Entry) (he : e ∈ entries) (p : Z) (hp : p ∈ (chart e.D).centers)
    (z : Z) : (chart e.D).K.toNat ≤ (N e.D (rest p (chart e.D).H z)).natAbs := by
  let C := chart e.D
  let D := e.D
  let u := unit D
  have h : obstructionCheck D C = true := List.all_eq_true.mp obstructionTable e he
  simp only [obstructionCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨_,hh,_,ht,hn,hc,bd,cap⟩,tab⟩ := h
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨_,⟨x,hx,rfl⟩,least⟩ := leastIndex
    (fun n => ∃ x, smallResidue C D x ∧ x.2.natAbs = n)
    ⟨_,_,⟨bad,p,hp,z,rfl⟩,rfl⟩
  have f := residueMove C D x u hx hn (fun c l => (tab c l).1.2.2.2.2.1)
  have g := residueMove C D x (conj D u) hx hc (fun c l => (tab c l).1.2.2.2.2.2)
  have b := boundSecond D u x ht hn (least _ ⟨_,f,rfl⟩) (least _ ⟨_,g,rfl⟩)
  have t := Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hx.1)) bd)
  obtain ⟨a,b,c,d⟩ := smallCoordinates e he x C.H C.K hh hx.1 t cap
  obtain ⟨l,pt,hp,y,rfl⟩ := hx
  obtain ⟨⟨i,j,k,m,_⟩,table⟩ := tab pt hp
  have X := quotientBox pt.1 C.H y.1 24 hh ⟨i,j⟩ (Int.le_of_lt a) (Int.le_of_lt b)
  have Y := quotientBox pt.2 C.H y.2 4 hh ⟨k,m⟩ c d
  have w := table (y.1+24).toNat (List.mem_range.mpr (by omega))
    (y.2+4).toNat (List.mem_range.mpr (by omega))
  rw [show (((y.1+24).toNat:Int)-24, ((y.2+4).toNat:Int)-4) = y from Prod.ext (by dsimp; omega) (by dsimp; omega)] at w
  exact Nat.not_lt_of_ge w l

theorem exactMinimum (e : Entry) (he : e ∈ entries) :
    let C := chart e.D
    (∀ w : Int, 0 < w → ∀ x : Z, hit C e.D w x) ∧
    C.H^2 < C.K ∧ 0 < C.H ∧
    ∃ p : Z, ∀ z : Z, C.K.toNat ≤ (N e.D (rest p C.H z)).natAbs := by
  have f : (chart e.D).H^2 < (chart e.D).K ∧ 0 < (chart e.D).H ∧
      (chart e.D).centers ≠ [] := by
    simp [entries] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine ⟨sharpCover e he,f.1,f.2.1,?_⟩
  have h := f.2.2
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨p,sharpWitness e he p hp⟩
end RealKFull
