import RealKFull.Transition
namespace RealKFull
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem leastIndex (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j,l,p⟩ := h
      exact ih j l p
    exact ⟨k,hk,fun j p => Nat.le_of_not_gt fun l => h ⟨j,l,p⟩⟩

theorem doubled (D : Nat) (u x : Z) :
    tr D u * (mul D u x).2 =
    (mul D u (mul D u x)).2 + N D u*x.2 := by
  dsimp only [mul,tr,N,binaryNorm]; expandInt

theorem noOrbit (D : Nat) (u : Z) (P : Z → Prop) (bound : Nat)
    (ht : 3 ≤ tr D u) (hn : N D u = 1 ∨ N D u = -1) (hu : 0 < u.2)
    (h : ∃ x, P x)
    (step : ∀ x, P x → P (mul D u x) ∧ x ≠ (0,0) ∧ x.2.natAbs ≤ bound) : False := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_,⟨z,hz,rfl⟩,lo⟩ := leastIndex (fun n => ∃ z, P z ∧ z.2.natAbs = n)
    ⟨_,x,hx,rfl⟩
  have grow (v : Z) (hv : P v) (hle : v.2.natAbs ≤ (mul D u v).2.natAbs) :
      (mul D u v).2.natAbs < (mul D u (mul D u v)).2.natAbs := by
    have H := Int.natAbs_add_le (mul D u (mul D u v)).2 (N D u*v.2)
    have h1 : (N D u).natAbs = 1 := by omega
    rw [← doubled,Int.natAbs_mul,Int.natAbs_mul,h1,Nat.one_mul] at H
    have f := Nat.mul_le_mul_right (mul D u v).2.natAbs (show 3 ≤ (tr D u).natAbs by omega)
    have nz := (step v hv).2.1
    have pos : 0 < (mul D u v).2.natAbs := by
      by_cases h0 : v.2 = 0
      · have : v.1 ≠ 0 := fun l => nz (Prod.ext l h0)
        apply Nat.pos_of_ne_zero
        rw [Int.natAbs_ne_zero]
        simpa [mul,h0] using Int.mul_ne_zero (Int.ne_of_gt hu) this
      omega
    omega
  have base := lo _ ⟨_,(step z hz).1,rfl⟩
  have big (i : Nat) : ∃ v, P v ∧ v.2.natAbs ≤ (mul D u v).2.natAbs ∧
      i ≤ (mul D u v).2.natAbs := by
    induction i with
    | zero => exact ⟨z,hz,base,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨v,hv,l,a⟩ := ih
      have g := grow v hv l
      exact ⟨_,(step v hv).1, Nat.le_of_lt g, Nat.lt_of_le_of_lt a g⟩
  obtain ⟨v,hv,_,g⟩ := big (bound+1)
  have := (step _ (step v hv).1).2.2
  omega

theorem centerHit (D : Nat) (C : Chart) (w : Int) (x : Z) (B : Cell)
    (hn : (N D (rest B.pt C.H (B.i,B.j))).natAbs = C.K.toNat) (hk : 0 < C.K)
    (hz : offset C.H w x B.pt = (0,0)) : hit C D w x := by
  let z := (B.i,B.j)
  have H (u : Z) (a : Int) : N D (a*u.1,a*u.2) = N D u*a^2 := by
    dsimp only [N,binaryNorm]; expandInt
  have scale : (C.H*(rest x w z).1,C.H*(rest x w z).2) =
      (w*(rest B.pt C.H z).1,w*(rest B.pt C.H z).2) := by
    simp only [offset,Prod.mk.injEq] at hz
    simp only [rest,Prod.mk.injEq]
    expandInt
  have s := congrArg (N D) scale
  rw [H,H] at s
  refine ⟨z,?_⟩
  unfold close
  rw [s]
  have gg : N D (rest B.pt C.H z) = C.K ∨ N D (rest B.pt C.H z) = -C.K := by
    dsimp [z]; omega
  have l := Int.mul_nonneg (Int.le_of_lt hk) (Int.sq_nonneg w)
  rcases gg with g|g
  · rw [g]; omega
  · rw [g,Int.neg_mul]; omega

def reduced (x : Z) (w : Int) := (x.1%w,x.2%w)
def quotient (x : Z) (w : Int) := (x.1/w,x.2/w)
theorem reduce_eq (x : Z) (w : Int) :
    reduced x w = rest x w (quotient x w) := by
  have := Int.mul_ediv_add_emod x.1 w
  have := Int.mul_ediv_add_emod x.2 w
  simp only [reduced,rest,quotient,Prod.mk.injEq]
  omega

def state (C : Chart) (D : Nat) (w : Int) (r : Nat) (v : Z) :=
  ∃ x : Z, ∃ B ∈ C.boxes, B.rank = r ∧ 0 ≤ x.2 ∧ x.2 < w ∧ loc C w x B ∧
    ¬hit C D w x ∧ v = offset C.H w x B.pt

theorem startState (e : Entry) (he : e ∈ entries) (w : Int) (hw : 0 < w)
    (x : Z) (h : ¬hit (chart e.D) e.D w x) :
    ∃ r v, state (chart e.D) e.D w r v := by
  have bad : ¬hit (chart e.D) e.D w (reduced x w) := by
    rw [reduce_eq]
    rintro ⟨t,ht⟩
    have sub : rest (rest x w (quotient x w)) w t = rest x w (add (quotient x w) t) := by
      apply Prod.ext <;> dsimp only [rest,add] <;> expandInt
    rw [sub] at ht
    exact h ⟨_,ht⟩
  have b (a : Int) : 0 ≤ a%w ∧ a%w < w := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hw⟩
  obtain ⟨B,hB,l⟩ := locate e he _ _ _ hw (b x.1) (b x.2) bad
  exact ⟨_,_,reduced x w,B,hB,rfl,(b x.2).1,(b x.2).2,l,bad,rfl⟩

/-- Uniform sharp upper bound, including the exceptional residue classes. -/
theorem sharpCover (e : Entry) (he : e ∈ entries) (w : Int) (hw : 0 < w) (x : Z) :
    hit (chart e.D) e.D w x := by
  let C := chart e.D
  let D := e.D
  let u := unit D
  have st : structural D C = true := List.all_eq_true.mp transitions e he
  have facts := st
  simp only [structural,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at facts
  obtain ⟨⟨_,hp,_,hu,ht,hn⟩,tab⟩ := facts
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,h,low⟩ := leastIndex (fun r => ∃ v, state C D w r v) (startState e he w hw x bad)
  apply noOrbit D u (state C D w r) (C.H*w).toNat ht hn hu h
  rintro v ⟨a,A,hA,hr,l,j,la,ba,rfl⟩
  obtain ⟨⟨L,R,na,k⟩,_⟩ := tab A hA
  refine ⟨?_,fun hz => ba (centerHit _ _ _ _ _ na k hz),?_⟩
  · let m := mul D u a
    have bm : ¬hit C D w (reduced m w) := by
      rw [reduce_eq]
      exact fun g => ba (moveHit e he C w _ _ g)
    have b (t : Int) : 0 ≤ t%w ∧ t%w < w := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hw⟩
    obtain ⟨B,hB,lb⟩ := locate e he _ _ _ hw (b m.1) (b m.2) bm
    have hs : state C D w B.rank (offset C.H w (reduced m w) B.pt) :=
      ⟨_,B,hB,rfl,(b m.2).1,(b m.2).2,lb,bm,rfl⟩
    have ge := low _ ⟨_,hs⟩
    have lb' : loc C w (reduced m w) B := lb
    rw [reduce_eq] at lb' hs
    rcases nextRank D C A B a (quotient m w) w hw st hA hB la lb' with lt | ⟨eq,f⟩
    · omega
    rw [eq,hr,← f,offsetStep] at hs
    exact hs
  · have := Int.mul_nonneg (Int.le_of_lt hp) l
    have := Int.mul_lt_mul_of_pos_left j hp
    have := Int.mul_nonneg (Int.le_of_lt hw) L
    have g := Int.mul_le_mul_of_nonneg_left R (Int.le_of_lt hw)
    rw [Int.mul_comm w C.H] at g
    simp only [offset,Cell.pt]
    omega
end RealKFull
