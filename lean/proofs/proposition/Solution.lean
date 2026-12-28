import Target

abbrev Dsc.C (Y : Type) [SemilatticeInf Y] :=
  {r : Y → Y → Prop // barberRuskucIsDiagonal r ∧ Equivalence r}

abbrev Dsc.D (Y : Type) [SemilatticeInf Y] :=
  {r : Y → Y → Prop // barberRuskucIsDiagonal r}

def Dsc.pair {Y : Type} [SemilatticeInf Y] (p : Dsc.C Y × Dsc.C Y) : Dsc.D Y :=
  ⟨fun x y => p.1.val x (x ⊓ y) ∧ p.2.val y (x ⊓ y), by
    constructor
    · intro x
      rw [inf_idem]
      exact ⟨p.1.property.1.1 x,p.2.property.1.1 x⟩
    intro x y u v h k
    rw [inf_inf_inf_comm x u y v]
    exact ⟨p.1.property.1.2 _ _ _ _ h.1 k.1,p.2.property.1.2 _ _ _ _ h.2 k.2⟩⟩

theorem Dsc.recover {Y : Type} [SemilatticeInf Y] (r s : Dsc.C Y) (x y : Y) :
    r.val x y ↔ (Dsc.pair (r,s)).val x (x ⊓ y) ∧ (Dsc.pair (r,s)).val y (x ⊓ y) := by
  have a : x ⊓ (x ⊓ y) = x ⊓ y := inf_eq_right.mpr inf_le_left
  have b : y ⊓ (x ⊓ y) = x ⊓ y := inf_eq_right.mpr inf_le_right
  simp only [Dsc.pair,a,b,s.property.1.1,and_true]
  constructor
  · intro h
    have l := r.property.1.2 x x x y (r.property.1.1 x) h
    have k := r.property.1.2 y x y y (r.property.2.symm h) (r.property.1.1 y)
    rw [inf_idem] at l k
    exact ⟨l,k⟩
  rintro ⟨h,k⟩
  exact r.property.2.trans h (r.property.2.symm k)

theorem Dsc.flip {Y : Type} [SemilatticeInf Y] (r s : Dsc.C Y) (x y : Y) :
    (Dsc.pair (s,r)).val x y ↔ (Dsc.pair (r,s)).val y x := by
  simp only [Dsc.pair,inf_comm y x,and_comm]

theorem Dsc.inject {Y : Type} [SemilatticeInf Y] : Function.Injective (@Dsc.pair Y _) := by
  rintro ⟨r,s⟩ ⟨a,b⟩ h
  apply Prod.ext
  · apply Subtype.ext
    funext x y
    exact propext (by rw [Dsc.recover r s,Dsc.recover a b,h])
  apply Subtype.ext
  funext x y
  exact propext (by rw [Dsc.recover s r,Dsc.recover b a,Dsc.flip r s,Dsc.flip r s,
    Dsc.flip a b,Dsc.flip a b,h])

def Dsc.kernel {Y : Type} [SemilatticeInf Y] (z : Y) : Dsc.C Y :=
  ⟨fun x y => x ⊓ z = y ⊓ z, by
    refine ⟨⟨fun _ => rfl,?_⟩,⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩⟩
    intro x y u v h k
    have e (a b : Y) : (a ⊓ b) ⊓ z = (a ⊓ z) ⊓ (b ⊓ z) := by
      rw [inf_inf_inf_comm a z b z,inf_idem]
    rw [e,e,h,k]⟩

theorem Dsc.separate {Y : Type} [SemilatticeInf Y] {x y : Y}
    (h : Dsc.kernel x = Dsc.kernel y) : x ≤ y := by
  have a : (Dsc.kernel x).val x (x ⊓ y) := by
    rw [h]
    exact (inf_eq_left.mpr inf_le_right).symm
  change x ⊓ x = (x ⊓ y) ⊓ x at a
  rw [inf_idem,inf_eq_left.mpr inf_le_left] at a
  exact inf_eq_left.mp a.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro Y _ _ _ hn
  have inj : Function.Injective (@Dsc.kernel Y _) :=
    fun _ _ h => le_antisymm (Dsc.separate h) (Dsc.separate h.symm)
  have hc := Nat.card_le_card_of_injective _ inj
  have hd := Nat.card_le_card_of_injective _ (@Dsc.inject Y _)
  rw [Nat.card_prod] at hd
  have h : 1/ε < (Nat.card (Dsc.C Y):ℚ) :=
    hN.trans_le (by exact_mod_cast hn.trans hc)
  have hp := (div_lt_iff₀ he).mp h
  have hpos : (0:ℚ) < Nat.card (Dsc.C Y) := (by positivity : (0:ℚ) < 1/ε).trans h
  have hsq : (Nat.card (Dsc.C Y):ℚ) * Nat.card (Dsc.C Y) ≤ Nat.card (Dsc.D Y) := by exact_mod_cast hd
  change (Nat.card (Dsc.C Y):ℚ) / Nat.card (Dsc.D Y) < ε
  apply (div_lt_iff₀ ((mul_pos hpos hpos).trans_le hsq)).mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hsq he.le)
  nlinarith [mul_lt_mul_of_pos_left hp hpos]
