import Target

-- The 30-vertex construction is due to IRSI, A finite counterexample for
-- flag layered families, 2026-11-08. We use zero-based coordinates.
-- Rows AB, AC, AD, BC, BD, CD encode the six unordered class pairs.
def Lf.left : Fin 6 → ℕ := ![0,0,0,1,1,2]
def Lf.right : Fin 6 → ℕ := ![1,2,3,2,3,3]
def Lf.base : Fin 6 → ℕ := ![0,6,12,12,6,18]

theorem Lf.order : ∀ p, Lf.left p < Lf.right p ∧ Lf.right p < 4 := by decide

theorem Lf.unique : ∀ p q, Lf.left p = Lf.left q → Lf.right p = Lf.right q → p = q := by
  decide

def Lf.core (c : ℕ) (i : Fin 6) : Fin 30 :=
  ⟨6*(c%4)+i.val, by omega⟩
def Lf.tag (p : Fin 6) : Fin 30 := ⟨24+p.val,by omega⟩

theorem Lf.coreEq {a b : ℕ} (ha : a < 4) (hb : b < 4) {i j : Fin 6} :
    Lf.core a i = Lf.core b j ↔ a = b ∧ i = j := by
  simp only [Lf.core,Fin.mk.injEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  omega

theorem Lf.tagNe (p : Fin 6) (c : ℕ) (i : Fin 6) : Lf.tag p ≠ Lf.core c i := by
  simp only [Lf.tag,Lf.core,ne_eq,Fin.mk.injEq]
  omega

theorem Lf.tagEq (p q : Fin 6) : Lf.tag p = Lf.tag q ↔ p = q := by
  simp [Lf.tag,Fin.ext_iff]

def Lf.tri (p i j : Fin 6) :=
  ({Lf.tag p, Lf.core (Lf.left p) i, Lf.core (Lf.right p) j} : Finset (Fin 30))

def Lf.time (p i j : Fin 6) := Lf.base p + i.val + j.val

def Lf.layers (t : Fin 29) : Finset (Finset (Fin 30)) :=
  Finset.univ.filter fun S => ∃ p i j, S = Lf.tri p i j ∧ t.val = Lf.time p i j

theorem Lf.mem {S : Finset (Fin 30)} {t : Fin 29} :
    S ∈ Lf.layers t ↔ ∃ p i j, S = Lf.tri p i j ∧ t.val = Lf.time p i j := by
  simp [Lf.layers]

theorem Lf.card (p i j : Fin 6) : (Lf.tri p i j).card = 3 := by
  obtain ⟨h,h'⟩ := Lf.order p
  have hn := (Lf.coreEq (h.trans h') h' (i:=i) (j:=j)).not.mpr (by omega)
  simp [Lf.tri,Lf.tagNe,hn]

theorem Lf.tagMem (p q i j : Fin 6) : Lf.tag p ∈ Lf.tri q i j ↔ p = q := by
  simp [Lf.tri,Lf.tagNe,Lf.tagEq]

theorem Lf.coreMem {c : ℕ} (hc : c < 4) (u p i j : Fin 6) :
    Lf.core c u ∈ Lf.tri p i j ↔
      (c = Lf.left p ∧ u = i) ∨ (c = Lf.right p ∧ u = j) := by
  obtain ⟨h,h'⟩ := Lf.order p
  simp only [Lf.tri,Finset.mem_insert,Finset.mem_singleton,
    Lf.coreEq hc (h.trans h'),Lf.coreEq hc h',(Lf.tagNe p c u).symm,false_or]

theorem Lf.noRepeat {t s : Fin 29} {S : Finset (Fin 30)}
    (ht : S ∈ Lf.layers t) (hs : S ∈ Lf.layers s) : t = s := by
  obtain ⟨p,i,j,rfl,htime⟩ := Lf.mem.mp ht
  obtain ⟨q,a,b,he,stime⟩ := Lf.mem.mp hs
  have eq : p = q := by
    rw [← Lf.tagMem p q a b,← he,Lf.tagMem]
  subst q
  obtain ⟨h,h'⟩ := Lf.order p
  have hm : Lf.core (Lf.left p) i ∈ Lf.tri p a b := by rw [← he]; simp [Lf.tri]
  have hn : Lf.core (Lf.right p) j ∈ Lf.tri p a b := by rw [← he]; simp [Lf.tri]
  rw [Lf.coreMem (h.trans h')] at hm
  rw [Lf.coreMem h'] at hn
  unfold Lf.time at htime stime
  omega

theorem Lf.cover (t : Fin 29) : (Lf.layers t).Nonempty := by
  have h : ∃ p : Fin 6, Lf.base p ≤ t.val ∧ t.val ≤ Lf.base p + 10 := by
    by_cases h : t.val < 6
    · exact ⟨0,by change 0 ≤ _ ∧ _ ≤ 0 + 10; omega⟩
    by_cases h' : t.val < 12
    · exact ⟨1,by change 6 ≤ _ ∧ _ ≤ 6 + 10; omega⟩
    by_cases h'' : t.val < 18
    · exact ⟨2,by change 12 ≤ _ ∧ _ ≤ 12 + 10; omega⟩
    exact ⟨5,by change 18 ≤ _ ∧ _ ≤ 18 + 10; omega⟩
  obtain ⟨p,hp,hq⟩ := h
  let i : Fin 6 := ⟨min (t.val - Lf.base p) 5,by omega⟩
  let j : Fin 6 := ⟨t.val - Lf.base p - 5,by omega⟩
  refine ⟨Lf.tri p i j,Lf.mem.mpr ⟨p,i,j,rfl,?_⟩⟩
  simp only [Lf.time,i,j]
  omega

theorem Lf.sameRow (p i j a b : Fin 6) (t : Fin 29)
    (lo : Lf.time p i j ≤ t.val) (hi : t.val ≤ Lf.time p a b) :
    ∃ F ∈ Lf.layers t, ∀ x ∈ Lf.tri p i j, x ∈ Lf.tri p a b → x ∈ F := by
  unfold Lf.time at lo hi
  have pair : ∃ u v : Fin 6, t.val = Lf.time p u v ∧ (i = a → i = u) ∧ (j = b → j = v) := by
    by_cases h : i = a
    · subst a
      refine ⟨i,⟨t.val - Lf.base p - i.val,by omega⟩,?_,fun _ => rfl,?_⟩
      · simp only [Lf.time]; omega
      · intro h'
        subst b
        apply Fin.ext
        dsimp
        omega
    by_cases h' : j = b
    · subst b
      refine ⟨⟨t.val - Lf.base p - j.val,by omega⟩,j,?_,fun he => (h he).elim,fun _ => rfl⟩
      simp only [Lf.time]
      omega
    exact ⟨⟨min (t.val - Lf.base p) 5,by omega⟩,⟨t.val - Lf.base p - 5,by omega⟩,
      by unfold Lf.time; dsimp; omega⟩
  obtain ⟨u,v,te,hu,hv⟩ := pair
  refine ⟨Lf.tri p u v,Lf.mem.mpr ⟨p,u,v,rfl,te⟩,?_⟩
  obtain ⟨hl,hr⟩ := Lf.order p
  intro x hx hx'
  simp only [Lf.tri,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact (Lf.tagMem ..).mpr rfl
  · rw [Lf.coreMem (hl.trans hr)] at hx' ⊢
    exact Or.inl ⟨rfl,hu (by omega)⟩
  · rw [Lf.coreMem hr] at hx' ⊢
    exact Or.inr ⟨rfl,hv (by omega)⟩

def Lf.start (c : ℕ) : ℕ := if c < 2 then 0 else 6

theorem Lf.band : ∀ p, ∀ c : Fin 4, c.val = Lf.left p ∨ c.val = Lf.right p →
    Lf.start c.val ≤ Lf.base p ∧ Lf.base p ≤ Lf.start c.val + 12 := by decide

theorem Lf.block : ∀ c : Fin 4, ∀ z : Fin 3, ∃ p, (c.val = Lf.left p ∨ c.val = Lf.right p) ∧
    Lf.base p = Lf.start c.val + 6*z.val := by decide

theorem Lf.coreBand {c : ℕ} (hc : c < 4) (x p i j : Fin 6)
    (h : Lf.core c x ∈ Lf.tri p i j) :
    Lf.start c + x.val ≤ Lf.time p i j ∧ Lf.time p i j ≤ Lf.start c + x.val + 17 := by
  rw [Lf.coreMem hc] at h
  have hv := Lf.band p ⟨c,hc⟩ (by dsimp; omega)
  dsimp at hv
  unfold Lf.time
  omega

theorem Lf.coreAt {c : ℕ} (hc : c < 4) (x : Fin 6) (t : Fin 29)
    (lo : Lf.start c + x.val ≤ t.val) (hi : t.val ≤ Lf.start c + x.val + 17) :
    ∃ F ∈ Lf.layers t, Lf.core c x ∈ F := by
  let d := t.val - (Lf.start c + x.val)
  obtain ⟨p,hp,hb⟩ := Lf.block ⟨c,hc⟩ ⟨d/6,by unfold d; omega⟩
  dsimp at hp hb
  let y : Fin 6 := ⟨d%6,by omega⟩
  rcases hp with h|h
  · refine ⟨Lf.tri p x y,Lf.mem.mpr ⟨p,x,y,rfl,?_⟩,(Lf.coreMem hc ..).mpr (.inl ⟨h,rfl⟩)⟩
    simp only [Lf.time,y]
    unfold d at *
    omega
  · refine ⟨Lf.tri p y x,Lf.mem.mpr ⟨p,y,x,rfl,?_⟩,(Lf.coreMem hc ..).mpr (.inr ⟨h,rfl⟩)⟩
    simp only [Lf.time,y]
    unfold d at *
    omega

theorem Lf.commonCore {p q i j a b : Fin 6} (hne : p ≠ q) {x : Fin 30}
    (h : x ∈ Lf.tri p i j) (h' : x ∈ Lf.tri q a b) :
    x = Lf.core (Lf.left p) i ∨ x = Lf.core (Lf.right p) j := by
  simp only [Lf.tri,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|h
  · exact False.elim (hne ((Lf.tagMem ..).mp h'))
  · exact h

theorem Lf.interval (S : Finset (Fin 30)) (s t u : Fin 29)
    (hn : S.Nonempty) (hst : s ≤ t) (htu : t ≤ u)
    (hs : ∃ F ∈ Lf.layers s, S ⊆ F) (hu : ∃ F ∈ Lf.layers u, S ⊆ F) :
    ∃ F ∈ Lf.layers t, S ⊆ F := by
  obtain ⟨F,hF,hS⟩ := hs
  obtain ⟨G,hG,hT⟩ := hu
  obtain ⟨p,i,j,rfl,he⟩ := Lf.mem.mp hF
  obtain ⟨q,a,b,rfl,he'⟩ := Lf.mem.mp hG
  by_cases heq : p = q
  · subst q
    obtain ⟨H,hm,hh⟩ := Lf.sameRow p i j a b t (by omega) (by omega)
    exact ⟨H,hm,fun x hx => hh x (hS hx) (hT hx)⟩
  obtain ⟨hl,hr⟩ := Lf.order p
  have gap : ¬ (Lf.core (Lf.left p) i ∈ Lf.tri q a b ∧
                Lf.core (Lf.right p) j ∈ Lf.tri q a b) := by
    rw [Lf.coreMem (hl.trans hr),Lf.coreMem hr]
    have := Lf.order q
    intro h
    exact heq (Lf.unique p q (by omega) (by omega))
  obtain ⟨x,hx⟩ := hn
  have single : ∀ y ∈ S, y = x := by
    intro y hy
    rcases Lf.commonCore heq (hS hx) (hT hx) with hx'|hx' <;>
      rcases Lf.commonCore heq (hS hy) (hT hy) with hy'|hy'
    · exact hy'.trans hx'.symm
    · exact False.elim (gap ⟨hx' ▸ hT hx,hy' ▸ hT hy⟩)
    · exact False.elim (gap ⟨hy' ▸ hT hy,hx' ▸ hT hx⟩)
    · exact hy'.trans hx'.symm
  obtain ⟨c,v,hc,hv⟩ : ∃ c v, c < 4 ∧ x = Lf.core c v := by
    rcases Lf.commonCore heq (hS hx) (hT hx) with h|h
    · exact ⟨_,_,hl.trans hr,h⟩
    · exact ⟨_,_,hr,h⟩
  subst x
  have bs := Lf.coreBand hc v p i j (hS hx)
  have bu := Lf.coreBand hc v q a b (hT hx)
  obtain ⟨H,hH,hv⟩ := Lf.coreAt hc v t (by omega) (by omega)
  exact ⟨H,hH,fun y hy => (single y hy).symm ▸ hv⟩

def Lf.shared (x y : Fin 30) : Prop :=
  ∃ t F, F ∈ Lf.layers t ∧ x ∈ F ∧ y ∈ F

theorem Lf.sameClass {c : ℕ} (hc : c < 4) {u v : Fin 6}
    (h : Lf.shared (Lf.core c u) (Lf.core c v)) : u = v := by
  obtain ⟨t,F,hF,hu,hv⟩ := h
  obtain ⟨p,i,j,rfl,_⟩ := Lf.mem.mp hF
  rw [Lf.coreMem hc] at hu hv
  have := Lf.order p
  omega

theorem Lf.flag (t : Fin 29) (F : Finset (Fin 30)) (hF : F ∈ Lf.layers t) :
    ¬ ∃ C : Finset (Fin 30), F ⊆ C ∧ C.card = 4 ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → Lf.shared u v) := by
  obtain ⟨p,i,j,rfl,_⟩ := Lf.mem.mp hF
  rintro ⟨C,hsub,hcard,hadj⟩
  obtain ⟨hl,hr⟩ := Lf.order p
  have hevery (x) (hx : x ∈ C) : x ∈ Lf.tri p i j := by
    by_contra hn
    have h (y) (hy : y ∈ Lf.tri p i j) : Lf.shared x y :=
      hadj x hx y (hsub hy) (fun e => hn (e.symm ▸ hy))
    obtain ⟨s,G,hG,hx',hp⟩ := h (Lf.tag p) (by simp [Lf.tri])
    obtain ⟨q,a,b,rfl,_⟩ := Lf.mem.mp hG
    rw [Lf.tagMem] at hp
    subst q
    simp only [Lf.tri,Finset.mem_insert,Finset.mem_singleton] at hx'
    rcases hx' with rfl|rfl|rfl
    · exact hn (by simp [Lf.tri])
    · have he := Lf.sameClass (hl.trans hr) (h (Lf.core (Lf.left p) i) (by simp [Lf.tri]))
      exact hn (by simp [he,Lf.tri])
    · have he := Lf.sameClass hr (h (Lf.core (Lf.right p) j) (by simp [Lf.tri]))
      exact hn (by simp [he,Lf.tri])
  have hle := Finset.card_le_card (show C ⊆ Lf.tri p i j from fun _ hx => hevery _ hx)
  rw [hcard,Lf.card] at hle
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have size : ∀ t F, F ∈ Lf.layers t → F.card = 3 := by
    intro t F hF
    obtain ⟨p,i,j,rfl,_⟩ := Lf.mem.mp hF
    exact Lf.card p i j
  have bound := h 30 3 28 Lf.layers (by decide) (by decide) Lf.cover size
    (fun _ _ _ h₁ h₂ => Lf.noRepeat h₁ h₂) Lf.interval Lf.flag
  exact (by decide : ¬ (28 + 1 ≤ 30 - 3 + 1)) bound
