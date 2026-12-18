import Mathlib
import Target

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

noncomputable def Alvir.leftIdeal : Ideal ℤ[X] := Ideal.span {C 2}

noncomputable def Alvir.rightIdeal : Ideal ℤ[X] := Ideal.span ({C 2, X^2} : Set ℤ[X])

theorem Alvir.two_mem_left : (C 2 : ℤ[X]) ∈ Alvir.leftIdeal :=
  Ideal.subset_span (by simp)

theorem Alvir.two_mem_right : (C 2 : ℤ[X]) ∈ Alvir.rightIdeal :=
  Ideal.subset_span (by simp)

theorem Alvir.square_mem_right : ((X : ℤ[X])^2) ∈ Alvir.rightIdeal :=
  Ideal.subset_span (by simp)

theorem Alvir.X_not_mem_right : (X : ℤ[X]) ∉ Alvir.rightIdeal := by
  intro h
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp h
  have h₁ := congrArg (fun p : ℤ[X] => p.coeff 1) hab
  have hb : (b * (X : ℤ[X])^2).coeff 1 = 0 := by
    rw [pow_two, ← mul_assoc]
    simp
  simp [hb] at h₁
  omega

theorem Alvir.square_not_mem_left : ((X : ℤ[X])^2) ∉ Alvir.leftIdeal := by
  intro h
  have hd := Ideal.mem_span_singleton.mp h
  have h₂ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 2
  norm_num [Polynomial.coeff_X_pow] at h₂

theorem Alvir.right_proper : Alvir.rightIdeal ≠ ⊤ := by
  intro h
  exact Alvir.X_not_mem_right (h ▸ Submodule.mem_top)

theorem Alvir.left_le_right : Alvir.leftIdeal ≤ Alvir.rightIdeal :=
  Ideal.span_le.mpr (by
    rintro x (rfl : x = C 2)
    exact Alvir.two_mem_right)

theorem Alvir.prime_two : Prime (C 2 : ℤ[X]) := by
  apply Polynomial.prime_C_iff.mpr
  exact Nat.prime_iff_prime_int.mp Nat.prime_two

structure Alvir.ExponentProfile where
  size : ℕ
  positive : 0 < size
  exponent : Fin size → ℕ
  factor : Fin size → ℤ[X]
  exponent_pos : ∀ i, 0 < exponent i
  factor_irr : ∀ i, Irreducible (factor i)
  factor_distinct : ∀ i j, i ≠ j → ¬ Associated (factor i) (factor j)
  product_mem : (∏ i, factor i ^ exponent i) ∈ Alvir.rightIdeal

noncomputable def Alvir.twoProfile : Alvir.ExponentProfile where
  size := 1
  positive := by decide
  exponent := fun _ => 1
  factor := fun _ => C 2
  exponent_pos := fun _ => by decide
  factor_irr := fun _ => Alvir.prime_two.irreducible
  factor_distinct := fun i j h => (h (Subsingleton.elim i j)).elim
  product_mem := by simpa using Alvir.two_mem_right

theorem Alvir.profile_cover (z : ℤ[X]) (h : z ∈ Alvir.rightIdeal) :
    ∃ P : Alvir.ExponentProfile, (∏ i, P.factor i ^ P.exponent i) ∣ z := by
  classical
  by_cases hz : z = 0
  · exact ⟨Alvir.twoProfile, hz ▸ dvd_zero _⟩
  let f := normalizedFactors z
  let S := f.toFinset
  let E := S.equivFin
  let p (i : Fin S.card) : ℤ[X] := (E.symm i).val
  let e (i : Fin S.card) : ℕ := f.count (p i)
  have hp (i : Fin S.card) : p i ∈ f :=
    Multiset.mem_toFinset.mp (E.symm i).property
  have heq : (∏ i, p i ^ e i) = f.prod := by
    rw [Finset.prod_multiset_count]
    calc
      _ = ∏ q : S, q.val ^ f.count q.val :=
        Fintype.prod_equiv E.symm _ _ (fun _ => rfl)
      _ = _ := Finset.prod_coe_sort S (fun q => q ^ f.count q)
  have ha : Associated (∏ i, p i ^ e i) z := by
    rw [heq]
    exact prod_normalizedFactors hz
  have hprodm : (∏ i, p i ^ e i) ∈ Alvir.rightIdeal := by
    obtain ⟨q,hq⟩ := ha.symm.dvd
    rw [hq]
    exact Alvir.rightIdeal.mul_mem_right q h
  have hs : 0 < S.card := by
    by_contra! hn
    have he : S.card = 0 := by omega
    have nul : IsEmpty (Fin S.card) := he.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    have hm : (1 : ℤ[X]) ∈ Alvir.rightIdeal := by simpa using hprodm
    exact Alvir.right_proper ((Ideal.eq_top_iff_one _).mpr hm)
  refine ⟨⟨S.card,hs,e,p,fun i => Multiset.count_pos.mpr (hp i),
    fun i => (prime_of_normalized_factor _ (hp i)).irreducible, ?_, hprodm⟩, ha.dvd⟩
  intro i j hne hassoc
  apply hne
  apply E.symm.injective
  apply Subtype.ext
  exact (normalize_normalized_factor _ (hp i)).symm.trans
    ((normalize_eq_normalize_iff_associated.mpr hassoc).trans
      (normalize_normalized_factor _ (hp j)))

noncomputable def Alvir.primeSeries (i : ℕ) : ℤ[X] := C (Nat.nth Nat.Prime i : ℤ)

theorem Alvir.primeSeries_irr (i : ℕ) : Irreducible (Alvir.primeSeries i) := by
  apply Prime.irreducible
  apply Polynomial.prime_C_iff.mpr
  exact Nat.prime_iff_prime_int.mp (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)

theorem Alvir.primeSeries_nonassociated {i j : ℕ} (hne : i ≠ j) :
    ¬ Associated (Alvir.primeSeries i) (Alvir.primeSeries j) := by
  intro h
  have hi := h.map (Polynomial.constantCoeff : ℤ[X] →+* ℤ)
  apply hne
  apply Nat.nth_injective Nat.infinite_setOfPred_prime
  apply Nat.dvd_antisymm
  · simpa [Alvir.primeSeries] using Int.natAbs_dvd_natAbs.mpr hi.dvd
  · simpa [Alvir.primeSeries] using Int.natAbs_dvd_natAbs.mpr hi.symm.dvd

theorem Alvir.first_prime_dvd (P : Alvir.ExponentProfile) :
    (C 2 : ℤ[X]) ∣ ∏ i : Fin P.size, Alvir.primeSeries i.val ^ P.exponent i := by
  let i : Fin P.size := ⟨0, P.positive⟩
  have h := dvd_pow_self (Alvir.primeSeries i.val) (P.exponent_pos i).ne'
  have hd := Finset.dvd_prod_of_mem (s := Finset.univ)
    (fun j : Fin P.size => Alvir.primeSeries j.val ^ P.exponent j) (Finset.mem_univ i)
  simpa [Alvir.primeSeries, i, Nat.nth_prime_zero_eq_two] using h.trans hd

theorem Alvir.left_prime : Alvir.leftIdeal.IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Alvir.prime_two

theorem Alvir.right_no_iso_of_prime {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (hI : I.IsPrime) (x : S)
    (hJ : x ∉ J) (hs : x*x ∈ J) :
    ¬ Alvir.compressedGraphIso (R ⧸ I) (S ⧸ J) := by
  let : I.IsPrime := hI
  let : IsDomain (R ⧸ I) := Ideal.Quotient.isDomain I
  have hv : ∀ v : Alvir.compressedVertices (R ⧸ I), False := by
    rintro ⟨_,a,ha,⟨b,hb,hab⟩,_⟩
    exact (mul_eq_zero.mp hab).elim ha hb
  let a := Ideal.Quotient.mk J x
  have ha : a ≠ 0 := fun he => hJ (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have haa : a*a = 0 := by
    change Ideal.Quotient.mk J x * Ideal.Quotient.mk J x = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
  let v : Alvir.compressedVertices (S ⧸ J) :=
    ⟨Alvir.annihilatorSet a, a, ha, ⟨a,ha,haa⟩, rfl⟩
  rintro ⟨f,_⟩
  exact hv (f.symm v)

universe u v w

theorem Alvir.disproof : ¬ wishpool_target_prop.{u,v,w} := by
  intro h
  let L := ULift.{u} ℤ[X]
  let R := ULift.{v} ℤ[X]
  let EL : L ≃+* ℤ[X] := ULift.ringEquiv
  let ER : R ≃+* ℤ[X] := ULift.ringEquiv
  let : IsDomain L := EL.toMulEquiv.isDomain ℤ[X]
  let : IsDomain R := ER.toMulEquiv.isDomain ℤ[X]
  let : UniqueFactorizationMonoid L := EL.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let : UniqueFactorizationMonoid R := ER.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let I := EL.idealComapOrderIso Alvir.leftIdeal
  let J := ER.idealComapOrderIso Alvir.rightIdeal
  have hI_mem (x : L) : x ∈ I ↔ EL x ∈ Alvir.leftIdeal := Iff.rfl
  have hJ_mem (x : R) : x ∈ J ↔ ER x ∈ Alvir.rightIdeal := Iff.rfl
  have hI₂ : EL.symm (C 2) ∈ I := (hI_mem _).mpr (by simpa using Alvir.two_mem_left)
  have hJ₂ : ER.symm (C 2) ∈ J := (hJ_mem _).mpr (by simpa using Alvir.two_mem_right)
  have hI_ne_bot : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hI₂
    have hh := congrArg EL hI₂
    simp at hh
  have hJ_ne_bot : J ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hJ₂
    have hh := congrArg ER hJ₂
    simp at hh
  have hLeftProper := Alvir.left_prime.ne_top
  have hI_ne_top : I ≠ ⊤ := by
    intro he
    apply hLeftProper
    apply EL.idealComapOrderIso.injective
    rw [OrderIso.map_top]
    exact he
  have hJ_ne_top : J ≠ ⊤ := by
    intro he
    apply Alvir.right_proper
    apply ER.idealComapOrderIso.injective
    rw [OrderIso.map_top]
    exact he
  have hI_max : ¬ I.IsMaximal := by
    intro he
    let other := EL.idealComapOrderIso Alvir.rightIdeal
    have hOther : other ≠ ⊤ := by
      intro hn
      apply Alvir.right_proper
      apply EL.idealComapOrderIso.injective
      rw [OrderIso.map_top]
      exact hn
    have hle : I ≤ other := EL.idealComapOrderIso.monotone Alvir.left_le_right
    have hEq := EL.idealComapOrderIso.injective (he.eq_of_le hOther hle)
    exact Alvir.square_not_mem_left (hEq.symm ▸ Alvir.square_mem_right)
  have hX : ER.symm X ∉ J := fun hmem =>
    Alvir.X_not_mem_right (by simpa using (hJ_mem _).mp hmem)
  have hSq : ER.symm X * ER.symm X ∈ J := (hJ_mem _).mpr (by
    simpa [pow_two] using Alvir.square_mem_right)
  have hJ_max : ¬ J.IsMaximal := by
    intro he
    exact (he.isPrime.mem_or_mem hSq).elim hX hX
  have hI_prime : I.IsPrime := by
    refine ⟨hI_ne_top, ?_⟩
    intro a b hab
    have hd : EL a * EL b ∈ Alvir.leftIdeal := by
      simpa using (hI_mem _).mp hab
    exact (Alvir.left_prime.mem_or_mem hd).imp (hI_mem _).mpr (hI_mem _).mpr
  let Λ := ULift.{w} Alvir.ExponentProfile
  let size (P : Λ) := P.down.size
  let s (P : Λ) (i : Fin (size P)) := P.down.exponent i
  let p (P : Λ) (i : Fin (size P)) := EL.symm (Alvir.primeSeries i.val)
  let q (P : Λ) (i : Fin (size P)) := ER.symm (P.down.factor i)
  have hp : Alvir.irreducibleFactorizations p := by
    constructor
    · intro P i
      exact (MulEquiv.irreducible_iff EL.symm).mpr (Alvir.primeSeries_irr i.val)
    · intro P i j hne hassoc
      apply Alvir.primeSeries_nonassociated (fun he => hne (Fin.ext he))
      simpa [p] using hassoc.map EL
  have hq : Alvir.irreducibleFactorizations q := by
    constructor
    · intro P i
      exact (MulEquiv.irreducible_iff ER.symm).mpr (P.down.factor_irr i)
    · intro P i j hne hassoc
      apply P.down.factor_distinct i j hne
      simpa [q] using hassoc.map ER
  have hprodL (P : Λ) :
      EL (∏ i, p P i ^ s P i) = ∏ i, Alvir.primeSeries i.val ^ P.down.exponent i := by
    simp [p,s,size]
  have hprodR (P : Λ) :
      ER (∏ i, q P i ^ s P i) = ∏ i, P.down.factor i ^ P.down.exponent i := by
    simp [q,s,size]
  have hcoverL : Alvir.principalCover I (fun P => ∏ i, p P i ^ s P i) := by
    intro z
    rw [hI_mem, Alvir.leftIdeal, Ideal.mem_span_singleton]
    constructor
    · intro hz
      let P : Λ := ULift.up Alvir.twoProfile
      refine ⟨P,?_⟩
      have hP : EL (∏ i, p P i ^ s P i) = C 2 := by
        rw [hprodL]
        change (∏ i : Fin 1, Alvir.primeSeries i.val ^ (1 : ℕ)) = C 2
        rw [Fin.prod_univ_one]
        simp [Alvir.primeSeries, Nat.nth_prime_zero_eq_two]
      rw [← hP] at hz
      simpa using map_dvd EL.symm hz
    · rintro ⟨P,hP⟩
      have hmap := map_dvd EL hP
      rw [hprodL P] at hmap
      exact (Alvir.first_prime_dvd P.down).trans hmap
  have hcoverR : Alvir.principalCover J (fun P => ∏ i, q P i ^ s P i) := by
    intro z
    rw [hJ_mem]
    constructor
    · intro hz
      obtain ⟨P,hP⟩ := Alvir.profile_cover (ER z) hz
      refine ⟨ULift.up P,?_⟩
      rw [← hprodR (ULift.up P : Λ)] at hP
      simpa using map_dvd ER.symm hP
    · rintro ⟨P,hP⟩
      have hmap := map_dvd ER hP
      rw [hprodR P] at hmap
      obtain ⟨y,hy⟩ := hmap
      rw [hy]
      exact Alvir.rightIdeal.mul_mem_right y P.down.product_mem
  exact Alvir.right_no_iso_of_prime I J hI_prime (ER.symm X) hX hSq
    (h L R I J hI_ne_bot hJ_ne_bot hI_ne_top hJ_ne_top hI_max hJ_max
      Λ size s p q (fun P => P.down.exponent_pos) hp hq hcoverL hcoverR)

theorem wishpool_disproof : ¬ wishpool_target_prop := Alvir.disproof
