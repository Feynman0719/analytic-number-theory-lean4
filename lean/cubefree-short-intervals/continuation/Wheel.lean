import Middle
namespace Cubefree
open Finset

def survivors (ds : List ℕ) (Y : ℕ) : Finset ℕ :=
  (Ioc 0 Y).filter fun n => ds.all fun d => decide (¬d ∣ n)

def phiCount : List ℕ → ℕ → ℕ
  | [], y => y
  | d :: ds, y => phiCount ds y - phiCount ds (y/d)

theorem survivor_spec {ds : List ℕ} {Y n : ℕ} :
    n ∈ survivors ds Y ↔ 0<n ∧ n≤Y ∧ ∀ d∈ds, ¬d ∣ n := by
  simp only [survivors, mem_filter, mem_Ioc, List.all_eq_true, decide_eq_true_eq]
  tauto

theorem phi_correct (ds : List ℕ) (Y : ℕ) (hp : ∀ p ∈ ds, Nat.Prime p) (hn : ds.Nodup) :
    (survivors ds Y).card = phiCount ds Y := by
  induction ds generalizing Y with
  | nil => simp [survivors,phiCount]
  | cons d ds ih =>
    have hd := hp d (.head ds)
    have hp' : ∀ p∈ds, Nat.Prime p := fun p h => hp p (.tail d h)
    have hn' := List.nodup_cons.mp hn
    let A := survivors ds Y
    let D := A.filter (fun n => d ∣ n)
    have heq : survivors (d::ds) Y = A \ D := by
      ext n
      simp only [A,D,mem_sdiff,mem_filter,survivor_spec,List.forall_mem_cons]
      tauto
    have him : D = (survivors ds (Y/d)).image (fun n => n*d) := by
      ext n
      constructor
      · intro h
        obtain ⟨ha,hdiv⟩ := mem_filter.mp h
        obtain ⟨hp0,hu,ha⟩ := survivor_spec.mp ha
        obtain ⟨k,rfl⟩ := hdiv
        apply mem_image.mpr
        refine ⟨k,survivor_spec.mpr ⟨?_,(Nat.le_div_iff_mul_le hd.pos).2 (by simpa [Nat.mul_comm] using hu),?_⟩,Nat.mul_comm _ _⟩
        · by_contra! hz
          simp [Nat.eq_zero_of_le_zero hz] at hp0
        · intro p hpd hpk
          exact ha p hpd (dvd_mul_of_dvd_right hpk d)
      · intro h
        obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        obtain ⟨hk0,hku,hks⟩ := survivor_spec.mp hk
        refine mem_filter.mpr ⟨survivor_spec.mpr ⟨Nat.mul_pos hk0 hd.pos,(Nat.le_div_iff_mul_le hd.pos).mp hku,?_⟩,dvd_mul_left d k⟩
        intro p hpd hpk
        rcases (hp' p hpd).dvd_mul.mp hpk with h|h
        · exact hks p hpd h
        · have eq := (Nat.dvd_prime hd).mp h
          rcases eq with e|e
          · exact (hp' p hpd).ne_one e
          · exact hn'.1 (e ▸ hpd)
    have hdc : D.card = (survivors ds (Y/d)).card := by
      rw [him,card_image_of_injective]
      exact fun a b h => Nat.eq_of_mul_eq_mul_right hd.pos h
    rw [heq,card_sdiff_of_subset (filter_subset _ _),hdc]
    change (survivors ds Y).card - _ = _
    rw [ih Y hp' hn'.2, ih (Y/d) hp' hn'.2]
    rfl
end Cubefree
