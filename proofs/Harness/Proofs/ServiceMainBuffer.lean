import Harness.Proofs.ServiceMainMove

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Secure
namespace Port
variable [DataModel σ] {a b : X86.State σ} {p : Port} {bs xs : Bytes}
  {env : Environment σ}

theorem Result.room (r : Result env p s a b t bs) :
    bs.length ≤ 4096 ∧ bs.length ≤ (p.limit s).toNat - p.used s :=
  ⟨Nat.le_trans r.bound (Nat.min_le_right _ _),Nat.le_trans r.bound (Nat.min_le_left _ _)⟩

theorem Result.read (r : Result env p s a b t bs) (read : p.fd = 0)
    (space : (p.base s).toNat + (p.limit s).toNat ≤ 2^64)
    (lt : p.used s < (p.limit s).toNat)
    (n : xs.length = p.used s) (partialBuf : Resident s.external (p.base s) xs) :
    (xs ++ bs).length = p.used t ∧ p.used t ≤ (p.limit t).toNat ∧
    Resident t.external (p.base t) (xs ++ bs) := by
  have rem := r.room.2
  have addr : (bump (p.base s) (p.used s)).toNat =
      (p.base s).toNat + p.used s := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [List.length_append,n,r.used,r.base,r.limit]
  refine ⟨rfl,by omega,(r.change.resident partialBuf (by omega) (by omega)).append ?_⟩
  rw [n]
  exact r.input read

theorem Result.write (r : Result env p s a b t bs) (write : p.fd = 1)
    (n : xs.length + p.used s = (p.limit s).toNat)
    (suffix : Resident s.external (bump (p.base s) (p.used s)) xs) :
    bs = xs.take bs.length ∧ (xs.drop bs.length).length + p.used t = (p.limit t).toNat ∧
    Resident t.external (bump (p.base t) (p.used t)) (xs.drop bs.length) := by
  have rem := r.room.2
  have fit : bs.length ≤ xs.length := by omega
  have same : Resident t.external (bump (p.base s) (p.used s)) xs := by
    apply suffix.kept (Nat.le_refl _)
    intro k _
    apply r.change.other
    rw [write,ite_eq_right (by decide),Nat.add_zero]
    omega
  refine ⟨?_,?_,?_⟩
  · apply List.ext_getElem (by rw [List.length_take,Nat.min_eq_left fit])
    intro i hi hj
    exact Option.some.inj ((r.output write i hi).symm.trans (suffix.take _ i hj))
  · rw [r.used,r.limit,List.length_drop]; omega
  · have h : Resident t.external (bump (p.base s) (p.used s))
        (xs.take bs.length ++ xs.drop bs.length) := by rw [List.take_append_drop]; exact same
    have tail := h.tail
    rw [List.length_take,Nat.min_eq_left fit,←bump_add] at tail
    rw [r.base,r.used]; exact tail

theorem Result.retry (r : Result env p s a b t bs)
    (pos : bs.length ≠ 0) (more : p.used t < (p.limit t).toNat) :
    ∃ a', Path t a' p.site ∧ Args p t a' ∧ ∀ b' chunk, Trap env a' b' chunk →
      ∃ u, Result env p t a' b' u chunk := by
  have h := r.atNext
  have left := more
  rw [r.used,r.limit] at left
  rw [next,ite_eq_right pos,ite_eq_left left] at h
  exact move h r.ready more

theorem Result.complete (r : Result env p s a b t bs)
    (pos : bs.length ≠ 0) (done : p.used t = (p.limit t).toNat) : At t p.done := by
  have h := r.atNext
  rw [r.used,r.limit] at done
  rw [next,ite_eq_right pos,ite_eq_right (by omega)] at h
  exact h

theorem Result.error (r : Result env p s a b t bs) (bad : bs.length = 0) :
    At t p.abort ∧ p.used t = p.used s := by
  have h := r.atNext
  rw [next,ite_eq_left bad] at h
  exact ⟨h,by rw [r.used,bad,Nat.add_zero]⟩

end Port
end JobChannel.HTTPS.Agent.ServiceElf.Code
