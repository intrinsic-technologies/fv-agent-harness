import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.SlotModelCertificate

namespace Kernel.Proofs.Registry.PC
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Site (S : Addr → Form → Prop) (pc : Addr) (op : Form) : Prop where
  original : S pc op
  skip : pc ≠ KernelLinkMap.pinned.execCloexecPc

theorem stamp (S : Addr → Form → Prop) (pc : Addr) (op : Form)
    (site : S pc op) (ok : (pc == 0x202310) = false) : Site S pc op := by
  refine ⟨site,fun eq => ?_⟩
  change pc = 0x202310 at eq
  rw [eq] at ok
  contradiction

inductive Cert (S : Addr → Form → Prop) : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert S 0 x Q
  | issue {n x Q pc op} : Site S pc op → x.pc = pc → op.guard x →
      (∀ sample, Cert S n ((op.eval x sample).apply x) Q) → Cert S (n+1) x Q

section
variable {S : Addr → Form → Prop} {x : View} {Q R : View → Prop} {n m : Nat}

theorem Cert.bind (h : Cert S n x Q) (next : ∀ y, Q y → Cert S m y R) :
    Cert S (n+m) x R := by
  induction h with
  | done hx => rw [Nat.zero_add]; exact next _ hx
  | issue site hx g _ ih =>
    rw [Nat.succ_add]
    exact .issue site hx g fun sample => ih sample next

theorem Cert.weaken (h : Cert S n x Q) (f : ∀ y, Q y → R y) : Cert S n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem Cert.direct (h : Cert Direct.Site n x Q) : Direct.Cert n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site hx g _ ih => exact .issue site.original hx g ih

theorem Cert.slot (h : Cert SlotModel.Site n x Q) : SlotModel.Cert n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site hx g _ ih => exact .issue site.original hx g ih

theorem Cert.next (h : Cert S n x Q) (more : n ≠ 0) :
    x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | done => exact (more rfl).elim
  | issue site hx _ _ => exact hx.symm ▸ site.skip

end

inductive Guard : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Guard 0 x Q
  | issue {n x Q pc op} : Site Direct.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, NicExec.SafeJournal (op.eval x sample).write.journal) →
      (∀ sample, Guard n ((op.eval x sample).apply x) Q) → Guard (n+1) x Q

section
variable {n m : Nat} {Q R : View → Prop} {x : View}

theorem Guard.bind (h : Guard n x Q) (next : ∀ y, Q y → Guard m y R) : Guard (n+m) x R := by
  induction h with
  | done hx => rw [Nat.zero_add]; exact next _ hx
  | issue site hx g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site hx g safe fun sample => ih sample next

theorem Guard.weaken (h : Guard n x Q) (f : ∀ y, Q y → R y) : Guard n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem Guard.cert (h : Guard n x Q) : Cert Direct.Site n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site hx g _ _ ih => exact .issue site hx g ih

end

end Kernel.Proofs.Registry.PC
