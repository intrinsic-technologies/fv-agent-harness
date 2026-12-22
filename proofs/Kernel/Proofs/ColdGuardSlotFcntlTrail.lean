import Kernel.Proofs.ColdGuardSlotFcntlRun
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

def ProtectedByte (q : Addr) :=
  ProcessRun.RoleBytes q ∨ 0x212960 ≤ q.toNat ∧ q.toNat < 0x222ae0

structure Read (pc : Addr) (op : Form) : Prop where
  site : Site pc op
  skip : pc ≠ lm.execCloexecPc
  same : ∀ x sample, ((op.eval x sample).apply x).ram = x.ram

abbrev ReadAt {pc : Addr} {op : Form} (_ : Site pc op) := Read pc op

inductive Trail : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Trail 0 x Q
  | step {n x Q pc op} : Site pc op → pc ≠ lm.execCloexecPc → x.pc = pc → op.guard x →
      (∀ sample, Frame ProtectedByte x.ram ((op.eval x sample).apply x).ram) →
      (∀ sample, Trail n ((op.eval x sample).apply x) Q) → Trail (n+1) x Q

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Trail.issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} (read : Read pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, Trail n ((op.eval x sample).apply x) Q) : Trail (n+1) x Q :=
  .step read.site read.skip ip g (fun sample => by rw [read.same]; exact Frame.refl _) next

theorem Trail.bind (h : Trail n x Q) (next : ∀ y, Q y → Trail m y R) : Trail (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site skip ip g fr _ ih =>
    rw [Nat.succ_add]
    exact .step site skip ip g fr fun sample => ih sample next

macro "fcntl_read " n:ident " from " site:ident : command =>
  `(theorem $n : ReadAt $site := ⟨$site,by decide +kernel,fun _ _ => rfl⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
