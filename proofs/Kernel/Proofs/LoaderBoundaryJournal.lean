import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.LoaderBoundaryReplay

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n k : Nat}
  {a b c model : PlatformState} {o : StepObs} {t : BusCpu} {eff : Effect}
  {x : View} {Q R : View → Prop} {pc : Addr} {S : Addr → Form → Prop}

inductive LogCert (S : Addr → Form → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → LogCert S 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      S pc op → x.pc = pc → op.guard x →
      (∀ q, NicExec.SafeJournal (op.eval x q).write.journal) →
      (∀ q, LogCert S n ((op.eval x q).apply x) Q) → LogCert S (n+1) x Q

theorem LogCert.atPc (ip : x.pc = pc) (h : LogCert S n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    LogCert S n x Q := by
  rw [← ip] at h
  exact h

theorem LogCert.bind (h : LogCert S n x Q) (next : ∀ y, Q y → LogCert S k y R) :
    LogCert S (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun q => ih q next

theorem LogCert.cert (h : LogCert Site n x Q) : Cert n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g _ _ ih => exact .issue site ip g ih

theorem Issued.beforeStore (h : Issued e b t eff) (safe : NicExec.SafeJournal eff.write.journal) :
    RunMac.BeforeStore e b := by
  refine ⟨.realizes h.uniform.1 h.raw,?_,?_⟩
  · rw [h.log]
    exact fun j v mem => Workspace.code (MacLog.cfg_imm j) (h.allowed.dest mem)
  · rw [h.log]
    exact RunMac.Skip.ofWindows safe

end Kernel.Proofs.Direct.LoaderBoundary
