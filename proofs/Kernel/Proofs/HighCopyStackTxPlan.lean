import Kernel.Proofs.HighCopyStackTxGuard
import Kernel.Proofs.HighCertKernelPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf Kernel.Spec.PageTable
open Direct.HighCopy (Staged)
open Direct.HighCert (Backing)
open Direct.RunService (Active)
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy CopyResult FilterEntry Exit)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {j k h u : Nat} {b c base boot : PlatformState} {live : List RxCompletion}
variable {x t : View} {art : KernelArtifact}

inductive TxStop (x t : View) (c : PlatformState) : Prop where
  | failed {y z : View} : ToCopy x y → CopyResult x y z → z.regs[0] ≠ 0 →
      Exit x 0xfffffffffffffff2 t → t.ram = z.ram → TxStop x t c
  | copied {y z : View} {f : ByteArray} : ToCopy x y → CopyResult x y z → z.regs[0] = 0 →
      FilterEntry x z t → Staged x.ram c.cpu.external 0 x.regs[6] 0x1620000 x.regs[2].toNat →
      EgressRun.Call c f →
      (∀ i : Fin f.size, userMappedByte x.ram (x.regs[6].toNat+i.val) f[i.val] 0) → TxStop x t c

theorem TxOutcome.stop (out : TxOutcome x t) (fit : Fits x.regs[2])
    (same : Direct.HighCert.Matches (SendWindow x) t (view c))
    (svc : Tx.inServiceKernel pin c) : TxStop x t c := by
  cases out with
  | failed start post bad exit ram => exact .failed start post bad exit ram
  | copied start post ok filter staged =>
    have data := staged.matched (by decide) (sendBound fit) same
    obtain ⟨f,call,mapped⟩ := filter.call same.direct data svc
    exact .copied start post ok filter data call mapped

structure TxPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (live : List RxCompletion)
    (b : PlatformState) (x : View) (u : Nat) (c : PlatformState) : Prop where
  active : Active e sig base h live u c
  backing : Backing b.cpu.external c.cpu.external
  result : SlotModel.HighCert.KernelResult (SendWindow x) w e b (fun t => TxStop x t c) c

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
