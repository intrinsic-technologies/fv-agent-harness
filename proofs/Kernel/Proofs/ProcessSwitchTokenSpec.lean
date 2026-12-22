import Kernel.Proofs.VisitRandomCallRow
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.SysTransitionTokenMapped
import Kernel.Spec.Guarantees.ProcessView.Steps

namespace Kernel.Proofs.Direct.ProcessSwitch.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Elf Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Pick FreshKeep)
open Assembly.Slice (UserResources)
set_option autoImplicit false

/-- Inode 3 as observed when the kernel has saved the service's answer.
The receipt concerns only the output bytes, the return value, and the
complement of the output buffer in the service slot. -/
structure Receipt (w : InitialWorld) (x : PlatformState) (r : Addr) (d : PlatformState) : Prop where
  count : (1 ≤ r.toNat ∧ r.toNat ≤ 1024) ↔
    (1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024)
  copy : 1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024 →
    r.toNat = (w.payload 3).size ∧
      ∀ i, i < (w.payload 3).size → userMappedByte d.cpu.external
        ((regRdi x.cpu).toNat+i) (baByte (w.payload 3) i) 0
  bytes : Frame (fun p => (c6iMetalLayout.slotRange 0).contains p ∧
    ¬ ProcessView.Buffer x 0 (regRdi x.cpu).toNat (min (w.payload 3).size 1024) p)
    x.cpu.external d.cpu.external

variable [Kernel.Proofs.NetworkConfig]

def Post (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (ip : Addr) : Resume.Post := fun l d =>
  ∃ r cost, 0 < cost ∧ Pick w e sig b j n 0 ip r cost l d ∧
    UserResources w d ∧ Frame (FreshKeep 0) (traceWith e sig b j).cpu.external d.cpu.external ∧
    Receipt w (traceWith e sig b j) r d

def Plan : Prop :=
  ∀ {w e sig b j n ip}, PhysicalEntry VisitInvariant w e sig b j 0 →
    IssuedCall w e sig b j 0 n ip → regRax (traceWith e sig b j).cpu = 36 →
    Transport.service KernelLinkMap.pinned (traceWith e sig b) j →
    SlotModel.SysTransition.Token.Mapped (traceWith e sig b j).cpu.external
      (regRdi (traceWith e sig b j).cpu) →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (ProcessOutside.WithMetadata (SlotModel.RandomRow.CallTick 0 w e sig b)) m (j+1)
      (traceWith e sig b (j+1)) (Post w e sig b j n ip)

end Kernel.Proofs.Direct.ProcessSwitch.Token
