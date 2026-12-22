import Kernel.Proofs.SysCallDup2Exit
import Kernel.Proofs.ProcessFilesFcntl

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Balanced poolWords)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP Room putMemory PutEffect
  PutFixed UsedAt UsedBytes Retains Survivors)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller refAddr ref_nat
  slot_nat lookupResult status)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
local notation "lm" => KernelLinkMap.pinned

variable {w : Kernel.Spec.World.InitialWorld} {x y z : View} {p : Fin 16} {ret : Addr} {words : Nat}

theorem put_flags (M : Ram) (b : Body x y) (small6 : x.regs[6].toNat < 32)
    (small2 : x.regs[2].toNat < 32) :
    Fcntl.FlagCopy x.ram (Fcntl.put M p x.regs[2] (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
      (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2)) p
      (Fcntl.index x.regs[2] small2) (Fcntl.index x.regs[6] small6) := by
  have wr := Fcntl.put_written M p small2 (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
    (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2)
  constructor
  · rw [Fcntl.number_at _ p small2,Fcntl.number_at _ p small6,wr.number,width16,file_body b]
  · rw [Fcntl.mark_at _ p small6,Fcntl.mark_at _ p small2,wr.flag,width8,flags_body b,
      BitVec.and_assoc,BitVec.and_self]

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
