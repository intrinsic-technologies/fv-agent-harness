import Kernel.Proofs.FsRecoverySysCloseRetains

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

open Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.FsRun (Records TableBytes)
variable {w : InitialWorld} {t : TraceStates} {k : Nat} {ip : Addr}
  {u : View} {c : PlatformState}

theorem Exit.retains (h : Exit x i s dest words y) (st : Room s 56) : Retains x.ram y.ram :=
  ⟨fun _ _ nz => h.retained st nz,h.survivors st⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Scheduled.retains (h : Scheduled w t k i ip u c) : Retains u.ram c.cpu.external := by
  obtain ⟨y,x,v,z,fresh,handler,_,done,ram,mt,_⟩ := h.execution
  have before : Frame TableBytes u.ram x.ram :=
    (fresh.frame.mono fun _ hp => tables_outside hp i).trans
      ((handler_frame fresh handler).mono fun _ hp => TableBytes.records hp)
  have after : Frame TableBytes v.ram c.cpu.external := by
    apply Frame.trans (m' := z.ram)
    · rw [ram]; exact write_frame _ _ _
    · exact mt.mem.mono fun _ hp => Records.input (TableBytes.records hp)
  exact ((Retains.of_frame before).trans (done.retains room)).trans (.of_frame after)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
