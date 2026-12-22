import Kernel.Proofs.FsRecoverySysClosePost
import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.FsRunRecords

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

open Kernel.Proofs.Direct.FsRun (TableBytes Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Reply AtSchedule stateCell raxCell)
variable {w : Kernel.Spec.World.InitialWorld} {u : View}

theorem room : Room 0x123ff18 56 := by unfold Room; decide

theorem Exit.reply (h : Exit x i 0x123ff18 0x200cae words y)
    (bx : x.regs[3] = Direct.Schedule.stackTF) (stride : x.regs[15] = Schedule.stride i) :
    Reply i y :=
  ⟨h.pc,h.sp,(h.keep 3 (by decide) (by decide)).trans bx,
    (h.keep 15 (by decide) (by decide)).trans stride⟩

theorem Exit.marker (h : Exit x i 0x123ff18 0x200cae words y)
    (ret : memLoad x.ram 0x123ff48 64 = 0x2070b2) :
    memLoad y.ram 0x123ff48 64 = 0x2070b2 := by
  apply Eq.trans _ ret
  apply (h.stack room).load
  exact ⟨by decide,by decide,fun _ lo _ => Nat.le_trans (by decide) lo⟩

theorem Exit.ready (h : Exit x i 0x123ff18 0x200cae words y)
    (ready : memLoad x.ram (stateCell i) 32 = 1) : memLoad y.ram (stateCell i) 32 = 1 := by
  apply Eq.trans _ ready
  apply (h.proc room).load
  have := SysTransition.state_nat i
  exact ⟨by omega,by omega,fun _ _ _ => ⟨i,by unfold Window; omega⟩⟩

theorem Exit.nonblocking (h : Exit x i s dest words y) :
    y.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  by_cases ok : y.regs[0] = 0
  · rw [ok]; decide
  · rw [(h.error ok).1]; decide

theorem write_frame (m : Ram) (i : Fin 16) (ax : Addr) :
    Frame TableBytes m (memStore m (SysTransition.raxCell i) ax) := by
  have := SysTransition.rax_nat i
  intro p hp
  apply (Linked.store_frame m (SysTransition.raxCell i) ax (by omega)).outside
  simp only [outside_cons,outside_nil]
  rcases hp with (h|h) | ⟨q,h⟩ | ⟨j,h⟩ | ⟨r,h⟩
  all_goals first | omega | (unfold Window at h; omega)

theorem returned_tables (rt : RuntimeTables w m) (i : Fin 16) (ax : Addr) :
    RuntimeTables w (memStore m (raxCell i) ax) :=
  rt.fields (write_frame m i ax) (fun p _ _ => memStore_isSome _ _ _ p)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
