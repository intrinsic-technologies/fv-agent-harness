import Kernel.Proofs.UserFaultCleanupJoin
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (outsideReset count_nat leaves LiveUnmap)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {b c d : PlatformState}
  {s i : Fin 16} {a : Addr} {x y : View}

theorem ExitCall.preserveDword {target ret arg p : Addr}
    (h : ExitCall x a target ret arg y) (ha : ExitStack a) (lo : p.toNat + 4 ≤ 0x123fe60) :
    memLoad y.ram p 32 = memLoad x.ram p 32 := by
  rw [h.ram]
  apply read_past
  have := ha.lo
  have := ha.word
  unfold Separate
  omega

theorem ExitCall.slotWord {target ret arg : Addr}
    (h : ExitCall x a target ret arg y) (ha : ExitStack a)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32) :
    ramReadU32 y.ram KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32 := by
  refine Eq.trans ?_ cur
  apply UInt32.toBitVec_inj.mp
  rw [← SysTransition.current_load,← SysTransition.current_load]
  exact h.preserveDword ha (by decide)

theorem unmap_owner (ha : ExitStack a) (h : LiveUnmap i (a-16) 0x200fc5 x y) :
    memLoad y.ram 0x20d1f8 32 = memLoad x.ram 0x20d1f8 32 := by
  apply h.frame.load
  refine ⟨by decide,by decide,fun p lo hi =>
    ⟨?_,Workspace.input (fpuOwner.2.2 p lo hi)⟩⟩
  have := ha.lo
  have := ha.bottom
  have := count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  simp only [BitVec.reduceToNat] at lo hi
  unfold outsideReset leaves Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Unmapped.returned (ha : ExitStack a)
    (call : ExitCall (view b) a 0x205620 0x200fc5 (entryAddr i) y)
    (mt : Matches y (view c)) (data : DataKept b c) (caches : Trap.Caches b c)
    (sel : Trap.Selected w e s d) (data' : DataKept c d) (caches' : Trap.Caches c d)
    (live : LiveUnmap i (a-16) 0x200fc5 (view c) (view d)) :
    Unmapped w e s i a b d := by
  have unmap : ExitEffect i a c d := ⟨live.regs,data',caches',off_unmap live⟩
  refine ⟨sel,(ExitEffect.call call mt ha data caches i).trans unmap,
    live.pc,live.sp.trans (BitVec.sub_add_cancel _ _),?_,?_,live.count.read,live.installed⟩
  · exact (unmap_owner ha live).trans
      ((mt.mem.load (fpuOwner.mono fun _ hp => Workspace.input hp)).trans
        (call.preserveDword ha (by decide)))
  · exact live.cur.trans
      ((mt.mem.load (currentSlot.mono fun _ hp => Workspace.input hp)).trans
        (call.preserveDword ha (by decide)))

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
