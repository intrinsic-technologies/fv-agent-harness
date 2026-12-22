import Kernel.Proofs.UserFaultUnmapCalls
import Kernel.Proofs.UserMapRunFlush
import Kernel.Proofs.UserStateTree

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr cr3_nat UnmapCaller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {x y : View} {a target ret arg : Addr} {i : Fin 16}

theorem push_offset (a : Addr) : a - 16#64 + 8#64 = a - 8#64 := by
  rw [show (16#64) = 8#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]

namespace ExitCall

theorem layout (h : ExitCall x a target ret arg y) (ha : ExitStack a)
    (old : Paging.LayoutWords x.ram) : Paging.LayoutWords y.ram := by
  apply old.frame
  apply (h.frame ha).mono
  intro p hp
  have := ha.lo
  have := ha.word
  unfold inData at hp
  unfold Window
  omega

theorem tree (h : ExitCall x a target ret arg y) (ha : ExitStack a)
    (old : UserState.Tree x.ram i) : UserState.Tree y.ram i := by
  apply old.frame
  apply (h.frame ha).mono
  intro p hp
  have area := UserState.pages_area i p hp
  have := ha.hi
  have := ha.word
  unfold BootPT.area at area
  unfold Window
  omega

theorem current_eq (h : ExitCall x a target ret arg y) (ha : ExitStack a) (s : Fin 16) :
    Direct.UserMap.current y.ram s = Direct.UserMap.current x.ram s := by
  unfold Direct.UserMap.current
  rw [h.ram,read_past _ _ _ _ _ ?_]
  have := ha.lo
  have := ha.hi
  have := ha.word
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem caller (h : ExitCall x a 0x205620 0x200fc5 (entryAddr i) y)
    (ha : ExitStack a) (lay : Paging.LayoutWords x.ram) (old : UserState.Tree x.ram i)
    (field : Direct.UserMap.current x.ram i →
      memLoad x.ram (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    UnmapCaller i (a-16) 0x200fc5 y := by
  have := ha.lo
  have := ha.hi
  have := ha.bottom
  have := ha.word
  refine ⟨⟨h.pc,h.sp.trans (push_offset a).symm,h.argReg,by omega,by omega,
    (h.layout ha lay).slot i⟩,?_,by decide,(congrArg (fun q => memLoad y.ram q 64) (push_offset a)).trans h.fetch,?_⟩
  · exact fun _ hp j => (h.tree ha old).head hp j
  · intro hit
    rw [h.current_eq ha] at hit
    rw [h.ram,read_past _ _ _ _ _ ?_,field hit]
    have := cr3_nat i
    unfold Separate
    omega

end ExitCall

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
