import Kernel.Proofs.ProcessRunGetpid
import Kernel.Proofs.SlotModel
import Kernel.Proofs.UserFaultUnmapSites

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {a target ret arg : Addr} {i : Fin 16} {x y : View}

structure ExitStack (a : Addr) : Prop where
  lo : 0x123fe70 ≤ a.toNat
  hi : a.toNat ≤ 0x123ff00

theorem ExitStack.bottom (h : ExitStack a) : (a - 16).toNat = a.toNat - 16 := by
  have := h.lo
  rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  rfl

theorem ExitStack.word (h : ExitStack a) : (a - 8).toNat = a.toNat - 8 := by
  have := h.lo
  rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  rfl

theorem ExitStack.safe (h : ExitStack a) : Inside Workspace (a-8) 8 := by
  have := h.lo
  have := h.hi
  have := h.word
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

structure ExitCall (x : View) (a target ret arg : Addr) (y : View) : Prop where
  pc : y.pc = target
  sp : y.regs[4] = a-8
  argReg : y.regs[7] = arg
  keep : KeepsRegs [4,7] x.regs y.regs
  ram : y.ram = memStore x.ram (a-8) ret

theorem ExitCall.fetch (h : ExitCall x a target ret arg y) : memLoad y.ram (a-8) 64 = ret := by
  rw [h.ram]
  exact read_back _ _ _ (by decide) (by decide)

theorem ExitCall.frame (h : ExitCall x a target ret arg y) (ha : ExitStack a) :
    Frame (fun p => ¬ Window (a-8).toNat 8 p) x.ram y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (Nat.le_trans ha.safe.1 (by decide)) fun _ p lo hi => p ⟨lo,hi⟩

theorem exit_call (pc : x.pc = 0x200fbd) (sp : x.regs[4] = a)
    (ha : ExitStack a) (bx : x.regs[3] = entryAddr i) :
    Cert 2 x (ExitCall x a 0x205620 0x200fc5 (entryAddr i)) := by
  apply Cert.atPc pc
  slot_step ip200fbd with [bx]
  refine Cert.call ip200fc0 0x205620 0x200fc5 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · simpa [sp] using ha.safe
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp,?_,by simp [sp]⟩
  intro j hj keep
  simp at keep
  simp (disch := omega)

theorem exit_root (pc : x.pc = 0x200fe1) (sp : x.regs[4] = a)
    (ha : ExitStack a) (root : WordAt x.ram 0x20d010 0x1a00000) :
    Cert 2 x (ExitCall x a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4) := by
  have load : memLoad x.ram 0x20d010 64 = 0x1a00000 := root.read
  apply Cert.atPc pc
  slot_step ip200fe1 with [load]
  · slot_guard []
  refine Cert.call ip200fe8 0x2074ec 0x200fed (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · simpa [sp] using ha.safe
  apply Cert.done
  refine ⟨rfl,by simp [sp],?_,?_,by simp [sp]⟩
  · change _ = 0x1a00000#64
    simpa using load
  · intro j hj keep
    simp at keep
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
