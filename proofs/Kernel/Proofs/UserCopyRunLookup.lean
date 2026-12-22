import Kernel.Proofs.UserCopyRunStrControl
import Kernel.Proofs.UserMapRunWrapper
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.SlotEntry

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

structure CallData (i : Fin 16) (s : Addr) (m : Ram) : Prop where
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat ≤ 0x123fff8
  layout : UserMap.LayoutWords m
  tree : UserState.Tree m i

variable {i : Fin 16} {s k va ret : Addr} {m : Ram} {x y z : View}

theorem CallData.sub (h : CallData i s m) : (s-8#64).toNat + 8 = s.toNat := by
  have := h.lo
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp; omega

theorem CallData.area (h : CallData i s m) : Inside Workspace (s-8#64) 8 := by
  have := h.lo
  have := h.hi
  have := h.sub
  exact ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩

theorem CallData.frame (h : CallData i s m) (ret : Addr) :
    Frame (fun p => ¬ Window (s-8#64).toNat 8 p) m (memStore m (s-8#64) ret) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by have := h.area.1; omega)
    fun _ hp lo hi => hp ⟨lo,hi⟩

theorem CallData.invoke (h : CallData i s m) (pc : y.pc = 0x207b90)
    (src : y.regs[6] = va) (index : y.regs[7].setWidth 32 = BitVec.ofNat 32 i.val)
    (sp : y.regs[4] = s-8#64) (mem : y.ram = memStore m (s-8#64) ret)
    (target : ret.toNat < 2^30) : UserMap.TranslateCaller i va (s-8#64) ret y := by
  have lo := h.lo
  have hi := h.hi
  have save := h.sub
  refine ⟨⟨src,sp,by omega,by omega,?_,target,?_,?_⟩,pc,index⟩
  · rw [mem,word64_at]
  · rw [mem]
    apply h.layout.frame ((h.frame ret).mono ?_)
    intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold Window
    omega
  · rw [mem]
    apply h.tree.frame ((h.frame ret).mono ?_)
    intro p hp
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold Window
    omega

namespace Str

theorem ip205df4 : Site 0x205df4 (PrepCert.Form.move32X 0x44 0xef) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure Lookup (i : Fin 16) (s k : Addr) (x y z : View) : Prop extends
    UserMap.TranslateCaller i (x.regs[2] + k) (s-8#64) 0x205dfc z where
  mem : z.ram = memStore y.ram (s-8#64) 0x205dfc#64
  kept : KeepsRegs [4,6,7] y.regs z.regs

theorem lookup (pc : y.pc = 0x205df0) (live : Live i s k x y)
    (data : CallData i s y.ram) : Cert 3 y (Lookup i s k x y) := by
  have stack := data.area
  have move := SlotInit.move_low (k := i.val) (by omega)
  apply Cert.atPc pc
  str_user_address [live.va,live.pos]
  reg_step ip205df4 with [PrepCert.Form.move32X,live.slot,move]
  str_lookup [live.sp]
  apply Cert.done
  refine ⟨data.invoke rfl ?_ ?_ ?_ ?_ (by decide),?_,?_⟩
  · simp
  · simp [bump]
  · simp [live.sp]
  · simp [live.sp]
  · simp [live.sp]
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem Lookup.resume (a : Lookup i s k x y z) (live : Live i s k x y)
    {w : View} (rsp : w.regs[4] = (s-8#64)+8) (keep : KeepsRegs [0,1,2,4,6,7,8,9] z.regs w.regs) :
    Live i s k x w := by
  have regs := (a.kept.mono (d := [0,1,2,4,6,7,8,9]) (by simp <;> grind)).trans keep
  exact ⟨rsp.trans (BitVec.sub_add_cancel _ _),
    (regs 5 (by decide) (by decide)).trans live.bp,
    (regs 13 (by decide) (by decide)).trans live.slot,
    (regs 15 (by decide) (by decide)).trans live.va,
    (regs 14 (by decide) (by decide)).trans live.len,
    (regs 3 (by decide) (by decide)).trans live.pos⟩

end Str
end Kernel.Proofs.Direct.UserCopy
