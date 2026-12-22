import Kernel.Proofs.UserMapRunPageLocate
import Kernel.Proofs.NanoTimeSysForms
import Kernel.Proofs.HighCopyZero

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem ip20546f : Site 0x20546f (Form.addLoad64 0x48 6 (.abs (some 0) 3 0x20d020)) :=
  ⟨Form.addLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.addLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

structure InstallRegs (s : Fin 16) (va sp : Addr) (x y : View) : Prop where
  rsp : y.regs[4] = bottom sp + 16
  dest : y.regs[3] + (y.regs[14] <<< 3) = pte s va
  phys : y.regs[12] = frameBase s va
  proc : y.regs[15] = Transport.proc KernelLinkMap.pinned s
  regs : KeepsRegs mapClobbers x.regs y.regs

structure PageCall (s : Fin 16) (va sp : Addr) (x y : View) : Prop
    extends InstallRegs s va sp x y where
  pc : y.pc = 0x205480
  arg : y.regs[7] = frameBase s va
  mem : y.ram = saveMap (bottom sp) x

structure PageZero (s : Fin 16) (va sp : Addr) (x y : View) : Prop
    extends InstallRegs s va sp x y where
  pc : y.pc = 0x205485
  cleared : Bytes y.ram (frameBase s va).toNat 4096 (fun _ => 0)
  frame : Frame (HighCopy.offCall (bottom sp) (frameBase s va) 4096) (saveMap (bottom sp) x) y.ram
  back : UserRun.SlotBacked y.ram s
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s : Fin 16} {va sp ret : Addr} {x y z : View}

theorem prepare_zero (h : MapCaller s va sp ret x)
    (a : PageAt s va sp x (pageBranch x.ram s va) y) (hole : memLoad x.ram (pte s va) 64 = 0) :
    Cert 6 y (PageCall s va sp x) := by
  have pc : y.pc = 0x205468 := a.pc.trans (ite_eq_left hole)
  have input := field_inputs (a := 0x20d020#64) s (by decide) (by decide)
  have base : memLoad y.ram (0x20d020#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotBase s := by
    rw [a.mem]; exact (h.saved_layout.base s).read
  apply Cert.atPc pc
  map_index [a.delta]
  reg_step ip20546f with [Form.addLoad64,a.slot,a.delta,base_address,base,h.frame_eq]
  · exact input
  map_rdi []
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,a.mem⟩
  · simpa using a.rsp
  · simp
    rw [a.table,BitVec.add_comm va]
    exact h.small.pte_addr s
  · simp
  · simpa using a.proc
  · intro j hj free
    have eq := a.regs j hj free
    simp [mapClobbers] at free
    simp (disch := omega) [eq]
  · simp

theorem saveMap_keep (sp : Addr) (x : View) (p : Addr) (hp : (peek x.ram p).isSome) :
    (peek (saveMap (bottom sp) x) p).isSome := by
  unfold saveMap
  repeat' apply memStore_isSome
  exact hp

theorem PageCall.zeroed (h : MapCaller s va sp ret x) (c : PageCall s va sp x y)
    (r : HighCopy.Zeroed (bottom sp) 0x205485 (HighCopy.kva (frameBase s va))
      (frameBase s va) y z) : PageZero s va sp x z := by
  have back : UserRun.SlotBacked y.ram s := c.mem.symm ▸ h.saved_back
  refine ⟨⟨r.sp.trans c.rsp,?_,?_,?_,c.regs.trans (r.regs.mono ?_)⟩,
    r.pc,r.cleared,?_,fun p hp => r.keep _ (back p hp),?_⟩
  · rw [r.regs 3 (by decide) (by decide),r.regs 14 (by decide) (by decide),c.dest]
  · exact (r.regs 12 (by decide) (by decide)).trans c.phys
  · exact (r.regs 15 (by decide) (by decide)).trans c.proc
  · simp [mapClobbers]
  · rw [← c.mem]; exact r.frame
  · intro p hp
    apply r.keep
    rw [c.mem]; exact saveMap_keep sp x p hp

end Kernel.Proofs.Direct.UserMap
