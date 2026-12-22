import Kernel.Proofs.SysTransitionBranches
import Kernel.Proofs.ProcessRunGetpid
import X86Proofs.Refine.Lemma.Norm
import Kernel.Proofs.SysTransitionSites208280
import Kernel.Proofs.SysTransitionSites2082ea
import Kernel.Proofs.SysTransitionSites20835e
import Kernel.Proofs.SysTransitionSites2083d3
import Kernel.Proofs.SysTransitionSites20843f
import Kernel.Proofs.SysTransitionSites2084d2

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def saved (x : View) (off : Nat) := memLoad x.ram (x.regs[7]+bump off) 64

def number (x : View) := saved x 0x270
def pushed (x : View) := memStore x.ram (x.regs[4]-8) x.regs[5]

structure Caller (i : Fin 16) (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x208280
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  lo : 0x1220008 ≤ x.regs[4].toNat
  hi : x.regs[4].toNat ≤ 0x123fff0
  word : memLoad x.ram x.regs[4] 64 = ret
  low : ret.toNat < 2^30

variable {i : Fin 16} {x : View} {ret : Addr} {off : Nat}

theorem Caller.sp (h : Caller i ret x) :
    (x.regs[4]-8).toNat = x.regs[4].toNat - 8 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide) h.lo))]
  rfl

theorem Caller.stack (h : Caller i ret x) : Inside Workspace (x.regs[4]-8) 8 := by
  have := h.lo
  have := h.hi
  unfold Inside
  rw [h.sp]
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.top (h : Caller i ret x) : Inside Inputs x.regs[4] 8 := by
  have := h.lo
  have := h.hi
  unfold Inside
  exact ⟨by omega,by omega,fun _ _ _ => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩

theorem Caller.returnWord (h : Caller i ret x) : memLoad (pushed x) x.regs[4] 64 = ret := by
  have := h.lo
  have := h.hi
  refine (read_past _ _ _ _ _ ?_).trans h.word
  unfold Separate
  rw [h.sp]
  omega

theorem Caller.field (h : Caller i ret x) (bound : off + 8 ≤ 912) :
    Inside Inputs (x.regs[7]+bump off) 8 := by
  rw [h.proc]
  exact (ProcessRun.field_workspace i bound).mono fun _ h => .inl h

theorem Caller.read (h : Caller i ret x) (bound : off + 8 ≤ 912) :
    memLoad (pushed x) (x.regs[7]+bump off) 64 = saved x off := by
  unfold pushed saved
  apply read_past
  unfold Separate
  rw [h.sp,h.proc]
  have nat : (Transport.proc KernelLinkMap.pinned i+bump off).toNat =
      0x20d210 + 912*i.val + off := ProcessRun.field_nat i (by omega)
  rw [nat]
  have := h.lo
  have := h.hi
  omega

def checkPc (nr : Addr) : Addr := if nr.toNat < 37 then 0x20829a else 0x208298

theorem number_check (nr : Addr) : Route 0x208292 (checkPc nr) nr 2 := by
  apply compare_short (taken := 0x20829a) (fall := 0x208298)
    ip208292 ip208296 (by decide) (by decide) (by decide) (by decide)
  rw [condHolds_6,cmpSpec_CF,cmpSpec_ZF,toNat_lt_or_beq]
  change (if decide (nr.toNat ≤ 36) then (0x20829a : Addr) else 0x208298) = _
  simp only [checkPc,decide_eq_true_eq,show nr.toNat ≤ 36 ↔ nr.toNat < 37 by omega]

structure Checked (x y : View) : Prop where
  pc : y.pc = checkPc (number x)
  nr : y.regs[8] = number x
  error : y.regs[0] = 0xffffffffffffffda
  sp : y.regs[4] = x.regs[4]-8
  bp : y.regs[5] = x.regs[4]-8
  keep : KeepsRegs [0,4,5,8] x.regs y.regs
  mem : y.ram = pushed x

theorem prologue (h : Caller i ret x) : Cert 6 x (Checked x) := by
  apply Cert.atPc h.pc
  slot_step ip208280 with []
  · exact h.stack
  slot_step ip208281 with []
  slot_step ip208284 with []
  · exact h.field (off := 0x270) (by decide)
  slot_step ip20828b with []
  refine Cert.weaken (number_check (number x) ?_ ?_) ?_
  · rfl
  · simpa [number,pushed,bump] using h.read (off := 0x270) (by decide)
  rintro y ⟨pc,regs,ram⟩
  refine ⟨pc,?_,?_,?_,?_,?_,ram⟩
  · rw [regs]
    simpa [number,pushed,bump] using h.read (off := 0x270) (by decide)
  · simp [regs]
  · simp [regs]
  · simp [regs]
  · intro j hj keep
    simp at keep
    simp [regs,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]

end Kernel.Proofs.Direct.SlotModel.SysTransition
