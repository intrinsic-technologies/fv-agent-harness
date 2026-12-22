import Kernel.Proofs.ColdGuardSlotFcntlLookup
import Kernel.Proofs.ColdGuardSlotFcntlStack
import Kernel.Proofs.ColdGuardSlotFcntlBytes

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def flagAddr (p : Fin 16) (fd : Addr) : Addr := procAddr p + (fd <<< 2) + 0x30a

theorem flag_offset (p : Fin 16) (fd : Addr) :
    flagAddr p fd = slotAddr (procAddr p) fd + 2 := by
  unfold flagAddr slotAddr
  rw [BitVec.add_assoc (procAddr p + _)]
  rfl

theorem slot_nat (p : Fin 16) {fd : Addr} (small : fd.toNat < 32) :
    (slotAddr (procAddr p) fd).toNat = 0x20d210 + 912*p.val + 776 + 4*fd.toNat := by
  simpa only [cell,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq] using cell_nat p small

theorem flag_inside (p : Fin 16) {fd : Addr} (small : fd.toNat < 32) :
    Inside Workspace (flagAddr p fd) 1 := by
  rw [flag_offset]
  exact (slot_inside p _ small).sub 2 1 (by decide)

def flags (m : Ram) (p : Fin 16) (fd : Addr) : BitVec 8 := memLoad m (flagAddr p fd) 8

def getFlag (b : BitVec 8) : Addr := if b &&& 3 = 0 then 0 else 1

def setFlag (b : BitVec 8) (arg : Addr) : BitVec 8 := (arg.setWidth 8 &&& 1) ||| (b &&& 2)

def setRam (m : Ram) (p : Fin 16) (fd arg : Addr) : Ram :=
  memStore m (flagAddr p fd) (setFlag (flags m p fd) arg)

theorem get_value (af : Bool) (b : BitVec 8) :
    mergeGPR 8 (setccSpec (condHolds 5 (testSpec af b 3))) 0 = getFlag b := by
  change mergeGPR 8 (setccSpec (!(b &&& 3 == 0))) 0 = _
  unfold getFlag
  by_cases z : b &&& 3 = 0
  · rw [ite_eq_left z,z]; decide
  · rw [ite_eq_right z,beq_eq_false_iff_ne.mpr z]; decide

structure AtRet (x : View) (ip ax : Addr) (m : Ram) (y : View) : Prop where
  pc : y.pc = ip
  result : y.regs[0] = ax
  regs : KeepsRegs [0,1,8] x.regs y.regs
  ram : y.ram = m

structure Returned (x : View) (ret ax : Addr) (m : Ram) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4]+8
  result : y.regs[0] = ax
  regs : KeepsRegs [0,1,4,8] x.regs y.regs
  ram : y.ram = m

variable {x y z : View} {p : Fin 16} {ip ax ret : Addr} {m : Ram}

theorem AtRet.finish (h : AtRet x ip ax m y) (site : Site ip Form.ret)
    (stack : Stack x.regs[4]) (low : ret.toNat < 2^30) (word : memLoad m x.regs[4] 64 = ret) :
    Cert 1 y (Returned x ret ax m) := by
  have sp : y.sp = x.regs[4] := h.regs 4 (by decide) (by decide)
  refine Cert.retTo site ret low h.pc (sp.symm ▸ stack.top) (by rw [h.ram,sp,word]) ?_
  apply Cert.done
  refine ⟨rfl,by simp [View.put,sp],by simpa [View.put] using h.result,?_,h.ram⟩
  intro j hj ne
  have keep := h.regs j hj (by simp at ne ⊢; exact ⟨ne.1,ne.2.1,ne.2.2.2⟩)
  have diff : 4 ≠ j := fun e => ne (by simp [e])
  simpa [View.put,diff] using keep

theorem get (pc : x.pc = 0x202f0a) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Cert 3 x (AtRet x 0x202f17 (getFlag (flags x.ram p x.regs[6])) x.ram) := by
  have safe := (flag_inside p small).mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip202f0a with []
  slot_step ip202f0c with [Direct.FsRecovery.Form16.test8,arg]
  · exact safe
  slot_step ip202f14 with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact get_value _ _
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]

theorem set (pc : x.pc = 0x202f4c) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Cert 6 x (AtRet x 0x202f64 0 (setRam x.ram p x.regs[6] x.regs[1])) := by
  have safe := flag_inside p small
  apply Cert.atPc pc
  slot_step ip202f4c with [arg]
  · exact safe.mono (fun _ => Workspace.input)
  slot_step ip202f54 with [Direct.EntryRestore.Nic.andAl,Direct.PrepParams.byteAlu]
  slot_step ip202f56 with [andCL,Direct.PrepParams.byteAlu]
  slot_step ip202f59 with [Direct.PrepCert.Form.orBytes,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  slot_step ip202f5b with [arg,Direct.PrepParams.low_byte]
  · exact safe
  slot_step ip202f62 with []
  apply Cert.done
  refine ⟨rfl,by simp,?_,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1]
  · rfl

theorem set_word (stack : Stack x.regs[4]) (small : x.regs[6].toNat < 32) (p : Fin 16) :
    memLoad (setRam x.ram p x.regs[6] x.regs[1]) x.regs[4] 64 =
    memLoad x.ram x.regs[4] 64 := by
  apply read_past
  have n := slot_nat p small
  unfold Stack at stack
  rw [flag_offset]
  simp [Separate,BitVec.toNat_add]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
