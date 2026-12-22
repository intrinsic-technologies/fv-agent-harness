import Kernel.Proofs.ScheduleRunPickSites
import Kernel.Proofs.SysTransitionCall

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum slot_stride proc_addr)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {i : Fin 16} {a : Addr}

def scanSave (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    0x123ff10 x.regs[5]) 0x123ff08 x.regs[15]) 0x123ff00 x.regs[14])
    0x123fef8 x.regs[13]) 0x123fef0 x.regs[12]) 0x123fee8 x.regs[3]

def scanBase (m : Ram) : Addr := (memLoad m 0x20d1f0 32 + 1).setWidth 64

def scanStack (x : View) : Ram := memStore (scanSave x) 0x123fee0 (scanBase x.ram)

theorem scanStack_frame (x : View) :
    Frame (fun p => ¬Window 0x123fee0 56 p) x.ram (scanStack x) := by
  direct_frame [scanStack,scanSave]

theorem scanStack_ret (x : View) :
    memLoad (scanStack x) 0x123ff18 64 = memLoad x.ram 0x123ff18 64 := by
  direct_readback [scanStack,scanSave]

theorem scanStack_tf (x : View) : memLoad (scanStack x) 0x123fee8 64 = x.regs[3] := by
  direct_readback [scanStack,scanSave]

theorem scanStack_state (x : View) (i : Fin 16) :
    memLoad (scanStack x) (fieldAddr i 688) 32 = memLoad x.ram (fieldAddr i 688) 32 := by
  apply (scanStack_frame x).load
  unfold Inside Window
  rw [Direct.ProcessRun.field_nat i (off := 688) (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

structure ScanSaved (x y : View) : Prop where
  pc : y.pc = 0x208521
  sp : y.regs[4] = 0x123fed0
  bp : y.regs[5] = 0x123ff10
  ram : y.ram = scanSave x

theorem scan_enter (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123ff18) :
    Cert 8 x (ScanSaved x) := by
  apply Cert.atPc pc
  slot_step ip208510 with [sp]
  · slot_guard [sp]
  slot_step ip208511 with [sp]
  slot_step ip208514 with [sp]
  · slot_guard [sp]
  slot_step ip208516 with [sp]
  · slot_guard [sp]
  slot_step ip208518 with [sp]
  · slot_guard [sp]
  slot_step ip20851a with [sp]
  · slot_guard [sp]
  slot_step ip20851c with [sp]
  · slot_guard [sp]
  slot_step ip20851d with [sp]
  apply Cert.done
  exact ⟨rfl,by simp,by simp,by simp [scanSave]⟩

structure ScanReady (x y : View) : Prop where
  pc : y.pc = 0x208530
  sp : y.regs[4] = 0x123fed0
  bp : y.regs[5] = 0x123ff10
  base : y.regs[6] = scanBase x.ram
  count : y.regs[12] = 0
  ram : y.ram = scanStack x

theorem scan_seed (h : ScanSaved x y) : Cert 4 y (ScanReady x) := by
  have rd : memLoad y.ram 0x20d1f0 32 = memLoad x.ram 0x20d1f0 32 := by
    rw [h.ram]
    direct_readback [scanSave]
  apply Cert.atPc h.pc
  slot_step ip208521 with []
  · exact currentSlot.mono fun _ hp => hp.input
  slot_step ip208527 with []
  slot_step ip208529 with [Direct.PrepCert.Form.xor32X]
  slot_step ip20852c with [h.bp]
  · slot_guard [h.bp]
  apply Cert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.bp,?_,by simp,?_⟩
  · simp [scanBase]
    exact congrArg (fun v : BitVec 32 => (v + 1).setWidth 64) rd
  · simp [scanStack,scanBase]
    change memStore y.ram 0x123fee0 (scanBase y.ram) =
      memStore (scanSave x) 0x123fee0 (scanBase x.ram)
    rw [scanBase,scanBase,rd,h.ram]

theorem scan_start (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123ff18) :
    Cert 12 x (ScanReady x) :=
  (scan_enter pc sp).bind (m := 4) fun _ h => scan_seed h

def scanIndex (x : View) : Addr :=
  (((x.regs[6] + x.regs[12]).setWidth 32) &&& 15#32).setWidth 64

theorem ScanReady.first (h : ScanReady x y) (boot : memLoad x.ram 0x20d1f0 32 = 0xffffffff) :
    scanIndex y = slotNum 0 := by
  rw [scanIndex,h.base,h.count,scanBase,boot]
  rfl

theorem state_addr (i : Fin 16) : stride i + 0x20d4c0#64 = fieldAddr i 688 := by
  change stride i + (0x20d210#64 + 0x2b0) = procAddr i + 0x2b0
  rw [← BitVec.add_assoc,proc_addr]

structure Candidate (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x208546
  state : y.regs[2] = fieldAddr i 688
  idx : y.regs[13] = slotNum i
  off : y.regs[14] = stride i
  keep : KeepsRegs [2,13,14] x.regs y.regs
  ram : y.ram = x.ram

theorem scan_candidate (pc : x.pc = 0x208530) (idx : scanIndex x = slotNum i) :
    Cert 4 x (Candidate i x) := by
  simp [scanIndex] at idx
  apply Cert.atPc pc
  slot_step ip208530 with [Direct.PrepMap.lea32X,leaSpec]
  slot_step ip208534 with [Direct.UserAlloc.and32Imm8X,Direct.UserAlloc.and_value]
  slot_step ip208538 with []
  slot_step ip20853f with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [idx,slot_stride,state_addr]
  · simp [idx]
  · simp [idx,slot_stride]
  intro j hj away
  simp at away
  simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.Schedule
