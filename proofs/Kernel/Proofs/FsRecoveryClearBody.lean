import Kernel.Proofs.FsRecoveryClearBalance
import Kernel.Proofs.FsRecoverySlotFork
import Kernel.Proofs.FsRecoveryCloseAllSites
import Kernel.Proofs.FsRecoveryCloseExecSites

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr flag_addr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {execOnly : Bool}

def startPc (execOnly : Bool) : Addr := if execOnly then 0x202310 else 0x2022c0
def loopPc (execOnly : Bool) : Addr := if execOnly then 0x202329 else 0x2022d9
def clearPc (execOnly : Bool) : Addr := if execOnly then 0x202334 else 0x2022d9
def decPc (execOnly : Bool) : Addr := if execOnly then 0x202355 else 0x2022fa
def backPc (execOnly : Bool) : Addr := if execOnly then 0x20235c else 0x202301
def nextPc (execOnly : Bool) : Addr := if execOnly then 0x202320 else 0x2022d0
def endPc (execOnly : Bool) : Addr := if execOnly then 0x20235e else 0x202303
def loopHead (execOnly : Bool) (k : Nat) := if k = 32 then endPc execOnly else loopPc execOnly

def skip (execOnly : Bool) (m : Ram) (i : Fin 16) (d : Fin 32) : Prop :=
  execOnly = true ∧ flags m i d &&& 3 = 0

instance (execOnly : Bool) (m : Ram) (i : Fin 16) (d : Fin 32) :
    Decidable (skip execOnly m i d) := by unfold skip; infer_instance

theorem select (pc : x.pc = loopPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Cert (if execOnly then 2 else 0) x (fun y =>
      y.pc = (if skip execOnly x.ram i d then nextPc execOnly else clearPc execOnly) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  cases execOnly
  · exact .done ⟨pc,rfl,rfl⟩
  · apply Cert.atPc (pc := 0x202329) pc
    slot_step Form16.ip202329 with [Direct.FsRecovery.Form16.test8,ptr,idx,flag_addr]
    · exact ((Fork.slot i d).sub 2 1 (by decide)).mono fun _ => Workspace.input
    refine Cert.jcc ip202332 0x202320 0x202334 (by decide +kernel) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    apply Cert.done
    refine ⟨?_,rfl,rfl⟩
    change (if flags x.ram i d &&& 3 == 0 then (0x202320 : Addr) else 0x202334) = _
    simp [skip,nextPc,clearPc]

theorem handle_low (v : BitVec 16) : (v.setWidth 64).setWidth 32 = v.setWidth 32 := by
  bv_kernel

theorem handle_test (af : Bool) (v : BitVec 16) :
    condHolds 4#4 (testSpec af (v.setWidth 32) (v.setWidth 32)) = true ↔ v = 0 := by
  change ((v.setWidth 32 &&& v.setWidth 32) == 0) = true ↔ v = 0
  rw [BitVec.and_self,beq_iff_eq]
  bv_kernel

structure Cleared (x : View) (execOnly : Bool) (i : Fin 16) (d : Fin 32) (y : View) : Prop where
  pc : y.pc = if handle x.ram i d = 0 then nextPc execOnly else decPc execOnly
  arg : y.regs[7] = (handle x.ram i d).setWidth 64
  keep : KeepsRegs [7] x.regs y.regs
  ram : y.ram = clear x.ram i d

theorem clear_all_body (pc : x.pc = clearPc false) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) : Cert 5 x (Cleared x false i d) := by
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  apply Cert.atPc (pc := 0x2022d9) pc
  slot_step ip2022d9 with [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,ptr,idx,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_step ip2022e2 with [storeImm16X,ptr,idx,slot_addr]
  · exact half
  slot_step ip2022ed with [ptr,idx,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  slot_step ip2022f6 with [Direct.PrepMap.test32,handle_low]
  refine Cert.jcc ip2022f8 0x2022d0 0x2022fa (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_⟩
  · apply ite_congr
    · exact propext (handle_test _ (handle x.ram i d))
    · intro; rfl
    · intro; rfl
  · simp [handle]
  · intro k hk free
    have ne : 7 ≠ k := fun e => free (by simp [e])
    simp [ne]
  · rfl

theorem clear_exec_body (pc : x.pc = clearPc true) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) : Cert 5 x (Cleared x true i d) := by
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  apply Cert.atPc (pc := 0x202334) pc
  slot_step Form16.ip202334 with [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,ptr,idx,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_step ip20233d with [storeImm16X,ptr,idx,slot_addr]
  · exact half
  slot_step ip202348 with [ptr,idx,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  slot_step ip202351 with [Direct.PrepMap.test32,handle_low]
  refine Cert.jcc ip202353 0x202320 0x202355 (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_⟩
  · apply ite_congr
    · exact propext (handle_test _ (handle x.ram i d))
    · intro; rfl
    · intro; rfl
  · simp [handle]
  · intro k hk free
    have ne : 7 ≠ k := fun e => free (by simp [e])
    simp [ne]
  · rfl

theorem clear_body (pc : x.pc = clearPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) : Cert 5 x (Cleared x execOnly i d) := by
  cases execOnly
  · exact clear_all_body pc ptr idx
  · exact clear_exec_body pc ptr idx

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
