import Kernel.Proofs.ScheduleRunRetryDecision
import Kernel.Proofs.ScheduleRunRetryValue

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Dispatch
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RetryStack slotNum)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x y z : View} {first n : Nat} {ret ip ip' : Addr} {idle : Bool}

theorem seed_addr (idle : Bool) :
    scanBP idle + 0xffffffffffffffd0#64 = scanTop idle + 16 := by cases idle <;> rfl

structure Rechecked (idle : Bool) (first n : Nat) (ret ip : Addr) (x : View) : Prop
    extends RetryFrame idle first n ret x where
  pc : x.pc = ip
  sp : x.regs[4] = scanTop idle
  base : x.regs[6] = bump first
  state : x.regs[2] = fieldAddr (roundSlot first n) 688

theorem Rechecked.after (h : Rechecked idle first n ret ip x) (pc : y.pc = ip')
    (keep : KeepsRegs [1] x.regs y.regs) (fr : Frame (RetryStack (retrySp idle)) x.ram y.ram) :
    Rechecked idle first n ret ip' y := by
  have stored := h.toRetryFrame.after fr fun j hj mem =>
    keep j hj (by simp at mem ⊢; omega)
  exact ⟨stored,pc,(keep 4 (by decide) (by decide)).trans h.sp,
    (keep 6 (by decide) (by decide)).trans h.base,(keep 2 (by decide) (by decide)).trans h.state⟩

theorem Rechecked.matched (h : Rechecked idle first n ret ip x) (mt : Matches x y) :
    Rechecked idle first n ret ip y :=
  h.after (mt.pc.trans h.pc) (fun _ _ _ => by rw [mt.regs])
    (mt.mem.mono fun _ hp => RetryStack.input (retrySp.choice idle) hp)

theorem retry_read (h : RetryFrame idle first n ret x)
    (pc : x.pc = 0x2085c2) (sp : x.regs[4] = scanTop idle) :
    Registry.PC.Journal.Cert 4 x (fun y =>
      Rechecked idle first n ret
        (if stateWord x.ram (roundSlot first n) = 2 then 0x2085d4 else 0x2085f0) y ∧
      y.regs[0] = x.regs[0] ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ DwordCompare.ip2085c2 rfl unchanged) with
    [Direct.DwordCompare.imm8X,Direct.DwordCompare.loadFlags,h.off,state_addr]
  · exact (field_workspace _ (off := 688) (n := 4) (by decide)).mono fun _ hp => .inl hp
  slot_avoid_step (mark _ _ ip2085ca rfl unchanged) with [h.bp,seed_addr]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  slot_avoid_step (mark _ _ ip2085ce rfl unchanged) with [h.bp,spill.addr]
  · cases idle <;> simp [spill,scanTop] <;> direct_bounds
  refine AvoidCert.jcc (mark _ _ ip2085d2 rfl unchanged) 0x2085f0 0x2085d4
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨h.stack,h.ptr,by simpa using h.bp,by simpa using h.count,by simpa using h.idx,
    by simpa using h.off⟩,?_,by simpa using sp,by simpa using h.stack.seed,
    by simpa using h.ptr⟩,by simp,rfl⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec (stateWord x.ram (roundSlot first n)) 2).store x.flags))
      then (0x2085f0 : Addr) else 0x2085d4) = _
  rw [StatusFlags.ofRFLAGS_store,SysTransition.ne_choice]
  rfl

def retryCheckCost (m : Ram) (v : Fin 16) : Nat := if stateWord m v = 2 then 7 else 4

def retryWrite (m : Ram) (v : Fin 16) (result : Addr) : Prop :=
  stateWord m v = 2 ∧ result ≠ kBlock

instance (m : Ram) (v : Fin 16) (result : Addr) : Decidable (retryWrite m v result) := by
  unfold retryWrite
  infer_instance

theorem retry_checked (h : RetryFrame idle first n ret x)
    (pc : x.pc = 0x2085c2) (sp : x.regs[4] = scanTop idle) :
    Registry.PC.Journal.Cert (retryCheckCost x.ram (roundSlot first n)) x (fun y =>
      Rechecked idle first n ret
        (if retryWrite x.ram (roundSlot first n) x.regs[0] then 0x2085e3 else 0x2085f0) y ∧
      y.regs[0] = x.regs[0] ∧ y.ram = x.ram) := by
  have rd := retry_read h pc sp
  unfold retryCheckCost
  by_cases block : stateWord x.ram (roundSlot first n) = 2
  · rw [ite_eq_left block] at rd ⊢
    apply Registry.PC.Journal.Cert.bind (m := 3) rd
    rintro y ⟨r,val,mem⟩
    apply Registry.PC.Journal.Cert.weaken (retry_compare r.pc)
    rintro z ⟨jump,keep,same⟩
    rw [val] at jump
    refine ⟨r.after ?_ keep (by rw [same]; exact Frame.refl _),
      (keep 0 (by decide) (by decide)).trans val,same.trans mem⟩
    by_cases still : x.regs[0] = kBlock <;> simpa [retryWrite,block,still] using jump
  rw [ite_eq_right block] at rd ⊢
  rw [ite_eq_right (show ¬retryWrite x.ram (roundSlot first n) x.regs[0] from fun w => block w.1)]
  exact rd

end Kernel.Proofs.Direct.SlotModel.Schedule
