import Kernel.Proofs.UserImageRunSlotSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (Pushed Counted savedArgs counter counter_nat size_input args_frame mapped regMem64 size_address tooMany noMem Passing nested restores Restoring countedRam counted_stack)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

open Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
variable {z : View}

theorem counter_workspace (s : Fin 16) : Inside Workspace (counter s) 8 := by
  have := counter_nat s
  exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩

theorem push_args (h : Kernel.Proofs.Direct.UserImage.Caller s d x) : Cert 6 x (Pushed s d x) := by
  have sp : x.regs[4] = 0x123fee8#64 := h.sp
  apply Cert.atPc h.pc
  slot_step ip205760 with [sp]
  · slot_guard [sp]
  slot_step ip205761 with [sp]
  slot_step ip205764 with [sp]
  · slot_guard [sp]
  slot_step ip205766 with [sp]
  · slot_guard [sp]
  slot_step ip205768 with [sp]
  · slot_guard [sp]
  slot_step ip205769 with [sp]
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [h.dst,h.src,savedArgs,entryAddr,ProcessRun.lm]

theorem count_guard (h : Kernel.Proofs.Direct.UserImage.Caller s d x) (p : Pushed s d x y) :
    Cert 13 y (Counted s d x) := by
  have low := SlotInit.move_low (k := d.val) (by omega)
  have sizeIn := size_input d
  have layout := h.layout.frame ((args_frame x).mono (Q := UserMap.layoutArea) (by
    intro q hq
    unfold UserMap.layoutArea Window at hq
    unfold Window; omega))
  have size : memLoad y.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*d.val)) 64 =
      bump (c6iMetalLayout.slotSize d) := by
    rw [p.mem]
    exact (layout.size d).read
  have input : Inside Inputs (Transport.proc KernelLinkMap.pinned s + 0x2f8#64) 8 :=
    (counter_workspace s).mono fun _ => Workspace.input
  have get : memLoad y.ram (Transport.proc KernelLinkMap.pinned s + 0x2f8#64) 64 =
      mapped x.ram s := by
    rw [p.mem]
    apply (args_frame x).load (a := counter s) (n := 64)
    refine ⟨(counter_workspace s).1,(counter_workspace s).2.1,?_⟩
    intro q lo hi
    have addr := counter_nat s
    unfold Window
    omega
  have shl (old : StatusFlags) (of af : Bool) (n : Nat) (v : Addr) :
      (shlSpec old of af n v).1 = v <<< n := rfl
  apply Cert.atPc p.pc
  slot_step ip20576a with []
  slot_step ip20576d with []
  slot_step ip205772 with []
  slot_step ip205775 with [UserMap.sub64,UserMap.sub_value,p.dst]
  slot_step ip205778 with [UserMap.sar64,UserMap.sar_value]
  slot_step ip20577c with [p.dst]
  slot_step ip205786 with [UserMap.imul64,UserMap.imul_value,UserMap.proc_slot64]
  slot_step ip20578a with [p.src,get]
  · slot_guard []
  slot_step ip205791 with []
  slot_step ip205795 with [PrepCert.Form.move32X,low,shl]
  slot_step ip205798 with [low]
  slot_step ip20579f with [regMem64,size_address,size]
  · exact sizeIn
  refine Cert.jcc ip2057a7 0x2057d9 0x2057a9 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,p.mem⟩
  · have ja : condHolds 7#4 (cmpSpec (mapped x.ram s <<< 12) (bump (c6iMetalLayout.slotSize d))) =
        tooMany x.ram s d := PrepParams.cmp_ja _ _
    exact congrArg (fun b : Bool => if b then 0x2057d9#64 else 0x2057a9#64) ja
  all_goals simp [p.sp,p.bp,p.r12,p.r13,p.src,noMem]

theorem Counted.invoke (h : Counted s d x y) (ok : tooMany x.ram s d = false) :
    Cert 7 y (Passing s d x) := by
  have pc : y.pc = 0x2057a9 := h.pc.trans (by simp [ok])
  have cx : y.regs[1] = 0x20d210#64 := h.cx
  have sp : y.regs[4] = 0x123fec0#64 := h.sp
  apply Cert.atPc pc
  slot_step ip2057a9 with []
  slot_step ip2057ac with []
  slot_step ip2057af with []
  slot_step ip2057b2 with [UserMap.sub64,UserMap.sub_value,h.src,cx,h.ax]
  slot_step ip2057b5 with [h.src]
  slot_step ip2057b9 with [UserMap.imul32Imm32,UserMap.imul_value,UserMap.proc_slot32]
  refine Cert.call ip2057bf 0x20bb40 0x2057c4 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,h.bp,h.bx,h.dst,h.r12,h.r13,h.mem,nested,entryAddr,ProcessRun.lm]

theorem update_count (pc : z.pc = 0x2057c9) (src : z.regs[15] = entryAddr s)
    (dst : z.regs[14] = entryAddr d) (sp : z.regs[4] = 0x123fec0)
    (r12 : z.regs[12] = x.regs[12]) (r13 : z.regs[13] = x.regs[13])
    (stack : Frame restores (savedArgs x) z.ram) (same : mapped z.ram s = mapped x.ram s) :
    Cert 3 z (fun y => Restoring x 0 y ∧ y.ram = countedRam s d x.ram z.ram) := by
  have input : Inside Inputs (entryAddr s + 0x2f8#64) 8 :=
    (counter_workspace s).mono fun _ => Workspace.input
  have output : Inside Workspace (entryAddr d + 0x2f8#64) 8 := counter_workspace d
  have get : memLoad z.ram (entryAddr s + 0x2f8#64) 64 = mapped x.ram s := same
  apply Cert.atPc pc
  slot_step ip2057c9 with [src,get]
  · slot_guard []
  slot_step ip2057d0 with []
  · slot_guard [dst]
  slot_step ip2057d7 with []
  apply Cert.done
  have eq := stack.trans (counted_stack s d x.ram z.ram)
  refine ⟨⟨rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp
  · simp [r12]
  · simp [r13]
  · simp [dst]; exact eq
  · simp [dst,countedRam,counter]

end UserImage

slot_rule UserImage.count
slot_rule UserImage.Restoring.restore
slot_rule UserImage.test_error
slot_rule UserImage.test_success
slot_rule UserImage.Passing.restore_error
slot_rule UserImage.Counted.reject
slot_rule UserImage.Passing.rejected
slot_rule UserImage.Passing.success

end Kernel.Proofs.Direct.SlotModel
