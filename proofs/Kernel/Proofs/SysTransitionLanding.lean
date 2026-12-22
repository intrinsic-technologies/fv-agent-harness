import Kernel.Proofs.SysTransitionStack
import Kernel.Proofs.ScheduleRunSlotSave
import Kernel.Proofs.SysTransitionEntrySites

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def pushing (x : View) (n : Nat) (ip sp : Addr) : View :=
  ⟨ip,x.put 4 sp,x.flags,stackWords x n⟩

theorem pivot {x : View} (pc : x.pc = 0x207070) :
    Cert 3 x (fun y => y = pushing x 1 0x207080 0x123fff8) := by
  refine Cert.store64Rip ip207070 0x62a980 0x207077 (by decide +kernel) rfl pc ?_ ?_
  · slot_guard []
  slot_step ip207077 with []
  slot_step ip20707e with [Form.pushImm8]
  · slot_guard []
  apply Cert.done
  simp [pushing,View.put,stackWords,cell,stackTF,trapWord]

theorem saved_stack_pointer (x : View) :
    memLoad (stackWords x 1) 0x62a980 64 = x.regs[4] := by
  direct_readback [stackWords,cell,stackTF,trapWord]

theorem load_user_rsp (rs : Regs) (flags : Addr) (m : Ram) (v : Addr)
    (sp : rs[4] = 0x123fff8) (rd : memLoad m 0x62a980 64 = v) :
    Cert 1 ⟨0x207080,rs,flags,m⟩ (fun y =>
      y = ⟨0x207086,Vector.set rs (gprIndex 4) 0x123fff0,flags,memStore m 0x123fff0 v⟩) := by
  let t : View := ⟨0x207080,rs,flags,m⟩
  have addr : (0x207080 : Addr)+6+(0x4238fa#32).signExtend 64 = 0x62a980 := by decide +kernel
  have eff (q : Sample) : (Form.pushRip 0x4238fa).eval t q =
      ⟨0x207086,Vector.set rs (gprIndex 4) 0x123fff0,flags,.store 0x123fff0 v⟩ := by
    change Effect.mk (0x207080+6) (Vector.set rs (gprIndex 4) (rs[4]-8)) flags
      (.store (rs[4]-8) (memLoad m (0x207080+6+(0x4238fa#32).signExtend 64) 64)) = _
    rw [sp,addr,rd]
    rfl
  refine Cert.issue ip207080 rfl ?_ (fun q => ?_)
  · change Inside Inputs (0x207080+6+(0x4238fa#32).signExtend 64) 8 ∧
      Inside Workspace (rs[4]-8) 8
    rw [sp,addr]
    constructor <;> slot_guard []
  · change Cert 0 (((Form.pushRip 0x4238fa).eval t q).apply t) _
    rw [eff]
    exact .done rfl

theorem push_header (x : View) :
    Cert 6 (pushing x 1 0x207080 0x123fff8) (fun y => y = pushing x 7 0x207092 0x123ffc8) := by
  unfold pushing
  apply Cert.bind (m := 5) (load_user_rsp (x.put 4 0x123fff8) x.flags _ _ (by simp [View.put]) (saved_stack_pointer x))
  rintro _ rfl
  slot_step ip207086 with []
  · slot_guard []
  slot_step ip207088 with [Form.pushImm8]
  · slot_guard []
  slot_step ip20708a with []
  · slot_guard []
  slot_step ip20708b with [Form.pushImm8]
  · slot_guard []
  slot_step ip20708d with [Form.pushImm32]
  · slot_guard []
  apply Cert.done
  simp [stackWords,cell,stackTF,trapWord]

theorem save_header {x : View} (pc : x.pc = 0x207070) :
    Cert 9 x (fun y => y = pushing x 7 0x207092 0x123ffc8) :=
  (pivot pc).bind (m := 6) fun _ eq => eq.symm ▸ push_header x

theorem save_low (x : View) :
    Cert 7 (pushing x 7 0x207092 0x123ffc8)
      (fun y => y = pushing x 14 0x207099 0x123ff90) := by
  unfold pushing
  slot_step ip207092 with []
  · slot_guard []
  slot_step ip207093 with []
  · slot_guard []
  slot_step ip207094 with []
  · slot_guard []
  slot_step ip207095 with []
  · slot_guard []
  slot_step ip207096 with []
  · slot_guard []
  slot_step ip207097 with []
  · slot_guard []
  slot_step ip207098 with []
  · slot_guard []
  apply Cert.done
  simp [stackWords,cell,stackTF,trapWord]

structure AtDispatch (x y : View) : Prop where
  pc : y.pc = 0x200c70
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = stackTF
  keep : KeepsRegs [4,7] x.regs y.regs
  flags : y.flags = Runtime.setSlice x.flags 10 1 0
  mem : y.ram = dispatchStack x

theorem save_high (x : View) :
    Cert 11 (pushing x 14 0x207099 0x123ff90) (AtDispatch x) := by
  unfold pushing
  slot_step ip207099 with []
  · slot_guard []
  slot_step ip20709b with []
  · slot_guard []
  slot_step ip20709d with []
  · slot_guard []
  slot_step ip20709f with []
  · slot_guard []
  slot_step ip2070a1 with []
  · slot_guard []
  slot_step ip2070a3 with []
  · slot_guard []
  slot_step ip2070a5 with []
  · slot_guard []
  slot_step ip2070a7 with []
  · slot_guard []
  slot_step ip2070a9 with [Form.cld]
  slot_step ip2070aa with []
  refine Cert.call ip2070ad 0x200c70 0x2070b2 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp [stackTF]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [dispatchStack,stackWords,cell,stackTF,trapWord]

theorem syscall_entry {x : View} (pc : x.pc = 0x207070) : Cert 27 x (AtDispatch x) := by
  apply Cert.bind (m := 18) (save_header pc)
  rintro _ rfl
  apply Cert.bind (m := 11) (save_low x)
  rintro _ rfl
  exact save_high x

theorem AtDispatch.words {x y : View} (h : AtDispatch x y) (j : Nat) (small : j < 22) :
    WordAt y.ram (cell stackTF j) (trapWord x.regs j) :=
  h.mem.symm ▸ dispatch_word x j small

theorem AtDispatch.ret {x y : View} (h : AtDispatch x y) :
    WordAt y.ram 0x123ff48 0x2070b2 := by
  rw [h.mem]
  exact WordAt.write _ _ _

theorem AtDispatch.frame {x y : View} (h : AtDispatch x y) :
    Frame OutsideEntry x.ram y.ram := h.mem.symm ▸ dispatch_frame x

theorem to_exit {x : View} (pc : x.pc = 0x2070b2) :
    Cert 1 x (fun y => y = {x with pc := 0x2070b7}) :=
  Cert.jump ip2070b2 0x2070b7 (by decide +kernel) (by decide) pc (.done rfl)

end Kernel.Proofs.Direct.SlotModel.SysTransition
