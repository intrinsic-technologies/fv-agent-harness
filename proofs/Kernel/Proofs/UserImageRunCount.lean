import Kernel.Proofs.UserImageRunImageForms
import Kernel.Proofs.UserImageRunCopyLeaves
import Kernel.Proofs.ProcessRunGetpid
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open ProcessRun (entryAddr fieldAddr field_workspace field_nat)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

structure Caller (s d : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x205760
  sp : x.regs[4] = 0x123fee8
  ret : memLoad x.ram 0x123fee8 64 = 0x201497
  dst : x.regs[7] = entryAddr d
  src : x.regs[6] = entryAddr s
  ne : s ≠ d
  layout : UserMap.LayoutWords x.ram
  tree : UserState.Tree x.ram s
  target : UserState.Tree x.ram d
  parent : SlotBacked x.ram s
  child : SlotBacked x.ram d

def savedArgs (x : View) := memStore (memStore (memStore (memStore (memStore
  x.ram 0x123fee0 x.regs[5]) 0x123fed8 x.regs[15]) 0x123fed0 x.regs[14])
  0x123fec8 x.regs[3]) 0x123fec0 x.regs[0]

def counter (s : Fin 16) := entryAddr s + 0x2f8#64
def mapped (m : Ram) (s : Fin 16) := memLoad m (counter s) 64
def tooMany (m : Ram) (s d : Fin 16) : Bool :=
  decide ((bump (c6iMetalLayout.slotSize d)).toNat < (mapped m s <<< 12).toNat)

structure Pushed (s d : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20576a
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123fee0
  dst : y.regs[7] = Transport.proc KernelLinkMap.pinned d
  src : y.regs[6] = Transport.proc KernelLinkMap.pinned s
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  mem : y.ram = savedArgs x

structure Counted (s d : Fin 16) (x y : View) : Prop where
  pc : y.pc = if tooMany x.ram s d then 0x2057d9 else 0x2057a9
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123fee0
  ax : y.regs[0] = Transport.proc KernelLinkMap.pinned d
  cx : y.regs[1] = 0x20d210
  bx : y.regs[3] = noMem
  dst : y.regs[7] = bump d.val
  src : y.regs[6] = Transport.proc KernelLinkMap.pinned s
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  mem : y.ram = savedArgs x

variable {s d : Fin 16} {x y : View} {m r : Ram}

theorem counter_workspace (s : Fin 16) : Inside Workspace (counter s) 8 :=
  field_workspace s (off := 760) (by decide)

theorem counter_nat (s : Fin 16) : (counter s).toNat = 0x20d210 + 912*s.val + 760 :=
  field_nat s (off := 760) (by decide)

theorem args_frame (x : View) : Frame (fun p => ¬Window 0x123fec0 40 p) x.ram (savedArgs x) := by
  direct_frame [savedArgs]

theorem push_args (h : Caller s d x) : Cert 6 x (Pushed s d x) := by
  have sp : x.regs[4] = 0x123fee8#64 := h.sp
  apply Cert.atPc h.pc
  image_wrapper_push [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [h.dst,h.src,savedArgs,entryAddr,ProcessRun.lm]

theorem count_guard (h : Caller s d x) (p : Pushed s d x y) :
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
    (counter_workspace s).mono fun _ => .inl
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
  image_wrapper_ptr []
  reg_step ip205775 with [UserMap.sub64,UserMap.sub_value,p.dst]
  reg_step ip205778 with [UserMap.sar64,UserMap.sar_value]
  image_wrapper_const [p.dst]
  reg_step ip205786 with [UserMap.imul64,UserMap.imul_value,UserMap.proc_slot64]
  image_wrapper_read [p.src,get]
  reg_step ip205795 with [PrepCert.Form.move32X,low,shl]
  image_wrapper_err [low]
  reg_step ip20579f with [regMem64,size_address,size]
  · exact sizeIn
  image_wrapper_branch []
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,p.mem⟩
  · have ja : condHolds 7#4 (cmpSpec (mapped x.ram s <<< 12) (bump (c6iMetalLayout.slotSize d))) =
        tooMany x.ram s d := PrepParams.cmp_ja _ _
    exact congrArg (fun b : Bool => if b then 0x2057d9#64 else 0x2057a9#64) ja
  all_goals simp [p.sp,p.bp,p.r12,p.r13,p.src,noMem]

theorem count (h : Caller s d x) : Cert 19 x (Counted s d x) :=
  (push_args h).bind (m := 13) fun _ p => count_guard h p

end Kernel.Proofs.Direct.UserImage
