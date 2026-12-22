import Kernel.Proofs.ProcessRunCopyCalls
import Kernel.Proofs.FamilyForkTameLeaves

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)

macro "tame_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (slot_avoid_step (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ $site rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
     with [$facts,*]
   all_goals try direct_regs [Kernel.Proofs.Direct.Form.subImm8,Kernel.Proofs.Direct.Form.imm32X,
     Kernel.Proofs.Direct.Form.mulImm32,Kernel.Proofs.Direct.Form.shiftCL,
     Kernel.Proofs.Direct.Form.sub_value,Kernel.Proofs.Direct.Form.mul_value,
     Form.store8X,Form.store8,Direct.Form.read8,Direct.Form.rom8,Direct.Form.nop2,Direct.Form.cmp64,
     Form.store32X,Form.store32,Form.storeImm,Form.storeImm8,Form.storeImm32,$facts,*]
   all_goals try exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide)))
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)

section
open Kernel.Proofs.Direct.UserImage (Pushed Counted savedArgs counter counter_nat size_input args_frame mapped regMem64 size_address tooMany noMem Passing nested restores Restoring countedRam counted_stack)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}
open Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
variable {z : View}

theorem counterKept (d : Fin 16) (v : Addr) :
    Avoids Kernel.Proofs.Direct.SlotModel.ForkTame.ForkSet (Write.store (counter d) v).journal := by
  have lo := counter_nat d
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp ((⟨j,h⟩ | ⟨j,h⟩ | h) | h | passive)
    · unfold Window at hp h
      by_cases eq : d.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : d.val = j.val <;> omega
    · unfold Window at hp
      omega
    · unfold Window at hp h
      omega
    · have := passive.zone
      unfold Window at hp
      omega

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.push_args (h : Kernel.Proofs.Direct.UserImage.Caller s d x) : Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 6 x (Pushed s d x) := by
  have sp : x.regs[4] = 0x123fee8#64 := h.sp
  apply AvoidCert.atPc h.pc
  tame_step ip205760 with [sp]
  · slot_guard [sp]
  tame_step ip205761 with [sp]
  tame_step ip205764 with [sp]
  · slot_guard [sp]
  tame_step ip205766 with [sp]
  · slot_guard [sp]
  tame_step ip205768 with [sp]
  · slot_guard [sp]
  tame_step ip205769 with [sp]
  · slot_guard [sp]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [h.dst,h.src,savedArgs,entryAddr,ProcessRun.lm]

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.update_count (pc : z.pc = 0x2057c9) (src : z.regs[15] = entryAddr s)
    (dst : z.regs[14] = entryAddr d) (sp : z.regs[4] = 0x123fec0)
    (r12 : z.regs[12] = x.regs[12]) (r13 : z.regs[13] = x.regs[13])
    (stack : Frame restores (savedArgs x) z.ram) (same : mapped z.ram s = mapped x.ram s) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 z (fun y => Restoring x 0 y ∧ y.ram = countedRam s d x.ram z.ram) := by
  have input : Inside Inputs (entryAddr s + 0x2f8#64) 8 :=
    (counter_workspace s).mono fun _ => Workspace.input
  have output : Inside Workspace (entryAddr d + 0x2f8#64) 8 := counter_workspace d
  have get : memLoad z.ram (entryAddr s + 0x2f8#64) 64 = mapped x.ram s := same
  apply AvoidCert.atPc pc
  tame_step ip2057c9 with [src,get]
  · slot_guard []
  tame_step ip2057d0 with []
  · slot_guard [dst]
  · first
    | exact counterKept d _
    | (rw [dst]; exact counterKept d _)
    | (simp only [dst]; exact counterKept d _)
  tame_step ip2057d7 with []
  apply AvoidCert.done
  have eq := stack.trans (counted_stack s d x.ram z.ram)
  refine ⟨⟨rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp
  · simp [r12]
  · simp [r13]
  · simp [dst]; exact eq
  · simp [dst,countedRam,counter]

end

section
open Kernel.Proofs.Direct.UserImage (Scanned Fits Tables stored stored_layout layout_saved layout_pointers pointers Begin savedSmall small)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.setup_tables (h : Kernel.Proofs.Direct.UserImage.Entry s d x) (pre : Scanned s d x y) (fit : Fits x.ram s d) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 16 y (Tables s d x) := by
  have rootIn := SlotInit.slot_input d
  have baseIn := UserMap.field_inputs (a := 0x20d020#64) d (by decide) (by decide)
  have layout := stored_layout (x := x) h.layout
  have root : memLoad (memStore (stored x) 0x123fe70#64 (table s 35))
      (0x20d120#64 + BitVec.ofNat 64 (8*d.val)) 64 = c6iMetalLayout.slotPml4 d :=
    ((layout_saved layout s).slot d).read
  have base : memLoad (memStore (memStore (stored x) 0x123fe70#64 (table s 35))
      0x123fe80#64 (c6iMetalLayout.slotPml4 d))
      (0x20d020#64 + BitVec.ofNat 64 (8*d.val)) 64 = c6iMetalLayout.slotBase d :=
    ((layout_pointers layout s d).base d).read
  have lowS := SlotInit.high s (p := 3) (by decide)
  have lowD := SlotInit.high d (p := 3) (by decide)
  simp [table] at lowS lowD
  apply AvoidCert.atPc (pre.pass fit)
  tame_step ip20bc02 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  · slot_guard [pre.bp]
  tame_step ip20bc06 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc0e with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc11 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc15 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc18 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc1b with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc1f with [pre.index,SlotInit.slot_add,root,lowD]
  · slot_guard [pre.index,SlotInit.slot_add]
  tame_step ip20bc27 with [pre.index,SlotInit.slot_add,root,lowD]
  tame_step ip20bc2e with [pre.index,SlotInit.slot_add,root,lowD]
  tame_step ip20bc31 with [pre.index,SlotInit.slot_add,root,lowD]
  tame_step ip20bc35 with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  · slot_guard [pre.bp]
  tame_step ip20bc39 with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc3d with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc40 with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  tame_step ip20bc44 with [pre.bp,pre.index,UserMap.base_address,base]
  · slot_guard [pre.index,UserMap.base_address]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [pre.sp,pre.bp,pre.src,pointers,table]

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Tables.beginLoop (t : Tables s d x y) : Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 y (Begin s d x) := by
  apply AvoidCert.atPc t.pc
  tame_step ip20bc4c with [PrepCert.Form.xor32X]
  tame_step ip20bc4f with [t.bp]
  · slot_guard [t.bp]
  refine AvoidCert.jump (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bc53 rfl Kernel.Proofs.Registry.PC.Mx.unchanged) 0x20bc73 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [t.sp,t.bp,t.base,t.src,t.dst,t.limit,t.mem,savedSmall,small,bump]

end

section
open Kernel.Proofs.Direct.UserImage (Saved Unwind LeavesReturned stored pop_sites)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.save (pc : x.pc = 0x20bb72) (sp : x.regs[4] = 0x123feb8#64) : Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 8 x (Saved x) := by
  apply AvoidCert.atPc pc
  tame_step ip20bb72 with [sp]
  · slot_guard [sp]
  tame_step ip20bb73 with [sp]
  tame_step ip20bb76 with [sp]
  · slot_guard [sp]
  tame_step ip20bb78 with [sp]
  · slot_guard [sp]
  tame_step ip20bb7a with [sp]
  · slot_guard [sp]
  tame_step ip20bb7c with [sp]
  · slot_guard [sp]
  tame_step ip20bb7e with [sp]
  · slot_guard [sp]
  tame_step ip20bb7f with [sp]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]
  · rfl

end

section
open Kernel.Proofs.Direct.UserImage (SmallLoop LargeRegs savedLarge small_words large)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.SmallLoop.setup (h : SmallLoop s d x 16384 y) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 15 y (fun z => z.pc = 0x20bd03 ∧ LargeRegs s d 0 z ∧ z.ram = savedLarge s d y.ram) := by
  have pc : y.pc = 0x20bca9 := h.pc
  have bp : y.regs[5] = 0x123feb0#64 := h.bp
  obtain ⟨root,base,src⟩ := small_words h.progress.stack
  have low := SlotInit.high d (p := 35) (by decide)
  simp [table] at low
  have start : c6iMetalLayout.slotBase d + 0x4000000#64 = large d 0 := rfl
  have rd : memLoad (memStore y.ram 0x123fe78#64 (large d 0)) 0x123fe70#64 64 = table s 35 := by
    rw [read_past _ _ _ _ _ (by decide),src]
  apply AvoidCert.atPc pc
  tame_step ip20bca9 with [bp,root,low,SlotInit.shr_z]
  · slot_guard []
  tame_step ip20bcad with [bp,root,low,SlotInit.shr_z]
  tame_step ip20bcb4 with [bp,root,low,SlotInit.shr_z]
  tame_step ip20bcb7 with [bp,root,low,SlotInit.shr_z]
  tame_step ip20bcbb with [bp,root,low,SlotInit.shr_z]
  tame_step ip20bcc5 with [bp,root,low,SlotInit.shr_z]
  tame_step ip20bccd with [bp,root,low,SlotInit.shr_z]
  tame_step ip20bcd1 with [bp,base,start]
  · slot_guard []
  tame_step ip20bcd5 with [bp,base,start]
  tame_step ip20bcdc with [bp,base,start]
  · slot_guard []
  tame_step ip20bce0 with [bp,base,start]
  tame_step ip20bce2 with [bp,rd,h.limit]
  · slot_guard []
  tame_step ip20bce6 with [bp,rd,h.limit]
  · slot_guard []
  tame_step ip20bcea with [bp,rd,h.limit]
  · slot_guard []
  refine AvoidCert.jump (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bcee rfl Kernel.Proofs.Registry.PC.Mx.unchanged) 0x20bd03 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [bp,h.sp,h.limit,bump,savedLarge,table]

end

end UserImage

namespace ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
variable {rs : Regs} {p c : Fin 16} {x y : View} {m : Ram}

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.fork_image_call (pc : x.pc = 0x20148c) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 x (fun y => ForkCall rs p c x.ram 0x205760 0x201497 (entryAddr c) y ∧
        y.regs[6] = entryAddr p) := by
  apply AvoidCert.atPc pc
  tame_step ip20148c with [a.child]
  tame_step ip20148f with [a.parent]
  refine AvoidCert.call (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip201492 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x205760 0x201497 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · first
    | (direct_regs [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (direct_normalize; simp only [sp]; exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
    | (have e : x.sp = 0x123fef0 := sp
       simp only [e]
       exact Kernel.Proofs.Direct.SlotModel.ForkTame.above (by decide) (by decide))
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simp,a.keep ?_,by simp [sp],?_⟩,by simp⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp,word64_at]

end ProcessRun
end Kernel.Proofs.Direct.SlotModel
