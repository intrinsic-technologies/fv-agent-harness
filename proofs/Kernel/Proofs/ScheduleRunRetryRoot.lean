import Kernel.Proofs.ScheduleRunRetryDecision

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum RetryStack Retry)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y : View} {idle : Bool} {first n : Nat} {ret : Addr} {m : Ram}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {a b c : PlatformState}

theorem retry_push_stack (idle : Bool) (m : Ram) (value : Addr) :
    Frame (RetryStack (retrySp idle)) m (memStore m (retrySp idle) value) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by cases idle <;> decide) ?_
  rintro p ⟨lo,_⟩ _ hi
  omega

theorem retry_push_frame (idle : Bool) (m : Ram) (value : Addr) :
    Frame (RetryOutside idle) m (memStore m (retrySp idle) value) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by cases idle <;> decide) ?_
  rintro p ⟨_,out⟩ lo hi
  exact out ⟨lo,by omega⟩

structure RetryRoot (idle : Bool) (first n : Nat) (ret : Addr)
    (y : View) : Prop extends RetryFrame idle first n ret y where
  pc : y.pc = 0x2074ec
  sp : y.regs[4] = retrySp idle
  src : y.regs[7] = root (some 0)
  bit : y.regs[15].setWidth 8 = 1
  word : memLoad y.ram (retrySp idle) 64 = 0x20857e

theorem RetryRoot.matched (r : RetryRoot idle first n ret x) (mt : Matches x y) :
    RetryRoot idle first n ret y := by
  have stack : Inside Inputs (retrySp idle) 8 := by cases idle <;> simp [retrySp] <;> direct_bounds
  exact ⟨r.toRetryFrame.matched mt,mt.pc.trans r.pc,by rw [mt.regs,r.sp],
    by rw [mt.regs,r.src],by rw [mt.regs,r.bit],(mt.mem.load (n := 64) stack).trans r.word⟩

theorem retry_call (pc : x.pc = 0x208572) (sp : x.regs[4] = scanTop idle)
    (pml4 : memLoad x.ram (fieldAddr 0 728) 64 = root (some 0)) :
    Registry.PC.Journal.Cert 2 x (fun y => y.pc = 0x2074ec ∧ y.regs[4] = retrySp idle ∧
      y.regs[7] = root (some 0) ∧ KeepsRegs [4,7] x.regs y.regs ∧
      y.ram = memStore x.ram (retrySp idle) 0x20857e#64) := by
  have load : memLoad x.ram 0x20d4e8 64 = root (some 0) := pml4
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip208572 rfl unchanged) with [load]
  · exact (RetryOutside.root idle).mono fun _ hp => hp.1
  refine AvoidCert.call (mark _ _ ip208579 rfl unchanged) 0x2074ec 0x20857e
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · cases idle <;> slot_guard [sp,scanTop]
  · apply Registry.PC.Journal.above <;> simp [sp] <;> cases idle <;> decide
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp]; exact retrySp.sub idle,by simp; exact load,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  simp [sp]
  cases idle <;> rfl

theorem retry_root (h : RetryDecision idle first n ret true x)
    (pml4 : memLoad x.ram (fieldAddr 0 728) 64 = root (some 0)) :
    Registry.PC.Journal.Cert 2 x (fun y =>
      RetryRoot idle first n ret y ∧ Frame (RetryOutside idle) x.ram y.ram) := by
  apply Registry.PC.Journal.Cert.weaken (retry_call h.pc h.top pml4)
  rintro y ⟨pc,sp,src,keep,mem⟩
  have fr : Frame (RetryStack (retrySp idle)) x.ram y.ram :=
    by rw [mem]; exact retry_push_stack _ _ _
  have ctx : RetryFrame idle first n ret y := by
    apply h.toRetryFrame.after fr
    intro j hj member
    exact keep j hj (by simp at member ⊢; omega)
  exact ⟨⟨ctx,pc,sp,src,by rw [keep 15 (by decide) (by decide)]; exact h.bit,
    by rw [mem]; exact word64_at _ _ _⟩,by rw [mem]; exact retry_push_frame _ _ _⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
