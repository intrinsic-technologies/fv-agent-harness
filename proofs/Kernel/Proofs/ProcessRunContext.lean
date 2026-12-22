import Kernel.Proofs.ProcessRunContextSites
import Kernel.Proofs.UserAllocRunBounds
import Kernel.Proofs.ProcessRunCopyCalls

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkStart brkCur)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip201550
slot_rule ProcessRun.ip201558
slot_rule ProcessRun.ip20155f
slot_rule ProcessRun.ip201567
slot_rule ProcessRun.ip20156e
slot_rule ProcessRun.ip201576
slot_rule ProcessRun.ip20157d
slot_rule ProcessRun.ip201585

variable {p c : Fin 16} {x y : View} {rs : Regs} {m n : Ram}

def contextRam (m : Ram) (p c : Fin 16) :=
  let r := memStore m (fieldAddr c 728) (c6iMetalLayout.slotPml4 c)
  let r := memStore r (fieldAddr c 736) (memLoad r (fieldAddr p 736) 64)
  let r := memStore r (fieldAddr c 744) (memLoad r (fieldAddr p 744) 64)
  let r := memStore r (fieldAddr c 752) (memLoad r (fieldAddr p 752) 64)
  memStore r (fieldAddr c 768) 0#64

def outsideContext (c : Fin 16) (a : Addr) :=
  ¬ Window (0x20d210 + 912*c.val + 728) 32 a ∧
  ¬ Window (0x20d210 + 912*c.val + 768) 8 a

theorem context_frame (m : Ram) (p c : Fin 16) :
    Frame (outsideContext c) m (contextRam m p c) := by
  unfold contextRam
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => rw [field_nat _ (by decide)]; omega
       case refine_3 =>
         intro q h lo hi
         rw [field_nat _ (by decide)] at lo hi
         unfold outsideContext Window at h
         omega)

structure ContextWords (m : Ram) (p c : Fin 16) (n : Ram) : Prop where
  root : memLoad n (fieldAddr c 728) 64 = c6iMetalLayout.slotPml4 c
  fs : memLoad n (fieldAddr c 736) 64 = memLoad m (fieldAddr p 736) 64
  start : brkStart n c = brkStart m p
  cur : brkCur n c = brkCur m p
  pages : memLoad n (fieldAddr c 760) 64 = memLoad m (fieldAddr c 760) 64
  clear : memLoad n (fieldAddr c 768) 64 = 0

theorem context_words (m : Ram) (p c : Fin 16) :
    ContextWords m p c (contextRam m p c) := by
  constructor
  all_goals
    simp (disch := first | decide +kernel |
      (unfold Separate; rw [field_nat _ (by decide),field_nat _ (by decide)]; omega))
      only [brkStart,brkCur,contextRam,word64_at,read_past]
  all_goals rfl

structure Installed (rs : Regs) (p c : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201591
  sp : y.regs[4] = 0x123fef0
  regs : ForkLocals rs p c y.regs
  ram : y.ram = contextRam x.ram p c

theorem fork_install (pc : x.pc = 0x201550) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (root : x.regs[0] = c6iMetalLayout.slotPml4 c) :
    Cert 8 x (Installed rs p c x) := by
  have r728 : forkOff c.val + 0x20d4e8#64 = fieldAddr c 728 := ProcRecovery.fork_field c 728
  have r736 : forkOff c.val + 0x20d4f0#64 = fieldAddr c 736 := ProcRecovery.fork_field c 736
  have r744 : forkOff c.val + 0x20d4f8#64 = fieldAddr c 744 := ProcRecovery.fork_field c 744
  have r752 : forkOff c.val + 0x20d500#64 = fieldAddr c 752 := ProcRecovery.fork_field c 752
  have r768 : forkOff c.val + 0x20d510#64 = fieldAddr c 768 := ProcRecovery.fork_field c 768
  apply Cert.atPc pc
  slot_step ip201550 with [root,a.idx,r728]
  · exact proc_write c (off := 728) (n := 8) (by decide)
  slot_step ip201558 with [a.parent]
  · exact proc_input p (off := 736) (n := 8) (by decide)
  slot_step ip20155f with [a.idx,r736]
  · exact proc_write c (off := 736) (n := 8) (by decide)
  slot_step ip201567 with [a.parent]
  · exact proc_input p (off := 744) (n := 8) (by decide)
  slot_step ip20156e with [a.idx,r744]
  · exact proc_write c (off := 744) (n := 8) (by decide)
  slot_step ip201576 with [a.parent]
  · exact proc_input p (off := 752) (n := 8) (by decide)
  slot_step ip20157d with [a.idx,r752]
  · exact proc_write c (off := 752) (n := 8) (by decide)
  slot_step ip201585 with [a.idx,r768]
  · exact proc_write c (off := 768) (n := 8) (by decide)
  apply Cert.done
  refine ⟨rfl,by simpa using sp,a.keep ?_,rfl⟩
  intro j hj free
  have h0 : 0 ≠ j := fun e => free (by simp [e])
  simp [h0]

theorem Installed.frame (h : Installed rs p c x y) : Frame (outsideContext c) x.ram y.ram :=
  h.ram.symm ▸ context_frame x.ram p c

theorem Installed.roles (h : Installed rs p c x y) : Frame RoleBytes x.ram y.ram := by
  apply h.frame.mono
  rintro q ⟨i,hq⟩
  unfold Window at hq
  unfold outsideContext Window
  by_cases same : i.val = c.val <;> constructor <;> omega

theorem Installed.stack (h : Installed rs p c x y) : Frame (Window 0x123fef0 48) x.ram y.ram := by
  apply h.frame.mono
  intro q hq
  unfold Window at hq
  unfold outsideContext Window
  constructor <;> omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
