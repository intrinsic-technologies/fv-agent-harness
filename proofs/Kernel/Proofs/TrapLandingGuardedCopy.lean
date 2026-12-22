import Kernel.Proofs.TrapLandingGuardedVector
import Kernel.Proofs.SlotModelRequest

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
open Direct.LoaderBoundary (AvoidCert)
open Debug (pushed scratch joined copied)
open Debug.Logged (standard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x : View} {v : Int} {b : PlatformState}

theorem debugArm (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8)
    (cs : memLoad x.ram 0x121ffe0 8 = 0x2b) :
    Block 3 x (fun y => y.pc = 0x207223 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  debug_log_slot Debug.ip2071f0 with [pc]
  debug_log_ist Debug.ip2071f1 with [sp]
  · ist_guard
  refine AvoidCert.jcc (standard Debug.ip2071f6 (fun _ => rfl)) 0x207223 0x2071f8
    (by decide) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  try direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 8 = 0x2b#8 from cs]
  rfl

theorem copy (pc : x.pc = 0x207223) :
    Block 12 (pushed x) (fun y => y = joined x) := by
  unfold pushed scratch
  debug_log_ist Debug.ip207224 with [pc]
  · ist_guard
  slot_protected_step (standard Debug.ip207229 (fun _ => rfl)) with []
  · slot_guard []
  debug_log_ist Debug.ip207231 with []
  · ist_guard
  slot_protected_step (standard Debug.ip207236 (fun _ => rfl)) with []
  · slot_guard []
  debug_log_ist Debug.ip20723e with []
  · ist_guard
  slot_protected_step (standard Debug.ip207243 (fun _ => rfl)) with []
  · slot_guard []
  debug_log_ist Debug.ip20724b with []
  · ist_guard
  slot_protected_step (standard Debug.ip207250 (fun _ => rfl)) with []
  · slot_guard []
  debug_log_ist Debug.ip207258 with []
  · ist_guard
  slot_protected_step (standard Debug.ip20725d (fun _ => rfl)) with []
  · slot_guard []
  debug_log_ist Debug.ip207265 with []
  · ist_guard
  debug_log_slot Debug.ip207266 with []
  apply AvoidCert.done
  simp only [joined,copied,scratch,View.put,View.mk.injEq]
  all_goals try simp
  all_goals
    apply Vector.ext
    intro i hi
    by_cases a : i = 0
    · subst i
      simp
    by_cases s : i = 4
    · subst i
      simp
    simp (disch := omega)

theorem move (pc : x.pc = 0x207223) (sp : x.regs[4] = 0x121ffd8) :
    Block 13 x (fun y => y = joined x) := by
  have push := (Debug.Logged.push Debug.ip207223 pc sp).mono
    (T := SlotModel.LoaderBoundary.Protected) (fun p hp => SysTransition.protectedInput p hp)
  exact push.bind (k := 12) fun _ eq => eq.symm ▸ copy pc

theorem debug (h : Hardware 1) (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8)
    (cs : WordAt x.ram 0x121ffe0 0x2b) : Block 39 x (Arrived 1 x) := by
  apply (debugArm pc sp (Debug.low cs)).bind (k := 36)
  rintro y ⟨ip,regs,ram⟩
  apply (move (x := y) ip (by rw [regs,sp])).bind (k := 23)
  rintro _ rfl
  have eq : (joined y).ram = copied x := by simp only [joined,copied,scratch,regs,ram]
  have stack : (joined y).regs[4] = 0x123ffd8 := by simp [joined,View.put]
  have sel : memLoad (joined y).ram 0x123ffe0 8 = 0x2b := by
    rw [eq]
    exact Debug.low (Debug.copied_cs cs)
  apply (dispatch (x := joined y) h rfl stack sel).weaken
  intro _ arr
  exact arr.ofCopy (by simp only [joined,View.put,regs]) eq

theorem entry {d : Payload} (h : Hardware v)
    (pc : x.pc = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (index v h)) (sp : x.regs[4] = UserRun.trapRsp v)
    (db : d.debug = (v == 1)) (cs : d.cs = 0x2b) (sv : Saved d x.ram) :
    Block (cost v) x (Arrived v x) := by
  by_cases one : v = 1
  · subst v
    have sel := sv.cs
    simp only [Payload.pos,db,cs,beq_self_eq_true,↓reduceIte] at sel
    exact debug h pc sp sel
  · have ip : x.pc = stubPc v h := by rw [stubPc,ite_eq_right one,pc]
    have stack : x.regs[4] = stubSp v := by
      rw [sp,UserRun.trapRsp,ite_eq_right one]
      rfl
    have sel := sv.user cs (db.trans (beq_eq_false_iff_ne.mpr one))
    rw [cost,ite_eq_right one]
    exact dispatch h ip stack sel

theorem user (h : UserRun.UserSaved b) :
    ∃ v, Hardware v ∧ Block (cost v) (view b) (Arrived v (view b)) := by
  obtain ⟨v,hv,d,u,pc,sp,db,cs,_,fr⟩ := h
  exact ⟨v,hv,entry hv pc sp db cs (saved fr)⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
