import Kernel.Proofs.TrapLandingDebug

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View}

def copied (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (scratch x)
    0x123ffd8 (memLoad x.ram 0x121ffd8 64))
    0x123ffe0 (memLoad x.ram 0x121ffe0 64))
    0x123ffe8 (memLoad x.ram 0x121ffe8 64))
    0x123fff0 (memLoad x.ram 0x121fff0 64))
    0x123fff8 (memLoad x.ram 0x121fff8 64)

def joined (x : View) : View :=
  ⟨0x20726d,x.put 4 0x123ffd8,x.flags,copied x⟩

theorem copy (pc : x.pc = 0x207223) :
    Trap.Cert 12 (pushed x) (fun y => y = joined x) := by
  unfold pushed scratch
  ist_step ip207224 with [pc]
  · ist_guard
  ordinary_step ip207229 with []
  · slot_guard []
  ist_step ip207231 with []
  · ist_guard
  ordinary_step ip207236 with []
  · slot_guard []
  ist_step ip20723e with []
  · ist_guard
  ordinary_step ip207243 with []
  · slot_guard []
  ist_step ip20724b with []
  · ist_guard
  ordinary_step ip207250 with []
  · slot_guard []
  ist_step ip207258 with []
  · ist_guard
  ordinary_step ip20725d with []
  · slot_guard []
  ist_step ip207265 with []
  · ist_guard
  ordinary_step ip207266 with []
  apply Trap.Cert.done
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

theorem move_stack (pc : x.pc = 0x207223) (sp : x.regs[4] = 0x121ffd8) :
    Trap.Cert 13 x (fun y => y = joined x) :=
  (push ip207223 pc sp).bind (m := 12) (fun _ eq => eq.symm ▸ copy pc)

theorem low {m : Ram} {a v : Addr} (h : WordAt m a v) :
    memLoad m a 8 = v.extractLsb' 0 8 := by
  apply BusMemory.ValueAt.ram _ rfl
  intro j hj
  have eq : j = 0 := by omega
  subst j
  exact (h 0 (by decide)).trans (congrArg some (storedByte_extractLsb' v 0))

theorem copied_cs (cs : WordAt x.ram 0x121ffe0 0x2b) : WordAt (copied x) 0x123ffe0 0x2b := by
  unfold copied
  rw [cs.read]
  iterate 3 apply WordAt.past _ _ _ (by decide)
  exact WordAt.write _ _ _

theorem copy_frame (x : View) :
    Frame (fun p => ¬Window 0x123ffd8 40 p ∧ ¬Window 0x121ffd0 8 p) x.ram (copied x) := by
  unfold copied
  iterate 5
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 => simp [Window] <;> intros <;> omega
  exact (scratch_frame x).mono fun _ hp => hp.2

theorem enter_user (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8)
    (cs : WordAt x.ram 0x121ffe0 0x2b) :
    Trap.Cert 16 x (fun y => y.pc = 0x20726d ∧ y.regs = x.put 4 0x123ffd8 ∧ y.ram = copied x) := by
  apply (arm pc sp true (low cs)).bind (m := 13)
  rintro y ⟨ip,regs,ram⟩
  apply (move_stack (x := y) ip (by rw [regs,sp])).weaken
  rintro z rfl
  simp only [joined,copied,scratch,View.put,regs,ram,and_self]

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
