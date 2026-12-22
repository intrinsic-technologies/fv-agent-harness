import Kernel.Proofs.RoleLoaderLateSites
import Kernel.Proofs.ProcessRunTailEffects
import Kernel.Proofs.ProcessRunSelect
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Direct.UserMap (layoutArea LayoutWords)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule RoleLoader.ip2050b0
slot_rule RoleLoader.ip2050b1
slot_rule RoleLoader.ip2050b4
slot_rule RoleLoader.ip2050b6
slot_rule RoleLoader.ip2050be
slot_rule RoleLoader.ip2050bf

namespace ProcessRun
slot_rule ProcessRun.ip20153c
slot_rule ProcessRun.ip20154b

theorem ip201548 : Site 0x201548 (Direct.PrepCert.Form.move32X 0x44 0xf7) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {p c : Fin 16} {m : Ram} {rs : Regs} {x y : View}

def clearMode (m : Ram) (c : Fin 16) := memStore m (fieldAddr c 716) 0#64

def rootRam (m : Ram) (c : Fin 16) (bp : Addr) :=
  memStore (memStore (clearMode m c) 0x123fee8 0x201550#64) 0x123fee0 bp

def outsideRoot (c : Fin 16) (q : Addr) :=
  ¬ Window (0x20d210 + 912*c.val + 716) 8 q ∧ ¬ Window 0x123fee0 16 q

theorem root_frame (m : Ram) (c : Fin 16) (bp : Addr) :
    Frame (outsideRoot c) m (rootRam m c bp) := by
  have base := field_nat c (off := 716) (by decide)
  unfold rootRam clearMode
  refine Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
      (by decide) ?_) (by decide) ?_
  all_goals
    intro q h lo hi
    unfold outsideRoot Window at h
    try simp only [BitVec.reduceToNat] at lo hi
    omega

theorem root_mode (m : Ram) (c : Fin 16) (bp : Addr) :
    memLoad (rootRam m c bp) (Schedule.modeAddr c) 32 = 0 := by
  have base := field_nat c (off := 716) (by decide)
  change memLoad (rootRam m c bp) (fieldAddr c 716) 32 = _
  have bytes : BusMemory.ValueAt (clearMode m c) (fieldAddr c 716) 0#32 := by
    intro k hk
    unfold clearMode
    rw [show peek _ _ = some (storedByte 0#64 k) from
      memStore_getElem?_self_of_le m (fieldAddr c 716) 0#64 (by decide) k (by omega)]
    simp [storedByte]
  unfold rootRam
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
  · exact bytes.ram rfl
  all_goals unfold Separate; simp only [BitVec.reduceToNat]; omega

theorem fork_root_call (pc : x.pc = 0x20153c) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) :
    Cert 3 x (fun y => ForkCall rs p c (clearMode x.ram c) 0x2050b0 0x201550 (bump c.val) y ∧
      y.regs[5] = x.regs[5]) := by
  have r716 : forkOff c.val + 0x20d4dc#64 = fieldAddr c 716 := ProcRecovery.fork_field c 716
  have low := SlotInit.move_low (k := c.val) (by omega)
  apply Cert.atPc pc
  slot_step ip20153c with [a.idx,r716]
  · exact proc_write c (off := 716) (n := 8) (by decide)
  slot_step ip201548 with [Direct.PrepCert.Form.move32X,a.slot,low]
  refine Cert.call ip20154b 0x2050b0 0x201550 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨⟨rfl,by simp [sp],by simp,a.keep ?_,?_,?_⟩,by simp⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · rw [sp]
    rfl
  · simp [sp,word64_at]

structure RootReady (rs : Regs) (p c : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201550
  sp : y.regs[4] = 0x123fef0
  regs : ForkLocals rs p c y.regs
  ax : y.regs[0] = c6iMetalLayout.slotPml4 c
  bp : y.regs[5] = x.regs[5]
  ram : y.ram = rootRam x.ram c x.regs[5]

theorem slot_pml4 (call : ForkCall rs p c (clearMode x.ram c) 0x2050b0 0x201550 (bump c.val) y)
    (bp : y.regs[5] = x.regs[5]) (layout : LayoutWords x.ram) :
    Cert 6 y (RootReady rs p c x) := by
  have fr : Frame layoutArea x.ram (rootRam x.ram c x.regs[5]) := by
    apply (root_frame _ _ _).mono
    intro q h
    unfold layoutArea Window at h
    unfold outsideRoot Window
    constructor <;> omega
  have root : memLoad (memStore y.ram 0x123fee0 y.regs[5])
      (0x20d120 + BitVec.ofNat 64 (8*c.val)) 64 = c6iMetalLayout.slotPml4 c := by
    rw [call.ram,bp]
    exact ((layout.frame fr).slot c).read
  have low := SlotInit.move_low (k := c.val) (by omega)
  apply Cert.atPc call.pc
  slot_step RoleLoader.ip2050b0 with [call.sp]
  · slot_guard []
  slot_step RoleLoader.ip2050b1 with []
  slot_step RoleLoader.ip2050b4 with [call.dst,low]
  slot_step RoleLoader.ip2050b6 with [SlotInit.slot_add,root]
  · exact SlotInit.slot_input c
  slot_step RoleLoader.ip2050be with []
  · slot_guard []
  refine Cert.retTo RoleLoader.ip2050bf 0x201550 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · rw [read_past _ _ _ _ _ (by decide)]
    exact call.fetch
  apply Cert.done
  refine ⟨rfl,by simp,call.regs.keep ?_,by simpa using root,by simpa using bp,?_⟩
  · intro j hj keep
    by_cases eq : j = 5
    · subst j
      simp
    simp at keep
    simp (disch := omega)
  · rw [call.ram,bp]
    rfl

theorem fork_root (pc : x.pc = 0x20153c) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (layout : LayoutWords x.ram) :
    Cert 9 x (RootReady rs p c x) := by
  apply Cert.bind (m := 6) (fork_root_call pc sp a)
  exact fun _ h => slot_pml4 h.1 h.2 layout

end ProcessRun
end Kernel.Proofs.Direct.SlotModel
