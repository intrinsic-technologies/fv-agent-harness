import Kernel.Proofs.UserFaultUnmapFrame

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {m n : Ram} {x y z : View} {i : Fin 16} {a target ret arg : Addr}

theorem dropOwner_current (m : Ram) (i : Fin 16) :
    memLoad (dropOwner m i) 0x20d1f0 32 = memLoad m 0x20d1f0 32 := by
  unfold dropOwner
  split
  · exact read_past _ _ _ _ _ (by decide)
  · rfl

theorem dropOwner_value (m : Ram) (i : Fin 16) :
    memLoad (dropOwner m i) 0x20d1f8 32 =
      if ownsFp m i then 0xffffffff else memLoad m 0x20d1f8 32 := by
  unfold dropOwner
  split
  · exact read_back _ _ _ (by decide) (by decide)
  · rfl

theorem dropOwner_tables (m : Ram) (i : Fin 16) : Frame BootPT.area m (dropOwner m i) := by
  unfold dropOwner
  split
  · apply Frame.afterWrite _ _ _ (.refl _) (by decide)
    intro p hp lo hi
    unfold BootPT.area at hp
    change p.toNat < 0x20d1f8 + 4 at hi
    omega
  · exact .refl _

theorem ExitCall.tables (h : ExitCall x a target ret arg y) (ha : ExitStack a) :
    Frame BootPT.area x.ram y.ram := by
  apply (h.frame ha).mono
  intro q hp
  have := ha.hi
  have := ha.word
  unfold BootPT.area at hp
  unfold Window
  omega

structure ExitTested (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = if Direct.UserMap.current x.ram i then 0x200fe1 else 0x200ff7
  regs : y.regs = x.regs
  ram : y.ram = dropOwner x.ram i

theorem exit_test (pc : x.pc = 0x200fc5) (idx : x.regs[15] = bump i.val) :
    Cert (ownerCost x.ram i + 2) x (ExitTested i x) := by
  have low := congrArg (fun r : Addr => r.setWidth 32) idx
  refine (exit_fpu (i := i) pc low).bind (m := 2) ?_
  intro y hit
  apply (exit_current (i := i) hit.pc (by rw [hit.regs,idx])).weaken
  intro z test
  refine ⟨?_,test.regs.trans hit.regs,test.ram.trans hit.ram⟩
  rw [test.pc,hit.ram]
  unfold Direct.UserMap.current
  rw [dropOwner_current]

theorem ExitTested.tables (h : ExitTested i x y) : Frame BootPT.area x.ram y.ram := by
  rw [h.ram]
  exact dropOwner_tables _ _

theorem ExitTested.actual (h : ExitTested i x y) (mt : Matches y z) (a : Addr) :
    z.pc = (if Direct.UserMap.current x.ram i then 0x200fe1 else 0x200ff7) ∧
    z.regs = x.regs ∧ Frame (OffExit i a) x.ram z.ram ∧
    memLoad z.ram 0x20d1f0 32 = memLoad x.ram 0x20d1f0 32 ∧
    memLoad z.ram 0x20d1f8 32 = (if ownsFp x.ram i then 0xffffffff else memLoad x.ram 0x20d1f8 32) := by
  refine ⟨mt.pc.trans h.pc,mt.regs.trans h.regs,?_,?_,?_⟩
  · have f : Frame (OffExit i a) y.ram z.ram := mt.mem.mono fun _ hp => hp.1
    rw [h.ram] at f
    exact (off_owner _ _ _).trans f
  · rw [mt.mem.load (n := 32) (currentSlot.mono fun _ hp => Workspace.input hp),h.ram]
    exact dropOwner_current _ _
  · rw [mt.mem.load (n := 32) (fpuOwner.mono fun _ hp => Workspace.input hp),h.ram]
    exact dropOwner_value _ _

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
