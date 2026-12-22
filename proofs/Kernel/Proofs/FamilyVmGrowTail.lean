import Kernel.Proofs.FamilyVmGrowLoop
import Kernel.Proofs.FamilyVmBrkJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat)
open Kernel.Proofs.Direct.UserAlloc (cursor4K kept brkArea BrkBounds)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open SlotModel.UserAlloc.Brk (grows allowed guardCost oldTop newTop stack saveRequest stack_scratch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {x u y : View} {m : Ram}

theorem growStart (a : Arena s u.ram) : GrowInv s u (saveRequest u) := by
  have sl := s.isLt
  have f : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram (saveRequest u) := by
    refine Frame.afterWrite _ _ _ (stack_scratch u) (by decide) ?_
    intro p hp lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window at hp
    omega
  refine ⟨(a.scratch f).layout,f.mono fun _ h => h.1.1,
    f.mono fun _ h => by unfold brkArea Window at h; unfold Window; omega,?_,word64_at _ _ _⟩
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp _ hi
  simp only [BitVec.reduceToNat] at hi
  unfold Window at hp
  omega

theorem growWords (g : GrowInv s u m) (ret : memLoad u.ram 0x123ff18 64 = 0x200cae) :
    memLoad m 0x123fee8#64 64 = u.regs[3] ∧
    memLoad m 0x123fef0#64 64 = u.regs[12] ∧
    memLoad m 0x123fef8#64 64 = u.regs[13] ∧
    memLoad m 0x123ff00#64 64 = u.regs[14] ∧
    memLoad m 0x123ff08#64 64 = u.regs[15] ∧
    memLoad m 0x123ff10#64 64 = u.regs[5] ∧
    memLoad m 0x123ff18#64 64 = 0x200cae := by
  have load (a : Addr) (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad m a 64 = memLoad (stack u) a 64 :=
    g.saves.load ⟨by omega,by omega,fun _ l2 h2 => ⟨by omega,by omega⟩⟩
  rw [load 0x123fee8#64 (by decide) (by decide),load 0x123fef0#64 (by decide) (by decide),
    load 0x123fef8#64 (by decide) (by decide),load 0x123ff00#64 (by decide) (by decide),
    load 0x123ff08#64 (by decide) (by decide),load 0x123ff10#64 (by decide) (by decide),
    load 0x123ff18#64 (by decide) (by decide)]
  have fetch : memLoad u.ram 0x123ff18#64 64 = 0x200cae := ret
  direct_readback [stack,fetch]

theorem pastField (a : Addr) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) (v : Addr) :
    memLoad (memStore m (fieldAddr s 0x2f0) v) a 64 = memLoad m a 64 := by
  have pos := field_nat s (off := 0x2f0) (by decide)
  have sl := s.isLt
  exact read_past _ _ _ _ _ ⟨by omega,by omega,by omega⟩

structure GrowRet (s : Fin 16) (u : View) (v : Addr) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = v
  bx : z.regs[3] = u.regs[3]
  bp : z.regs[5] = u.regs[5]
  r12 : z.regs[12] = u.regs[12]
  r13 : z.regs[13] = u.regs[13]
  r14 : z.regs[14] = u.regs[14]
  r15 : z.regs[15] = u.regs[15]
  ram : z.ram = m

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.ProcessRun (entryAddr fieldAddr field_nat)
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (GrowAt GrowRet)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {s : Fin 16} {u y : View}

theorem Checked.Vm.growCommit (h : GrowAt s u y) :
    Journal.Cert 2 y (fun z => z.pc = 0x201179 ∧ z.regs[4] = 0x123fee0 ∧ z.regs[0] = u.regs[6] ∧
      z.regs[3] = y.regs[3] ∧ z.regs[5] = y.regs[5] ∧ z.regs[12] = y.regs[12] ∧
      z.regs[13] = y.regs[13] ∧ z.regs[14] = y.regs[14] ∧ z.regs[15] = y.regs[15] ∧
      z.ram = memStore y.ram (fieldAddr s 0x2f0) u.regs[6]) := by
  have write : Inside SlotModel.Workspace (fieldAddr s 0x2f0) 8 := by
    have pos := field_nat s (off := 0x2f0) (by decide)
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20116f rfl Mx.unchanged) with [h.proc,h.arg]
  · exact write
  · exact brkAvoid s _
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201176 rfl Mx.unchanged) with [h.arg]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp [h.arg]
  all_goals first | exact h.proc | exact h.proc.symm | rfl | (simp; done) | (simp [fieldAddr]; done) | simp [h.proc]

theorem Checked.Vm.growRestore (pc : y.pc = 0x201179) (sp : y.regs[4] = 0x123fee0)
    (bx : memLoad y.ram 0x123fee8#64 64 = u.regs[3])
    (r12 : memLoad y.ram 0x123fef0#64 64 = u.regs[12])
    (r13 : memLoad y.ram 0x123fef8#64 64 = u.regs[13])
    (r14 : memLoad y.ram 0x123ff00#64 64 = u.regs[14])
    (r15 : memLoad y.ram 0x123ff08#64 64 = u.regs[15])
    (bp : memLoad y.ram 0x123ff10#64 64 = u.regs[5])
    (ra : memLoad y.ram 0x123ff18#64 64 = 0x200cae) :
    Journal.Cert 8 y (GrowRet s u y.regs[0] y.ram) := by
  have rsp : y.regs[4] = 0x123fee0#64 := sp
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip201179 rfl Mx.unchanged) with [rsp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip20117d rfl Mx.unchanged) with [bx]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip20117e rfl Mx.unchanged) with [r12]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip201180 rfl Mx.unchanged) with [r13]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip201182 rfl Mx.unchanged) with [r14]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip201184 rfl Mx.unchanged) with [r15]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip201186 rfl Mx.unchanged) with [bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  refine AvoidCert.retTo (Mx.mark _ _ Direct.SlotModel.UserAlloc.ip201187 rfl Mx.unchanged)
    0x200cae (by decide) (by first | rfl | simp) ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [View.sp,View.reg] using (stack8 (p := 0x123ff18#64) (by decide)
      (by decide)).mono (Q := Inputs) (fun _ => SlotModel.Workspace.input)
  · simpa [View.sp,View.reg] using ra
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg]
  all_goals simp [View.put]

end Kernel.Proofs.Registry.PC.Journal
