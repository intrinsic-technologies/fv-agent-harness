import Kernel.Proofs.ProcessRunSource
import Kernel.Proofs.RunServiceOrdinary
import Kernel.Proofs.ProcessRunInvoke
import Kernel.Proofs.ScheduleRunFxKeep

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (OutsideSave SavedReturn SaveCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {m n : Ram} {rs : Regs} {x y : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {b d : PlatformState}

theorem source_call (m : Ram) (p : Fin 16) (v : Addr) :
    Frame (sourceArea p) m (memStore m 0x123fee8 v) := by
  refine (call_frame m v).mono ?_
  intro q h
  have := h.2
  unfold awayCall Window at *
  omega

theorem save_frame (p : Fin 16) (f : Frame (OutsideSave p) m n) :
    Frame (Window 0x123fef0 48) m n := by
  refine f.mono ?_
  intro q h
  unfold Window at h
  refine ⟨Workspace.input (.inr (.inl (by omega))),?_⟩
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

structure PendingCopy (rs : Regs) (p c : Fin 16) (x : View) : Prop where
  regs : ForkLocals rs p c x.regs
  saved : ForkSaved rs x.ram
  pre : InheritSource x.ram p c
  resources : ForkResources p x.ram
  branch :
    (x.pc = 0x20148c ∧ x.regs[4] = 0x123fef0 ∧ FxState.ValidSlot x.ram p) ∨
    (x.pc = 0x2074b0 ∧ x.regs[7] = FxState.slot p ∧ x.regs[4] = 0x123fee8 ∧
      memLoad x.ram 0x123fee8 64 = 0x20148c)

theorem PendingCopy.transfer (h : PendingCopy rs p c x) (mt : Direct.Matches x y) :
    PendingCopy rs p c y := by
  have f : Frame (OutsideSave p) x.ram y.ram := mt.mem.mono fun _ hp => hp.1
  have g : Frame (sourceArea p) x.ram y.ram := f.mono fun _ hp => hp.1
  refine ⟨by rw [mt.regs]; exact h.regs,h.saved.frame (save_frame p f),
    h.pre.frame (source_roles g),h.resources.frame g,?_⟩
  rw [mt.pc,mt.regs]
  rcases h.branch with ⟨pc,sp,valid⟩ | ⟨pc,arg,sp,word⟩
  · refine .inl ⟨pc,sp,valid.frame (mt.mem.mono ?_)⟩
    intro q region
    have area := FxState.Save.region_workspace p region
    grind [Inputs]
  · exact .inr ⟨pc,arg,sp,(f.load (Direct.Schedule.savedStack p (by decide) (by decide))).trans word⟩

theorem FpChoice.prepare_frame (h : FpChoice rs m p c x)
    (pre : InheritSource m p c) (res : ForkResources p m)
    (valid : ownsFp m p = false → FxState.ValidSlot m p) :
    Cert (if ownsFp m p then 2 else 0) x (fun y => PendingCopy rs p c y ∧ Frame awayCall m y.ram) := by
  have ctx : InheritSource x.ram p c := by rw [h.ram]; exact pre
  have use : ForkResources p x.ram := by rw [h.ram]; exact res
  cases owner : ownsFp m p with
  | false =>
    exact .done ⟨⟨h.regs,h.saved,ctx,use,.inl ⟨by simpa [owner] using h.pc,h.sp,
      by rw [h.ram]; exact valid owner⟩⟩,by rw [h.ram]; exact Frame.refl _⟩
  | true =>
    refine (h.save owner).weaken ?_
    intro y call
    have fr : Frame (sourceArea p) x.ram y.ram := by rw [call.ram]; exact source_call _ _ _
    exact ⟨⟨call.regs,call.saved h.saved,ctx.frame (source_roles fr),use.frame fr,
      .inr ⟨call.pc,call.dst,call.sp,call.fetch⟩⟩,by rw [call.ram,h.ram]; exact call_frame _ _⟩

variable [Kernel.Proofs.NetworkConfig]

theorem ForkResources.source (h : ForkResources p (view b).ram) (sel : Selected w e p b)
    (pc : (view b).pc = 0x20148c) (sp : (view b).regs[4] = 0x123fef0)
    (regs : ForkLocals rs p c (view b).regs) (saved : ForkSaved rs (view b).ram)
    (pre : InheritSource (view b).ram p c) (valid : FxState.ValidSlot (view b).ram p) :
    CopySource rs p c (view b) :=
  ⟨pc,sp,regs,saved,pre,valid,h.pid,h.space,h.fds,h.small,h.layout,sel.image.slots p,
    sel.image.slots c,sel.memory.slots p,sel.memory.slots c⟩

theorem PendingCopy.after_save (h : PendingCopy rs p c x) (sel : Selected w e p d)
    {mx : BitVec 32} (ok : FxState.ValidMXCSR mx)
    (save : SavedReturn p x 0x20148c mx (view d)) (sp : d.cpu.GPR[4] = 0x123fef0) :
    CopySource rs p c (view d) ∧ ForkResources p d.cpu.external := by
  have fr : Frame (sourceArea p) x.ram (view d).ram := save.frame.mono fun _ hp => hp.1
  have res := h.resources.frame fr
  have regs := h.regs.keep (save.keep.mono (by intro j hj; simp at hj ⊢; omega))
  exact ⟨res.source sel save.pc sp regs (h.saved.frame (save_frame p save.frame))
    (h.pre.frame (source_roles fr)) (save.valid ok),res⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
