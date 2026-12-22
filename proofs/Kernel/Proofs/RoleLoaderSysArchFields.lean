import Kernel.Proofs.RoleLoaderSysArchCompose

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def CalledKeep (i : Fin 16) (p : Addr) : Prop :=
  ¬ Window (0x20d4f0 + 912*i.val) 8 p ∧ ¬ Window 0x123ff08 16 p

theorem calledFrame (rs : Direct.ProcessRun.Regs) (m : Ram) (i : Fin 16) :
    Frame (CalledKeep i) m (ProcessRun.archCalledRam rs m i) := by
  have pos := Direct.ProcessRun.field_nat i (off := 736) (by decide)
  have := i.isLt
  unfold ProcessRun.archCalledRam ProcessRun.archRam
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
    (by rw [pos]; omega) ?_) (by decide) ?_) (by decide) ?_
  · intro p hp lo hi
    rw [pos] at lo hi
    exact hp.1 ⟨by omega,by omega⟩
  all_goals
    intro p hp lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact hp.2 ⟨by omega,by omega⟩

theorem calledWords {i : Fin 16} {x y : View} (f : Fresh i x y) (rs : Direct.ProcessRun.Regs) :
    ∀ k, k < 22 → WordAt (ProcessRun.archCalledRam rs (pushed y) i) (Direct.Schedule.cell (Direct.Schedule.procTF i) k)
      (trapWord x.regs k) := by
  intro k hk
  refine (f.afterPush.words k hk).frame (calledFrame rs _ i) ?_
  intro q hq
  have tf := Direct.Schedule.procTF_nat i
  have iLt := i.isLt
  have atK : (Direct.Schedule.cell (Direct.Schedule.procTF i) k).toNat = (Direct.Schedule.procTF i).toNat + 8*k := addr_sum _ _ (by omega)
  have atQ : (Direct.Schedule.cell (Direct.Schedule.procTF i) k + BitVec.ofNat 64 q).toNat =
      (Direct.Schedule.cell (Direct.Schedule.procTF i) k).toNat + q :=
    addr_sum _ _ (by omega)
  unfold CalledKeep Window
  rw [atQ,atK,tf]
  omega

end Kernel.Proofs.Direct.SlotModel.SysArch

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry Fresh GuardBytes AtSchedule AnswerWords raxCell
  pushed answer_write rax_nat)
open SlotModel.SysArch (CalledKeep calledFrame calledWords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f : PlatformState} {j q : Nat} {i : Fin 16} {ip : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem AtAnswer.parts (h : AtAnswer w e sig b j i ip q f) :
    ∃ k a y0, AtDispatchEntry w e sig b j i ip k a ∧ Fresh i (view a) y0 ∧
      Frame (fun p => Inputs p ∧ CalledKeep i p ∧ ¬ Window (raxCell i).toNat 8 p)
        (pushed y0) f.cpu.external ∧
      (∃ y, AtSchedule y ∧ Matches y (view f) ∧
        AnswerWords i (view a) (0 : Addr) y.ram) := by
  obtain ⟨l,c,wr,_,_,sel,_,_,y,⟨sched,ram⟩,my⟩ := h.run
  obtain ⟨k,a,t,d,z,v,src,_,_,_,sel0,_,_,tb,mt,_,_,post⟩ := wr.run
  obtain ⟨u,t',⟨_,_,_,y0,f0,_,mem⟩,atb,args⟩ := tb
  have zram : z.ram = SlotModel.ProcessRun.archCalledRam u.regs u.ram i := args.mem.trans atb.ram
  have toC : Frame Inputs z.ram c.cpu.external := fun p hp =>
    (post.stable p (Direct.Inputs.stable sel0.ready.world hp)).trans (mt.mem p hp)
  have toCalled : Frame Inputs (SlotModel.ProcessRun.archCalledRam u.regs (pushed y0) i) c.cpu.external := by
    rw [← mem,← zram]; exact toC
  refine ⟨k,a,y0,src,f0,?_,y,sched,my,?_⟩
  · intro p ⟨inp,kp,nr⟩
    have toY : peek y.ram p = peek c.cpu.external p := by
      rw [ram]
      exact Frame.afterWrite (P := fun q => ¬ Window (raxCell i).toNat 8 q) _ _ _ (Frame.refl _)
        (by rw [rax_nat]; omega)
        (fun q hq lo hi => hq ⟨lo,hi⟩) p nr
    exact (my.mem p inp).trans (toY.trans ((toCalled p inp).trans (calledFrame u.regs _ i p kp)))
  · rw [ram]
    apply answer_write
    intro k' hk
    refine (calledWords f0 u.regs k' hk).frame toCalled ?_
    have b' := (Direct.Schedule.procTF_inside i).mono (Q := Inputs) fun _ a => Or.inl a
    exact (b'.sub (8*k') 8 (by omega)).byte

end Kernel.Proofs.Direct.RunGuardCold.SysArch
