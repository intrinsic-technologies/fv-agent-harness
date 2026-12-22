import Kernel.Proofs.RunGuardRecurringRejectReturn
import Kernel.Proofs.AssemblySliceFaultExits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (ScanFrame ScanReturn Tried roundSlot roundCost stateWord skipWord
  RunAt AtPop slot_low try_logged)
open SlotModel.SysTransition (slotNum)
open SlotModel.FaultDispatch (ScanDecision)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {k t cost : Nat} {i : Fin 16} {ret : Addr}

theorem RejectedPick.survivors (h : RejectedPick w e sig b i ret k x cost t z)
    (v : Fin 16) :
    Transport.live ProcessRun.lm z v ↔ v ≠ i ∧ Transport.live ProcessRun.lm x v := by
  obtain ⟨_,y,ex,post⟩ := h.live
  have roles : Frame ProcessRun.RoleBytes x.cpu.external y.cpu.external :=
    ex.exit.guards.mono fun _ hp => .inr hp
  exact (post v).trans (and_congr_right fun _ =>
    (SlotModel.ProcessRun.Orphan.frame_live (c := y) roles v).trans
      (SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) v).symm)

theorem rejectPop {j work : Nat} {y : PlatformState} {value : Addr}
    (env : EnvValid c6iMetalLayout e) (old : ScanFrame w e sig j z y)
    (cert : Registry.PC.Journal.Cert work (view y) (fun a =>
      ScanReturn false 0x2071d0 value a ∧ a.ram = (view y).ram))
    (done : ∀ c : PlatformState, Frame Inputs y.cpu.external c.cpu.external →
      ScanReturn false 0x2071d0 value (view c) → ScanDecision false 0 0 0x2071d0 work c) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) work j y
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept y c ∧
        SlotModel.DataKept y c ∧ Frame Inputs y.cpu.external c.cpu.external ∧
        ScanDecision false 0 0 0x2071d0 work c) := by
  apply (Logged.follow (i := j) (SlotModel.kernelHandler env) old.ready old.kernel cert (.refl _)).weaken
  rintro _ c ⟨ready,seg,kept,data,_,⟨out,ram⟩,mt⟩
  have fr := mt.mem
  rw [ram] at fr
  exact ⟨ready,seg,kept,data,fr,done c fr (out.matched mt)⟩

theorem RejectedPick.scan (h : RejectedPick w e sig b i ret k x cost t z)
    (env : EnvValid c6iMetalLayout e) :
    ∃ tail, Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig))
      (20 + roundCost 0 z.cpu.external 16 0 + tail) t z (fun l c =>
        (∃ j y, Span e sig (Logged e sig (KernelChecked w e sig)) t z j y ∧
          t + (20 + roundCost 0 z.cpu.external 16 0) ≤ j ∧
          ScanFrame w e sig j z y ∧ Tried false 0 0 0x2071d0 (view y) ∧
          Span e sig (Logged e sig (KernelChecked w e sig)) j y l c ∧
          j + tail ≤ l ∧ Frame Inputs y.cpu.external c.cpu.external) ∧
        ScanFrame w e sig l z c ∧ ScanDecision false 0 0 0x2071d0 tail c) := by
  have first := try_logged (k := t) (sig := sig) env h.ready h.kernel h.start h.first
  refine Cost.bindIndexed (S := fun tail l c =>
    (∃ j y, Span e sig (Logged e sig (KernelChecked w e sig)) t z j y ∧
      t + (20 + roundCost 0 z.cpu.external 16 0) ≤ j ∧
      ScanFrame w e sig j z y ∧ Tried false 0 0 0x2071d0 (view y) ∧
      Span e sig (Logged e sig (KernelChecked w e sig)) j y l c ∧
      j + tail ≤ l ∧ Frame Inputs y.cpu.external c.cpu.external) ∧
    ScanFrame w e sig l z c ∧ ScanDecision false 0 0 0x2071d0 tail c) first.history ?_
  rintro j y ⟨pre,time,fr,tried⟩
  have finish : ∃ tail, Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) tail j y
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept y c ∧
        SlotModel.DataKept y c ∧ Frame Inputs y.cpu.external c.cpu.external ∧
        ScanDecision false 0 0 0x2071d0 tail c) := by
    obtain ⟨d,lo,skip,last⟩ := tried.stop
    rcases last.stop with ⟨count,pc⟩ | ⟨lt,⟨wait,retry⟩ | ⟨run,pc,bx⟩⟩
    · subst d
      have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.scan_none pc last.sp last.stack
      refine ⟨10,rejectPop env fr cert ?_⟩
      intro c keep out
      refine .inr (.inl ⟨rfl,?_,out⟩)
      intro a ha lt
      unfold skipWord
      rw [stateWord.frame keep]
      exact skip a ha lt
    · exact ⟨0,.here ⟨fr.ready,fr.kernel,.refl _,.refl _,.refl _,
        .inl ⟨rfl,d,lo,lt,skip,wait,retry,last.sp,last.stack⟩⟩⟩
    · have pop : AtPop false 0 0x2071d0 (slotNum (roundSlot 0 d)) (view y) :=
        ⟨pc,last.sp,bx,last.stack⟩
      have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.scan_pop pop (slot_low _)
      refine ⟨9,rejectPop env fr cert ?_⟩
      intro c keep out
      have atSlot : RunAt 0 0 d (roundSlot 0 d) y.cpu.external := ⟨lo,lt,rfl,skip,run⟩
      exact .inr (.inr ⟨rfl,d,_,atSlot.frame (keep.mono fun _ hp => hp.1),out⟩)
  obtain ⟨tail,plan⟩ := finish
  refine ⟨tail,plan.history.weaken ?_⟩
  rintro l c ⟨post,len,ready,seg,kept,data,mem,stop⟩
  have path := Logged.span (pre.trans post)
  have frame := fr.frame.trans (mem.mono fun _ hp => hp.1)
  exact ⟨⟨j,y,pre,time,fr,tried,post,len,mem⟩,ScanFrame.ofBlock h.ready path (by omega)
    ready seg (fr.kept.trans kept) (fr.data.trans data) frame,stop⟩

end Kernel.Proofs.Direct.RunGuardCold
