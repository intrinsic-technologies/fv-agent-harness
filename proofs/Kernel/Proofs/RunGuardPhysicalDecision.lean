import Kernel.Proofs.RunGuardPhysicalIdlePlan
import Kernel.Proofs.RunGuardAnswerSurvivorTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (ScanFrame ScanReturn Tried roundSlot roundCost stateWord skipWord
  RunAt AtPop slot_low RoundEntry scanFirst)
open SlotModel.SysTransition (slotNum)
open SlotModel.FaultDispatch (ScanDecision)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {k t cost first : Nat} {i : Fin 16} {ret : Addr}

theorem round (env : EnvValid c6iMetalLayout e) (ready : SlotModel.Ready w e x)
    (kernel : KernelState x) (start : RoundEntry ret (view x)) (seed : scanFirst x.cpu.external = first) :
    Resume.PlanCost e sig (KernelTick kept w e sig)
      (20 + roundCost first x.cpu.external 16 0) k x (fun l c =>
        ScanFrame w e sig l x c ∧ Tried false first 0 ret (view c)) := by
  have cert := Checked.SlotModel.Schedule.try_round start seed
  apply (followKernel (k := k) (sig := sig) (SlotModel.kernelHandler env) ready kernel
    (fun _ hp => input hp) cert (.refl _)).history.weaken
  rintro l c ⟨log,time,after,seg,keep,data,_,_,⟨out,fr⟩,mt⟩
  have path := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.kernel
  exact ⟨ScanFrame.ofBlock ready path (by omega) after seg keep data
    (fr.trans (mt.mem.mono fun _ hp => hp.1)),out.matched mt⟩

theorem pop {j work : Nat} {y : PlatformState} {value : Addr}
    (env : EnvValid c6iMetalLayout e) (old : ScanFrame w e sig j z y)
    (cert : Cert work (view y) (fun a => ScanReturn false 0x2071d0 value a ∧ a.ram = (view y).ram))
    (done : ∀ c : PlatformState, Frame Inputs y.cpu.external c.cpu.external →
      ScanReturn false 0x2071d0 value (view c) → ScanDecision false 0 0 0x2071d0 work c) :
    Resume.PlanCost e sig (KernelTick kept w e sig) work j y
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept y c ∧
        SlotModel.DataKept y c ∧ Frame Inputs y.cpu.external c.cpu.external ∧
        ScanDecision false 0 0 0x2071d0 work c) := by
  apply (followKernel (k := j) (sig := sig) (SlotModel.kernelHandler env) old.ready old.kernel
    (fun _ hp => input hp) cert (.refl _)).weaken
  rintro _ c ⟨ready,seg,keep,data,_,_,⟨out,ram⟩,mt⟩
  have fr := mt.mem
  rw [ram] at fr
  exact ⟨ready,seg,keep,data,fr,done c fr (out.matched mt)⟩

theorem scanDecision (h : RejectedPick w e sig b i ret k x cost t z)
    (hb : Booted pin w e b) :
    ∃ total, 0 < total ∧ Resume.PlanCost e sig (KernelTick kept w e sig) total t z
      (RejectedDecision w e sig b i ret k x cost t z total) := by
  have env := hb.2.1
  have firstPlan := round (k := t) (sig := sig) env h.ready h.kernel h.start h.first
  suffices ∃ extra, Resume.PlanCost e sig (KernelTick kept w e sig)
      (20 + roundCost 0 z.cpu.external 16 0 + extra) t z
      (RejectedDecision w e sig b i ret k x cost t z (20 + roundCost 0 z.cpu.external 16 0 + extra)) by
    obtain ⟨extra,path⟩ := this
    exact ⟨20 + roundCost 0 z.cpu.external 16 0 + extra,by omega,path⟩
  refine Cost.bindIndexed (S := fun extra => RejectedDecision w e sig b i ret k x cost t z
    (20 + roundCost 0 z.cpu.external 16 0 + extra)) firstPlan.history ?_
  rintro j y ⟨pre,time,fr,tried⟩
  have finish : ∃ tail, Resume.PlanCost e sig (KernelTick kept w e sig) tail j y
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept y c ∧
        SlotModel.DataKept y c ∧ Frame Inputs y.cpu.external c.cpu.external ∧
        ScanDecision false 0 0 0x2071d0 tail c) := by
    obtain ⟨d,lo,skip,last⟩ := tried.stop
    rcases last.stop with ⟨count,pc⟩ | ⟨lt,⟨wait,retry⟩ | ⟨run,pc,bx⟩⟩
    · subst d
      have cert := Checked.SlotModel.Schedule.scan_none pc last.sp last.stack
      refine ⟨10,pop env fr cert ?_⟩
      intro c keep out
      refine .inr (.inl ⟨rfl,?_,out⟩)
      intro a ha lt
      unfold skipWord
      rw [stateWord.frame keep]
      exact skip a ha lt
    · exact ⟨0,.here ⟨fr.ready,fr.kernel,.refl _,.refl _,.refl _,
        .inl ⟨rfl,d,lo,lt,skip,wait,retry,last.sp,last.stack⟩⟩⟩
    · have atPop : AtPop false 0 0x2071d0 (slotNum (roundSlot 0 d)) (view y) :=
        ⟨pc,last.sp,bx,last.stack⟩
      have cert := Checked.SlotModel.Schedule.scan_pop atPop (slot_low _)
      refine ⟨9,pop env fr cert ?_⟩
      intro c keep out
      have atSlot : RunAt 0 0 d (roundSlot 0 d) y.cpu.external := ⟨lo,lt,rfl,skip,run⟩
      exact .inr (.inr ⟨rfl,d,_,atSlot.frame (keep.mono fun _ hp => hp.1),out⟩)
  obtain ⟨tail,plan⟩ := finish
  refine ⟨tail,plan.history.weaken ?_⟩
  rintro l c ⟨post,len,ready,seg,kept,data,mem,stop⟩
  have firstLog := pre.map (Q := Logged e sig (KernelChecked w e sig)) fun _ _ _ _ _ s => s.logged
  have lastLog := post.map (Q := Logged e sig (KernelChecked w e sig)) fun _ _ _ _ _ s => s.logged
  have path := Logged.span (firstLog.trans lastLog)
  have frame := fr.frame.trans (mem.mono fun _ hp => hp.1)
  have all := ScanFrame.ofBlock h.ready path (by omega)
    ready seg (fr.kept.trans kept) (fr.data.trans data) frame
  have checked := (firstLog.trans lastLog).map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => (rejectLoggedEdges (b := b) hit).1.1
  obtain ⟨cov,atC,_⟩ := path.traced h.actual h.covered
  refine ⟨h,⟨j,y,tail,firstLog,time,fr,tried,lastLog,len,mem,rfl,stop⟩,checked,by omega,all,
    all.kept.root.trans h.root,h.restore.scan frame,
    ready.image h.image ((all.held i).mono fun _ hp => .inl hp),
    KernelChecked.memory path h.ready ready all.kept h.memory,?_,
    h.registered.kernel hb path,cov,atC⟩
  intro v
  apply Iff.trans _ (h.survivors v)
  rw [SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _),
      SlotModel.ProcessRun.Orphan.frame_live (c := z) (.refl _)]
  change (stateWord c.cpu.external v = 1 ∨ stateWord c.cpu.external v = 2) ↔
    (stateWord z.cpu.external v = 1 ∨ stateWord z.cpu.external v = 2)
  rw [stateWord.outside frame]

theorem enterPoll (h : KernelVacant w e sig b k x)
    (none : ScanReturn false 0x2071d0 0xffffffff (view x)) :
    Resume.PlanCost e sig (KernelTick kept w e sig) 10 k x (fun l c =>
      ScanFrame w e sig l x c ∧ RejectedPoll w e sig b l c) := by
  have cert := DirectProof.SlotModel.FaultDispatch.idleEntryCert none
  apply (followKernel (k := k) (sig := sig) (SlotModel.kernelHandler h.boot.2.1)
    h.ready h.kernel (fun _ hp => input hp) cert (.refl _)).history.weaken
  rintro l c ⟨path,time,ready,seg,keep,data,_,_,⟨out,fr⟩,mt⟩
  have log := path.map (Q := Logged e sig (KernelChecked w e sig)) fun _ _ _ _ _ s => s.logged
  have frame := fr.trans (mt.mem.mono fun _ hp => hp.1)
  exact ⟨ScanFrame.ofBlock h.ready (Logged.span log) (by omega) ready seg keep data frame,
    h.advance log ready seg keep (frame.mono fun _ hp => SlotModel.FaultDispatch.idle_scan hp),
    out.matched mt⟩

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
