import Kernel.Proofs.RunGuardPhysicalFaultReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.SlotModel.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {b : PlatformState}

theorem finishIdleTrace {idle : Bool} {first m : Nat} {ret : Addr} {uo : Option (Fin 16)}
    (env : EnvValid c6iMetalLayout e) (hw : valid w)
    (ctx : Context w e b) (root : RestoreRoot b.cpu.external uo)
    (h : Tried idle first m ret (view b)) :
    ∃ tail, Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) tail k b
      (fun _ c => ScanExit w e idle first m ret uo b tail c) := by
  have finish {cost : Nat} {value : Addr}
      (cert : ScanLog.Cert cost (view b) (fun y =>
        ScanReturn idle ret value y ∧ y.ram = (view b).ram))
      (done : ∀ c : PlatformState, Frame Inputs b.cpu.external c.cpu.external →
        ScanReturn idle ret value (view c) → ScanDecision idle first m ret cost c) :
      Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) cost k b
        (fun _ c => ScanExit w e idle first m ret uo b cost c) := by
    apply (ScanLog.followTrap (k := k) (sig := sig) (Trap.handler env)
      ctx.ready ctx.back ctx.segments (fun _ hp => Direct.Inputs.stable hw (ScanLog.input hp))
      cert (.refl _)).weaken
    rintro l c ⟨ready,back,_,keep,data,cache,_,_,⟨run,ram⟩,mt⟩
    have fr := mt.mem
    rw [ram] at fr
    have out := run.matched mt
    have ctx' := ctx.transfer ready back keep data (cache.cs ctx.cs) (cache.stack ctx.ss)
      (fr.mono fun _ hp => Direct.Inputs.tables hp)
    have outside : Frame OutsideScan b.cpu.external c.cpu.external := fr.mono fun _ hp => hp.1
    exact ⟨ctx',keep,data,cache,fr,root.scan outside,done c fr out⟩
  obtain ⟨dd,lo,skip,halt⟩ := h.stop
  rcases halt.stop with ⟨last,pc⟩ | ⟨lt,⟨blocked,retry⟩ | ⟨run,pc,bx⟩⟩
  · subst dd
    have cert := ScanLog.Checked.SlotModel.Schedule.scan_none pc halt.sp halt.stack
    refine ⟨10,finish cert ?_⟩
    intro c fr out
    refine .inr (.inl ⟨rfl,?_,out⟩)
    intro q hq hi
    unfold skipWord
    rw [stateWord.frame fr]
    exact skip q hq hi
  · exact ⟨0,.here ⟨ctx,.refl _,.refl _,.refl _,.refl _,root,
      .inl ⟨rfl,dd,lo,lt,skip,blocked,retry,halt.sp,halt.stack⟩⟩⟩
  · have pop : AtPop idle first ret (slotNum (roundSlot first dd)) (view b) :=
      ⟨pc,halt.sp,bx,halt.stack⟩
    have cert := ScanLog.Checked.SlotModel.Schedule.scan_pop pop (slot_low _)
    refine ⟨9,finish cert ?_⟩
    intro c fr out
    have atSlot : RunAt first m dd (roundSlot first dd) b.cpu.external := ⟨lo,lt,rfl,skip,run⟩
    exact .inr (.inr ⟨rfl,dd,_,atSlot.frame (fr.mono fun _ hp => hp.1),out⟩)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Device)
open Assembly.Slice (LaterUser CheckedTick Costed StrongTick)
open SlotModel
open SlotModel.TrapLanding (ControlledUser)
open SlotModel.ProcessRun (releaseCost releasedRam)
open SlotModel.FaultDispatch (AtProc Resources AtOrphan CleanupStep cleanupCost dispatchCheckedTick
  ProtectedFiles IdleControl ProtectedControl)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep RoleTick framed_cut through ticks_append)
open SlotModel.Schedule (scanFirst stateWord)
open UserFault (Hardware index)
open UserMap (cr3Addr)
open RunService (Registration GuardedCpu)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l : Nat} {i : Fin 16} {v : Int} {hv : Hardware v} {o : StepObs}

theorem FaultPick.roundTrace {amount j : Nat} {a : PlatformState}
    (pick : FaultPick w e sig b k x y i amount j a) (p : Here w e sig b (k+1) y) :
    ∃ m, Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) m j a (fun l c =>
      FaultRound w e sig b k x y i (amount + m) l c ∧ Span e sig (IdleControl w e sig) j a l c) := by
  obtain ⟨ctx,start,root,restore⟩ := pick.boundary
  have scan := trapRoundTrace (k := j) (sig := sig) p.boot.2.1 p.boot.1 ctx start pick.first
  refine ⟨_,scan.weaken ?_⟩
  rintro l c ⟨path,len,final,kept,data,cache,fr,tried⟩
  have ticks : Span e sig (CheckedTick w e sig b) j a l c :=
    path.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.IdleControl.checked hit
  obtain ⟨cov,atC,_⟩ := ticks.traced pick.actual pick.covered
  have control := path.map fun _ _ _ _ _ hit => hit.1
  have reg := CleanupStep.registration (path.map fun _ _ _ _ _ hit => CleanupStep.trap hit.1.1.1)
    pick.registered p.boot
  refine ⟨⟨⟨amount,j,a,pick,rfl,control,len,kept,data,cache,fr⟩,pick.checked.trans ticks,?_,final,
    kept.root.trans root,restore.scan fr,tried,?_,reg,cov,atC,
    pick.edges.trans (ticks.map fun _ _ _ _ _ step => step.1.step)⟩,path⟩
  · have := pick.length
    omega
  · intro v
    apply Iff.trans _ (pick.live v)
    rw [SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _),
        SlotModel.ProcessRun.Orphan.frame_live (c := a) (.refl _)]
    change (stateWord c.cpu.external v = 1 ∨ stateWord c.cpu.external v = 2) ↔
      (stateWord a.cpu.external v = 1 ∨ stateWord a.cpu.external v = 2)
    rw [stateWord.outside fr]

theorem FaultRound.decisionTrace {amount j : Nat} {a : PlatformState}
    (scan : FaultRound w e sig b k x y i amount j a) (p : Here w e sig b (k+1) y) :
    ∃ m, Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) m j a (fun l z =>
      FaultDecision w e sig b k x y i (amount + m) l z ∧ Span e sig (IdleControl w e sig) j a l z) := by
  obtain ⟨tail,last⟩ := SlotModel.FaultDispatch.finishIdleTrace (k := j) (sig := sig)
    p.boot.2.1 p.boot.1 scan.ctx scan.root scan.tried
  refine ⟨tail,last.history.weaken ?_⟩
  rintro l z ⟨raw,len,out⟩
  have path := raw.map (Q := IdleControl w e sig) fun _ _ _ _ _ hit => ⟨hit.small,hit.control.2⟩
  have ticks : Span e sig (CheckedTick w e sig b) j a l z :=
    path.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.IdleControl.checked hit
  obtain ⟨cov,atZ,_⟩ := ticks.traced scan.actual scan.covered
  have control := path.map fun _ _ _ _ _ hit => hit.1
  have reg := CleanupStep.registration (path.map fun _ _ _ _ _ hit => CleanupStep.trap hit.1.1.1)
    scan.registered p.boot
  refine ⟨⟨⟨amount,j,a,tail,scan,rfl,control,len,out⟩,scan.checked.trans ticks,?_,out.ctx,
    out.kept.root.trans scan.cr3,out.root,?_,reg,cov,atZ,
    scan.edges.trans (ticks.map fun _ _ _ _ _ step => step.1.step)⟩,path⟩
  · have := scan.length
    omega
  · intro v
    apply Iff.trans _ (scan.live v)
    rw [SlotModel.ProcessRun.Orphan.frame_live (c := z) (.refl _),
        SlotModel.ProcessRun.Orphan.frame_live (c := a) (.refl _)]
    change (stateWord z.cpu.external v = 1 ∨ stateWord z.cpu.external v = 2) ↔
      (stateWord a.cpu.external v = 1 ∨ stateWord a.cpu.external v = 2)
    rw [stateWord.frame out.frame]

end Kernel.Proofs.Direct.RunGuardCold
