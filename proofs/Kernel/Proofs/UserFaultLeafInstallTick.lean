import Kernel.Proofs.ScheduleRunParkInstallCurrent
import Kernel.Proofs.ScheduleRunParkSwitchTrace
import Kernel.Proofs.UserFaultSurvivorRestorePoint
import Kernel.Proofs.PrepCleanupFollowRichMx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (InstallTick RestoreTick)
open NetRun.DenialVisit (Widen PassiveBytes)
open Direct.LoaderBoundary (Avoids AvoidCert)
open Registry.PC.Journal (kept kept_input)
open SlotModel (Ready DataKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop} {v : Fin 16}

structure FaultInstallEffect (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x y : PlatformState) (o : StepObs) : Prop where
  rows : SlotModel.SysTransition.NoRowChange x y
  rx : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  accounts : Frame ParkAccounts x.cpu.external y.cpu.external
  source : (Frame PassiveBytes x.cpu.external y.cpu.external ∧
    ((∃ w, SlotModel.Trap.Interruption w e sig k x y o) ∨
      Avoids PassiveBytes (storesAt e (raiseSignal (sig k) x)))) ∨ ParkPublished e sig k x y

def FaultInstallTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => InstallTick w e sig k x y o ∧ FaultInstallEffect e sig k x y o

def FaultInstallStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16) : Check :=
  fun k x y o => FaultInstallTick w e sig k x y o ∨ ParkSwitchTick w e sig (some v) k x y o

theorem FaultInstallEffect.normal (rows : SlotModel.SysTransition.NoRowChange a c)
    (rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame PassiveBytes a.cpu.external c.cpu.external)
    (src : (∃ w, SlotModel.Trap.Interruption w e sig k a c o) ∨
      Avoids PassiveBytes (storesAt e (raiseSignal (sig k) a))) :
    FaultInstallEffect e sig k a c o :=
  ⟨rows,rx,fr.mono (fun _ hp => .inr hp),.inl ⟨fr,src⟩⟩

theorem FaultInstallEffect.pause (hw : valid w) (s : SlotModel.Trap.Interruption w e sig k a c o)
    (rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : FaultInstallEffect e sig k a c o :=
  .normal (.trap (.inl s) (s.stable.mono fun _ hp => Inputs.stable hw (parkRowInput hp)) (.inl s))
    rx (s.stable.mono fun _ hp => Inputs.stable hw (PassiveBytes.input hp)) (.inl ⟨w,s⟩)

theorem FaultInstallEffect.clean (ha : Ready w e a)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) a)) (rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame (Resume.StableByte w) a.cpu.external c.cpu.external)
    (empty : storesAt e (raiseSignal (sig k) a) = []) : FaultInstallEffect e sig k a c o :=
  .normal (.issue ha clear (fr.mono fun _ hp => Inputs.stable ha.world (parkRowInput hp))
    (fun _ _ mem => by rw [empty] at mem; contradiction))
    rx (fr.mono fun _ hp => Inputs.stable ha.world (PassiveBytes.input hp))
    (.inr (by rw [empty]; exact .nil))

theorem FaultInstallStep.restore (h : FaultInstallStep w e sig v k a c o) :
    RestoreTick w e sig v k a c o := by
  rcases h with t | s
  · exact .inl t.1
  · exact .inr s.root

theorem FaultInstallStep.away (h : FaultInstallStep w e sig v k a c o) :
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  rcases h with t | s
  · exact t.2.rx
  · exact s.rx

def InstallCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
    SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
    ∃ x, ParkInstallCert n x Q ∧ SlotModel.Trap.Matches x (view c)

theorem installNormal :
    Resume.Normal e sig (FaultInstallTick w e sig) (Resume.Eligible sig) (InstallCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    have trapSite : SlotModel.Trap.Site pc op := .ofSlot mark.site.original.site
    obtain ⟨guard',eq⟩ := trapSite.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) h ba clear (atSite.symm ▸ trapSite) guard'
    have same : c.cpu.MXCSR = a.cpu.MXCSR := ret.mxcsrOf mark.site.original.stable
    rw [eq] at res
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue
    have files : Frame kept a.cpu.external c.cpu.external :=
      SlotModel.FaultDispatch.PrepCleanup.trapIssueFrame (P := kept) issue ret.before.world svc
        (fun _ hp => kept_input hp) fun p v hit hp => (safe _).2 p v hit (.inl hp)
    have passive : Frame PassiveBytes a.cpu.external c.cpu.external :=
      SlotModel.FaultDispatch.PrepCleanup.trapIssueFrame (P := PassiveBytes) issue ret.before.world
        svc (fun _ hp => PassiveBytes.input hp) fun p v hit hp => (safe _).2 p v hit (.inr hp)
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      issue.beforeStore (safe _).1
    have rows : SlotModel.SysTransition.NoRowChange a c := by
      have stores : Avoids BootRows (storesAt e (raiseSignal (sig k) a)) := by
        rw [issue.log]
        exact (safe _).mono fun _ hp => .inl (.inr (NetRun.DenialVisit.rowFileBytes hp))
      exact .issue h clear (files.mono fun _ hp => .inr (NetRun.DenialVisit.rowFileBytes hp)) stores.2
    have log : Avoids PassiveBytes (storesAt e (raiseSignal (sig k) a)) := by
      rw [issue.log]
      exact (safe _).mono fun _ hp => .inr hp
    have control : RunControl a := ⟨fun _ => atSite.symm ▸ trapSite.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨.inr ⟨.inr ⟨op,ret⟩,control⟩,files,before⟩,
        fun hit => mark.site.skip (atSite.symm.trans hit)⟩,
        .normal rows (fun hit => mark.rx (atSite.symm.trans hit)) passive (.inr log)⟩,
      ⟨post,bc,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem installPauses (handler : SlotModel.Trap.Handler w e sig) :
    Resume.Pauses e sig (FaultInstallTick w e sig) (Resume.Eligible sig) (InstallCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP ∧ Registry.PC.skip a ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ mark hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ mark.site.original.site.bytes.1,
        fun hit => mark.site.skip (atSite.symm.trans hit),fun hit => mark.rx (atSite.symm.trans hit)⟩
  have before : RunControl a := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip.1 go
  have enter := (SlotModel.Trap.Interruption.enter p).mxcsr
  have leave := (SlotModel.Trap.Interruption.leave p).mxcsr
  have noD : Registry.PC.skip d := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  have awayD : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rw [p.trip.delivery.rip]
    decide
  have hw := p.before.world
  exact ⟨_,c,p.trip.detour
      ⟨⟨⟨.inr ⟨.inl (.enter p),before⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.enter p),
          (SlotModel.Trap.Interruption.enter p).beforeStore⟩,ip.2.1⟩,
        .pause hw (.enter p) ip.2.2⟩
      ⟨⟨⟨.inr ⟨.inl (.leave p),SlotModel.FaultDispatch.Journal.mid p⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.leave p),
          (SlotModel.Trap.Interruption.leave p).beforeStore⟩,noD⟩,
        .pause hw (.leave p) awayD⟩,
    ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
      cache.trans p.caches,(leave.trans enter).trans mx,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followInstall (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : ParkInstallCert n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (FaultInstallTick w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) := by
  have start : InstallCursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := InstallCursor w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start installNormal
    (installPauses (SlotModel.Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.RunGuardCold
