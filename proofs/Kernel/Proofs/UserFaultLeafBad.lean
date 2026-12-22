import Kernel.Proofs.UserFaultLeafRestore
import Kernel.Proofs.UserFaultLeafBadJournal
import Kernel.Proofs.RunGuardPhysicalReleasePlan
import Kernel.Proofs.UserFaultLeafInstallTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Widen PassiveBytes)
open Direct.LoaderBoundary (Avoids AvoidCert)
open Registry.PC.Journal (kept kept_input)
open SlotModel (Ready DataKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

def FaultRichTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => SlotModel.FaultDispatch.PrepCleanup.RichStep w e sig k x y o ∧
    FaultInstallEffect e sig k x y o

theorem FaultRichTick.install (h : FaultRichTick w e sig k a c o) : FaultInstallTick w e sig k a c o :=
  ⟨SlotModel.FaultDispatch.InstallTick.ofRich h.1,h.2⟩

def RichCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
    SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
    ∃ x, ParkInstallCert n x Q ∧ SlotModel.Trap.Matches x (view c)

theorem richNormalPhys :
    Resume.Normal e sig (FaultRichTick w e sig) (Resume.Eligible sig) (RichCursor w e b Q)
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
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨⟨.inr ⟨op,ret⟩,control⟩,files,before⟩,
        fun hit => mark.site.skip (atSite.symm.trans hit)⟩,
        .normal rows (fun hit => mark.rx (atSite.symm.trans hit)) passive (.inr log)⟩,
      ⟨post,bc,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem richPausesPhys (handler : SlotModel.Trap.Handler w e sig) :
    Resume.Pauses e sig (FaultRichTick w e sig) (Resume.Eligible sig) (RichCursor w e b Q)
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
      ⟨⟨⟨⟨.inl (.enter p),before⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.enter p),
          (SlotModel.Trap.Interruption.enter p).beforeStore⟩,ip.2.1⟩,
        .pause hw (.enter p) ip.2.2⟩
      ⟨⟨⟨⟨.inl (.leave p),SlotModel.FaultDispatch.Journal.mid p⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.leave p),
          (SlotModel.Trap.Interruption.leave p).beforeStore⟩,noD⟩,
        .pause hw (.leave p) awayD⟩,
    ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
      cache.trans p.caches,(leave.trans enter).trans mx,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followRichPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : ParkInstallCert n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (FaultRichTick w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) := by
  have start : RichCursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := RichCursor w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start richNormalPhys
    (richPausesPhys (SlotModel.Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtBadExit CanResume badExitCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l : Nat}
  {b f : PlatformState} {v : Fin 16} {fs : Addr}

theorem FaultLoaded.richBadFromPhys {ret : Addr} {n : Nat} (h : FaultLoaded w e v fs b f)
    (he : EnvValid c6iMetalLayout e)
    (cert : RunGuardCold.ParkInstallCert n (view f) (AtBadExit v ret (view f))) :
    Resume.PlanCost e sig (RunGuardCold.FaultRichTick w e sig) n l f (fun m g =>
        Span e sig (RunGuardCold.FaultRichTick w e sig) l f m g ∧ l + n ≤ m ∧
        Context w e g ∧ g.cpu.CR3 = c6iMetalLayout.slotPml4 v ∧ Kept f g ∧ DataKept f g ∧
        ∃ y, AtBadExit v ret (view f) y ∧ Trap.Matches y (view g)) := by
  have plan := RunGuardCold.followRichPhys (k := l) (sig := sig) he h.ctx.ready h.ctx.back
    h.ctx.segments cert (.refl _)
  apply plan.history.weaken
  rintro m g ⟨path,lo,ready,back,_,keep,data,cache,_,y,atb,mt⟩
  have tables : Frame BootPT.area f.cpu.external g.cpu.external :=
    atb.tables.trans (mt.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp)
  exact ⟨path,lo,h.ctx.transfer ready back keep data (cache.cs h.ctx.cs) (cache.stack h.ctx.ss) tables,
    keep.root.trans h.root,keep,data,y,atb,mt⟩

theorem FaultLoaded.richBadReturnPhys {ret : Addr} (h : FaultLoaded w e v fs b f)
    (he : EnvValid c6iMetalLayout e) (hret : ret = 0x20749b ∨ ret = 0x2071d0)
    (word : memLoad f.cpu.external 0x123ff48 64 = ret)
    (mode : memLoad f.cpu.external (modeAddr v) 32 = 0)
    (bad : ¬ CanResume v f.cpu.external) :
    Resume.PlanCost e sig (RunGuardCold.FaultRichTick w e sig)
      (badExitCost v f.cpu.external) l f (fun m g =>
        Span e sig (RunGuardCold.FaultRichTick w e sig) l f m g ∧ l + badExitCost v f.cpu.external ≤ m ∧
        Context w e g ∧ g.cpu.CR3 = c6iMetalLayout.slotPml4 v ∧ Kept f g ∧ DataKept f g ∧
        ∃ y, AtBadExit v ret (view f) y ∧ Trap.Matches y (view g)) := by
  rcases hret with rfl | rfl
  · have cert := RunGuardCold.ScanLog.otherSites (Registry.PC.PhysicalJournal.badFault
      (h.selection word mode) (restoreCurrent h.atRestore) bad)
    exact h.richBadFromPhys (l := l) (sig := sig) he cert
  · have cert := RunGuardCold.ScanLog.otherSites (Registry.PC.PhysicalJournal.badSelection
      (h.fastSelection word mode) (restoreCurrent h.atRestore) bad)
    exact h.richBadFromPhys (l := l) (sig := sig) he cert

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
