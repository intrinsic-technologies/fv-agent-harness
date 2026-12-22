import Kernel.Proofs.UserCopyScanMark
import Kernel.Proofs.UserFaultLeafRichReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold (FaultInstallTick FaultRichTick FaultReturnTick returnKeptInput)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (Widen PassiveBytes)
open Direct.LoaderBoundary (Avoids AvoidCert)
open Registry.PC.Journal (kept_input)
open SlotModel (Ready DataKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {P : Addr → Prop} {x : View} {Q : View → Prop}

def FaultJournalStep (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  WithNoEntry (fun k x y o => FaultRichTick w e sig k x y o ∧ Frame P x.cpu.external y.cpu.external)

def FaultJournalCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
    SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
    ∃ x, AvoidCert P ScanMark n x Q ∧ SlotModel.Trap.Matches x (view c)

theorem faultJournalNormal (input : ∀ q, P q → Inputs q)
    (incl : ∀ q, Widen Registry.PC.Journal.kept q → P q) :
    Resume.Normal e sig (FaultJournalStep P w e sig) (Resume.Eligible sig) (FaultJournalCursor P w e b Q)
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
    have full : Frame P a.cpu.external c.cpu.external :=
      SlotModel.FaultDispatch.PrepCleanup.trapIssueFrame (P := P)
        issue ret.before.world svc input
        fun p v hit hp => (safe _).2 p v hit hp
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      issue.beforeStore (safe _).1
    have rows : SlotModel.SysTransition.NoRowChange a c := by
      have sub : ∀ q, BootRows q → P q :=
        fun q hp => incl q (.inl (.inr (NetRun.DenialVisit.rowFileBytes hp)))
      have stores : Avoids BootRows (storesAt e (raiseSignal (sig k) a)) := by
        rw [issue.log]
        exact (safe _).mono sub
      exact .issue h clear (full.mono sub) stores.2
    have log : Avoids PassiveBytes (storesAt e (raiseSignal (sig k) a)) := by
      rw [issue.log]
      exact (safe _).mono fun _ hp => incl _ (.inr hp)
    have control : RunControl a := ⟨fun _ => atSite.symm ▸ trapSite.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,control⟩,full.mono fun _ hp => incl _ (.inl hp),before⟩,
        fun hit => mark.site.skip (atSite.symm.trans hit)⟩,
        .normal rows (fun hit => mark.rx (atSite.symm.trans hit))
          (full.mono fun _ hp => incl _ (.inr hp)) (.inr log)⟩,full⟩,atSite.symm ▸ mark.other⟩,
      ⟨post,bc,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem faultJournalPauses (input : ∀ q, P q → Inputs q)
    (handler : SlotModel.Trap.Handler w e sig) :
    Resume.Pauses e sig (FaultJournalStep P w e sig) (Resume.Eligible sig) (FaultJournalCursor P w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP ∧ Registry.PC.skip a ∧ NoEntry a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ mark hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      exact ⟨atSite.symm ▸ mark.site.original.site.bytes.1,
        fun hit => mark.site.skip (atSite.symm.trans hit),atSite.symm ▸ mark.other⟩
  have before : RunControl a := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip.1 go
  have enter := (SlotModel.Trap.Interruption.enter p).mxcsr
  have leave := (SlotModel.Trap.Interruption.leave p).mxcsr
  have noD : Registry.PC.skip d := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  have awayD : NoEntry d.cpu.RIP := by
    unfold NoEntry
    rw [p.trip.delivery.rip]
    decide
  have hw := p.before.world
  exact ⟨_,c,p.trip.detour
      ⟨⟨⟨⟨⟨⟨.inl (.enter p),before⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.enter p),
          (SlotModel.Trap.Interruption.enter p).beforeStore⟩,ip.2.1⟩,
        .pause hw (.enter p) ip.2.2.1⟩,
        (SlotModel.Trap.Interruption.enter p).stable.mono fun _ hp => Inputs.stable hw (input _ hp)⟩,ip.2.2⟩
      ⟨⟨⟨⟨⟨⟨.inl (.leave p),SlotModel.FaultDispatch.Journal.mid p⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.leave p),
          (SlotModel.Trap.Interruption.leave p).beforeStore⟩,noD⟩,
        .pause hw (.leave p) awayD.1⟩,
        (SlotModel.Trap.Interruption.leave p).stable.mono fun _ hp => Inputs.stable hw (input _ hp)⟩,awayD⟩,
    ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
      cache.trans p.caches,(leave.trans enter).trans mx,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followFaultJournal (input : ∀ q, P q → Inputs q)
    (incl : ∀ q, Widen Registry.PC.Journal.kept q → P q)
    (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : AvoidCert P ScanMark n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (FaultJournalStep P w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) := by
  have start : FaultJournalCursor P w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := FaultJournalCursor P w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (faultJournalNormal input incl)
    (faultJournalPauses input (SlotModel.Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,mx,y,out,my⟩

theorem followReturnPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : AvoidCert Registry.PC.ReturnJournal.kept ScanMark n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (WithNoEntry (FaultReturnTick w e sig)) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) :=
  followFaultJournal (fun _ hp => returnKeptInput hp)
    (fun _ hp => hp.elim Or.inl (fun p => .inr (.inl p))) he h back seg proof mt

theorem followRichPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : ParkInstallCert n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (WithNoEntry (FaultRichTick w e sig)) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) :=
  (followFaultJournal (Widen.input (fun _ => kept_input)) (fun _ hp => hp)
    he h back seg proof mt).map fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩

theorem followInstall (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : ParkInstallCert n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (WithNoEntry (FaultInstallTick w e sig)) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) :=
  (followRichPhys he h back seg proof mt).map fun _ _ _ _ _ s => ⟨s.1.install,s.2⟩

end Kernel.Proofs.Direct.CopyGuard
