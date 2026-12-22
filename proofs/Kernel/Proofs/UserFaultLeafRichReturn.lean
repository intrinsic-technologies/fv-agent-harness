import Kernel.Proofs.UserFaultLeafBad
import Kernel.Proofs.RunGuardPhysicalReturnJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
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
  {a b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

abbrev ReturnCert := AvoidCert Registry.PC.ReturnJournal.kept ScanLog.Mark

omit [Kernel.Proofs.NetworkConfig] in
theorem returnKeptInput {p : Addr} (hp : Registry.PC.ReturnJournal.kept p) : Inputs p :=
  hp.elim kept_input Registry.PC.ReturnJournal.Extra.input

def FaultReturnTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => FaultRichTick w e sig k x y o ∧
    Frame Registry.PC.ReturnJournal.kept x.cpu.external y.cpu.external

def ReturnCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
    SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
    ∃ x, ReturnCert n x Q ∧ SlotModel.Trap.Matches x (view c)

theorem returnNormalPhys :
    Resume.Normal e sig (FaultReturnTick w e sig) (Resume.Eligible sig) (ReturnCursor w e b Q)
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
    have full : Frame Registry.PC.ReturnJournal.kept a.cpu.external c.cpu.external :=
      SlotModel.FaultDispatch.PrepCleanup.trapIssueFrame (P := Registry.PC.ReturnJournal.kept)
        issue ret.before.world svc (fun _ hp => returnKeptInput hp)
        fun p v hit hp => (safe _).2 p v hit hp
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      issue.beforeStore (safe _).1
    have rows : SlotModel.SysTransition.NoRowChange a c := by
      have stores : Avoids BootRows (storesAt e (raiseSignal (sig k) a)) := by
        rw [issue.log]
        exact (safe _).mono fun _ hp => .inl (.inr (NetRun.DenialVisit.rowFileBytes hp))
      exact .issue h clear (full.mono fun _ hp => .inl (.inr (NetRun.DenialVisit.rowFileBytes hp))) stores.2
    have log : Avoids PassiveBytes (storesAt e (raiseSignal (sig k) a)) := by
      rw [issue.log]
      exact (safe _).mono fun _ hp => .inr (.inl hp)
    have control : RunControl a := ⟨fun _ => atSite.symm ▸ trapSite.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,control⟩,full.mono fun _ hp => .inl hp,before⟩,
        fun hit => mark.site.skip (atSite.symm.trans hit)⟩,
        .normal rows (fun hit => mark.rx (atSite.symm.trans hit))
          (full.mono fun _ hp => .inr (.inl hp)) (.inr log)⟩,full⟩,
      ⟨post,bc,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem returnPausesPhys (handler : SlotModel.Trap.Handler w e sig) :
    Resume.Pauses e sig (FaultReturnTick w e sig) (Resume.Eligible sig) (ReturnCursor w e b Q)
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
      ⟨⟨⟨⟨⟨.inl (.enter p),before⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.enter p),
          (SlotModel.Trap.Interruption.enter p).beforeStore⟩,ip.2.1⟩,
        .pause hw (.enter p) ip.2.2⟩,
        (SlotModel.Trap.Interruption.enter p).stable.mono fun _ hp => Inputs.stable hw (returnKeptInput hp)⟩
      ⟨⟨⟨⟨⟨.inl (.leave p),SlotModel.FaultDispatch.Journal.mid p⟩,
          SlotModel.FaultDispatch.PrepCleanup.pauseKept (.leave p),
          (SlotModel.Trap.Interruption.leave p).beforeStore⟩,noD⟩,
        .pause hw (.leave p) awayD⟩,
        (SlotModel.Trap.Interruption.leave p).stable.mono fun _ hp => Inputs.stable hw (returnKeptInput hp)⟩,
    ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
      cache.trans p.caches,(leave.trans enter).trans mx,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followReturnPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : SlotModel.Trap.Segments b)
    (proof : ReturnCert n x Q) (mt : SlotModel.Trap.Matches x (view b)) :
    Resume.PlanCost e sig (FaultReturnTick w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ SlotModel.Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ SlotModel.Trap.Matches y (view c)) := by
  have start : ReturnCursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := ReturnCursor w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start returnNormalPhys
    (returnPausesPhys (SlotModel.Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.RunGuardCold
