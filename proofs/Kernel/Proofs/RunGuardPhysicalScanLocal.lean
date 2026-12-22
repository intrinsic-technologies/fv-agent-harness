import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.RunGuardPhysicalFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open NetRun.DenialVisit (ServiceCut)
open SlotModel.FaultDispatch (IdleControl idle_scan boot_outside)
open SlotModel.Schedule (ScanReturn IdlePoll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {k l j m amount : Nat} {i : Fin 16} {ret : Addr}
  {dest : Option (Fin 16)} {V : Resume.Post}

theorem parkScanEnd (hb : Booted pin w e b)
    (act : traceWith e sig b k = x) (cv : CoveredPrefix e sig b k)
    (svc : ServiceCut (traceWith e sig b) k) (log : Span e sig (ParkScanTick w e sig dest) k x l y) :
    ParkEndpoint x y ∧ ServiceCut (traceWith e sig b) l := by
  obtain ⟨ep,slots⟩ := ParkEndpoint.scan hb.1 (restoreDma hb act) log
  have roles : ServiceRoles x y := log.fold (fun _ u => ServiceRoles x u) (.refl x)
    fun _ _ _ _ prior _ s => prior.trans (.frame ((s.frame hb.1).mono fun _ hp => .inl (.inl hp)))
  exact ⟨ep,roles.kernel svc act cv log (fun s => s.root.1.1.1.priv.2) (slots 0).saved⟩

theorem trapScanLocal (hb : Booted pin w e b)
    (act : traceWith e sig b k = x) (cv : CoveredPrefix e sig b k)
    (svc : ServiceCut (traceWith e sig b) k)
    (path : Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) m k x V) :
    Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) m k x
      (fun t z => V t z ∧ ParkEndpoint x z ∧ ServiceCut (traceWith e sig b) t) := by
  apply path.history.weaken
  rintro t z ⟨log,_,out⟩
  exact ⟨out,parkScanEnd hb act cv svc
    (log.map (Q := ParkScanTick w e sig none) fun _ _ _ _ _ s => .inl s)⟩

theorem FaultPick.roundLocal (pick : FaultPick w e sig b k x y i amount j a)
    (p : Here w e sig b (k+1) y) (svc : ServiceCut (traceWith e sig b) j) :
    ∃ n, Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) n j a (fun t z =>
      (FaultRound w e sig b k x y i (amount + n) t z ∧ Span e sig (IdleControl w e sig) j a t z) ∧
      ParkEndpoint a z ∧ ServiceCut (traceWith e sig b) t) := by
  obtain ⟨n,path⟩ := pick.roundTrace p
  exact ⟨n,trapScanLocal p.boot pick.actual pick.covered svc path⟩

theorem FaultRound.decisionLocal (scan : FaultRound w e sig b k x y i amount j a)
    (p : Here w e sig b (k+1) y) (svc : ServiceCut (traceWith e sig b) j) :
    ∃ n, Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) n j a (fun t z =>
      (FaultDecision w e sig b k x y i (amount + n) t z ∧ Span e sig (IdleControl w e sig) j a t z) ∧
      ParkEndpoint a z ∧ ServiceCut (traceWith e sig b) t) := by
  obtain ⟨n,path⟩ := scan.decisionTrace p
  exact ⟨n,trapScanLocal p.boot scan.actual scan.covered svc path⟩

theorem Vacant.enterTrace (vac : Vacant w e sig b k x)
    (none : ScanReturn false ret 0xffffffff (view x)) :
    Resume.PlanCost e sig (ScanLog.TrapTick ScanLog.kept w e sig) 10 k x (fun l z =>
      Vacant w e sig b l z ∧ IdlePoll ret (view z)) := by
  have cert := ScanLog.DirectProof.SlotModel.FaultDispatch.idleEntryCert none
  have ctx := vac.ctx
  apply (ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler vac.boot.2.1)
    ctx.ready ctx.back ctx.segments (fun _ hp => Inputs.stable vac.boot.1 (ScanLog.input hp))
    cert (.refl _)).history.weaken
  rintro _ z ⟨log,_,ready,back,_,keep,data,cache,_,_,⟨poll,fr⟩,mt⟩
  have outside := fr.trans (mt.mem.mono fun _ hp => hp.1)
  have ctx' := ctx.transfer ready back keep data (cache.cs ctx.cs) (cache.stack ctx.ss)
    (outside.mono fun _ hp => boot_outside hp)
  exact ⟨vac.advance (log.map fun _ _ _ _ _ s => s.small) ctx' keep
    (outside.mono fun _ hp => idle_scan hp),poll.matched mt⟩

end Kernel.Proofs.Direct.RunGuardCold
