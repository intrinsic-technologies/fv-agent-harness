import Kernel.Proofs.RunGuardPhysicalReturnJournal
import Kernel.Proofs.RunGuardPhysicalReclaimOccupied
import Kernel.Proofs.ScheduleRunParkEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PassiveBytes)
open Registry.PC.ReturnJournal (Extra)
open Assembly.Slice (UserResources)
open SlotModel (KernelChecked Selected)
open SlotModel.SysTransition (CanResume badExitCost Reloaded FastResult procWord returnUser)
open Schedule (Logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {k l : Nat} {o : StepObs} {ret ip sp f : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnLog.ofFiltered {n : Nat} {a : View} {Q : View → Prop}
    (h : Registry.PC.ReturnJournal.Cert n a Q) :
    LoaderBoundary.AvoidCert (ReturnLog.Bytes Extra) ScanLog.Mark n a Q := by
  induction h with
  | done ok => exact .done ok
  | issue site pc guard safe _ ih => exact .issue ⟨site.1,site.2⟩ pc guard safe ih

namespace ReturnLog

theorem savedAtFiltered (sel : Selected w e i x) (he : EnvValid c6iMetalLayout e)
    (cert : Registry.PC.ReturnJournal.Cert 152 (view x) (Reloaded i ret (view x)))
    (ordinary : UserAccess.OrdinaryData x.cpu) (mx : FxState.ValidMXCSR x.cpu.MXCSR)
    (prior : UserRun.Prior sig k x)
    (gdt : WordAt x.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (Saved Extra w e sig i (procWord i x.cpu.external 19))
      153 k x (fun l c => FastResult w x i ret (view x) c ∧ UserRun.AtUser w sig l i c) := by
  have plan := follow (k := k) (sig := sig) (P := Extra) sel he (fun _ hp => hp.input)
    (ofFiltered cert) fun _ h => h.tables
  refine (plan.history.map (Q := Saved Extra w e sig i (procWord i x.cpu.external 19))
    (fun _ _ _ _ _ h => .inl h)).bind (m := 1) ?_
  rintro j a ⟨log,_,selected,_,data,z,out,mt⟩
  have path := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.kernel
  have valid := Logged.mxcsr (P := KernelChecked w e sig)
    (log.map fun _ _ _ _ _ s => Logged.ordinary (journal s)) mx
  have last := returnUser selected he out.ready mt (data.ordinary ordinary) valid
    (prior.block path) ((UserRun.TableFrame.block path).gdt gdt)
  apply ((sysret last (mt.pc.trans out.ready.pc)).map
    (Q := Saved Extra w e sig i (procWord i x.cpu.external 19))
    (fun _ _ _ _ _ s => .inr s)).weaken
  rintro _ _ ⟨done,user⟩
  exact ⟨⟨data.trans done.data,a,z,out,mt,done⟩,user⟩
omit [Kernel.Proofs.NetworkConfig] in
theorem keepInput {p : Addr} (h : Bytes Extra p) : Inputs p :=
  h.elim (fun old => Registry.PC.Journal.kept_input old) (fun hp => hp.input)

theorem narrowKernel (s : ScanLog.KernelTick (Bytes Extra) w e sig k x y o) :
    ScanLog.KernelTick (Bytes PassiveBytes) w e sig k x y o := by
  have sub := fun (p : Addr) (hp : Bytes PassiveBytes p) => Registry.PC.ReturnJournal.original hp
  exact ⟨s.kernel,s.control,s.skip,s.rx,s.mxcsr,s.frame.mono sub,
    s.stores.imp_right fun log => log.mono sub⟩

theorem Saved.narrow (s : Saved Extra w e sig i f k x y o) :
    Saved PassiveBytes w e sig i f k x y o :=
  s.imp_left narrowKernel

theorem Fresh.narrow (s : Fresh Extra w e sig k x y o) :
    Fresh PassiveBytes w e sig k x y o :=
  s.imp_left narrowKernel

theorem Saved.keeps (s : Saved Extra w e sig i f k x y o) (hw : valid w) :
    Frame (Bytes Extra) x.cpu.external y.cpu.external := by
  rcases s with tick | last
  · exact tick.frame
  exact last.2.stable.mono fun _ hp => Inputs.stable hw (keepInput hp)

theorem Fresh.keeps (s : Fresh Extra w e sig k x y o) (hw : valid w) :
    Frame (Bytes Extra) x.cpu.external y.cpu.external := by
  rcases s with tick | last
  · exact tick.frame
  exact last.2.stable.mono fun _ hp => Inputs.stable hw (keepInput hp)

end ReturnLog

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkEndpoint.ofReturn (path : Span e sig (RunService.GuardedCpu w e sig) k x l y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (fr : Frame (ReturnLog.Bytes Extra) x.cpu.external y.cpu.external) : ParkEndpoint x y :=
  .guarded path dma (fr.mono fun _ hp => .inr (.inr hp)) fun old =>
    old.frame (fr.mono fun _ hp => .inl (.inl hp))
      (fun v => fr.mono fun _ hp => .inl (.inr (.inl ⟨v,hp⟩)))

theorem ParkEndpoint.saved (hb : Booted pin w e b) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (ReturnLog.Saved Extra w e sig i f) k x l y) : ParkEndpoint x y :=
  .ofReturn (path.map fun _ _ _ _ edge s =>
    ((RankedTick.saved s.narrow).checks (b := b) hb.1 hb.2.1 edge).2) dma
    (path.fold (fun _ a => Frame (ReturnLog.Bytes Extra) x.cpu.external a.cpu.external)
      (.refl _) fun _ _ _ _ prev _ s => prev.trans (s.keeps hb.1))

theorem ParkEndpoint.fresh (hb : Booted pin w e b) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (ReturnLog.Fresh Extra w e sig) k x l y) : ParkEndpoint x y :=
  .ofReturn (path.map fun _ _ _ _ edge s =>
    ((RankedTick.fresh s.narrow).checks (b := b) hb.1 hb.2.1 edge).2) dma
    (path.fold (fun _ a => Frame (ReturnLog.Bytes Extra) x.cpu.external a.cpu.external)
      (.refl _) fun _ _ _ _ prev _ s => prev.trans (s.keeps hb.1))

end Kernel.Proofs.Direct.RunGuardCold
