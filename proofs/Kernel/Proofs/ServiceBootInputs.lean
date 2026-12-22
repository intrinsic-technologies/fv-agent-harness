import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.DmaRunFinish
import Kernel.Proofs.RunServiceRxEmpty
import Kernel.Proofs.DmaColdDevice

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open DmaRun (captureStep)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {req : Option Nat} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {x y : PlatformState} {o : StepObs} {w : InitialWorld} {P : Check}

private theorem read_control (i : Ena.Input) (ctrl : s.nic.ctrl = {readRequest := req}) :
    let r := NicBar.readPhase s i
    serviceControl s i = r ∧ ∃ q, r.nic.ctrl = {readRequest := q} := by
  let r := NicBar.readPhase s i
  have next : ∃ q, r.nic.ctrl = {readRequest := q} := by
    simp only [r,NicBar.readPhase]
    split
    · split
      · refine ⟨none,?_⟩
        simp only [readless]
        split <;> simp only [RunService.field_nic,withCtrl,ctrl]
      · exact ⟨req,ctrl⟩
    · exact ⟨req,ctrl⟩
  obtain ⟨q,h⟩ := next
  refine ⟨?_,q,h⟩
  have no : r.nic.ctrl.adminTail = none := by rw [h]
  have off : r.nic.ctrl.aenqConfigured = false := by rw [h]
  have nil : r.nic.ctrl.pendingEvents = [] := by rw [h]
  have admin : NicBar.adminPhase r i = r := by simp only [NicBar.adminPhase,no]
  rw [NicBar.control_split,admin,NicBar.eventSuffix,NicBar.offerEvent_disabled _ _ (.inr off)]
  simp only [NicBar.sendEvent,nil]
  rfl

theorem bootCaptureGuards (i : Ena.Input)
    (doors : ∀ ev ∈ barEvents cfg m, ev.offset ≠ Reg.rxSqDb)
    (ctrl : (captureStep cfg d m).nic.ctrl = {readRequest := req})
    (addr : DmaRun.ReadTarget (captureStep cfg d m)) :
    DmaRun.Guards cfg d m i ∧
      (applyBar0Writes cfg d m i).nic = (NicBar.readPhase (captureStep cfg d m) i).nic := by
  let a := captureStep cfg d m
  let c := serviceControl a i
  let p := prepareService cfg d m i (barEvents cfg m)
  have admin : a.nic.ctrl.adminTail = none := by rw [show a.nic.ctrl = _ from ctrl]
  have disabled : a.nic.ctrl.aenqConfigured = false := by rw [show a.nic.ctrl = _ from ctrl]
  have fifo : a.nic.ctrl.pendingEvents = [] := by rw [show a.nic.ctrl = _ from ctrl]
  have targets := DmaRun.ControlTargets.cold a i addr admin fifo disabled
  obtain ⟨same,q,h⟩ := read_control i ctrl
  have state : c.nic.ctrl = {readRequest := q} := by
    change (serviceControl (captureStep cfg d m) i).nic.ctrl = _
    rw [same]
    exact h
  have nil : c.nic.ctrl.pendingRx = none := by rw [state]
  have rx : DmaRun.RxCqTarget c.nic := by
    intro _ _ pending
    rw [nil] at pending
    contradiction
  have idle : finishRx c i = c := by simp only [finishRx,nil]
  have prepared : p.nic = c.nic := by
    have keep : p.nic = (finishRx c i).nic :=
      (DmaRun.repaired (finishRx c i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
    rw [keep,idle]
  have tail : p.nic.ctrl.txTail = none := by rw [prepared,state]
  have empty : p.nic.ctrl.txPending = [] := by rw [prepared,state]
  have tx : serviceTx p i = p := by simp only [serviceTx,tail,completeTx,empty]
  have io : (applyBar0Writes cfg d m i).nic = c.nic := by
    change (serviceTx p i).nic = c.nic
    rw [tx,prepared]
  refine ⟨⟨⟨targets,rx⟩,.inr ⟨tail,empty⟩,⟨fun ev mem hit => (doors ev mem hit).elim,?_,rx,
    fun _ => EgressRun.ReadsTx.idle tail empty,RxPost.Targets.empty ?_⟩,DmaRun.AdminGuard.empty admin⟩,?_⟩
  · change a.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg a.ram
    intro pending _
    rw [admin] at pending
    contradiction
  · rw [io,state]
  · exact io.trans (congrArg Kernel.Proofs.Checked.Ena.Step.nic same)

theorem BootCheck.idle (edge : Edge e sig k x y o) (ctrl : x.nic.dev.ctrl = {})
    (quiet : o.mmioWrites = []) : BootCheck e sig k x y o ∧ y.nic.dev = x.nic.dev := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  let a := raiseSignal (sig k) x
  let i := e.nicInput a.stepNum
  let m := t.external.ram
  have raised : a.nic = x.nic := (raised_fields _ _).1
  have idle : a.nic.dev.ctrl = {} := by rw [raised,ctrl]
  have events : barEvents a.nic.cfg m = [] := quiet
  have cap : captureStep a.nic.cfg a.nic.dev m = beginStep a.nic.cfg a.nic.dev m := by
    rw [captureStep,events,List.foldl_nil]
  have state : (captureStep a.nic.cfg a.nic.dev m).nic.ctrl = {} := by rw [cap]; exact idle
  have read : (captureStep a.nic.cfg a.nic.dev m).nic.ctrl.readRequest = none := by rw [state]
  obtain ⟨guards,io⟩ := bootCaptureGuards (req := none) i (by simp [events]) state (.inl read)
  refine ⟨BootInputsAt.of_bus bus guards,?_⟩
  let z := applyBar0Writes a.nic.cfg a.nic.dev m i
  have dev : z.nic = a.nic.dev := by
    rw [show z.nic = _ from io]
    simp only [NicBar.readPhase,read]
    exact congrArg Kernel.Proofs.Checked.Ena.Step.nic cap
  have pool : z.nic.ctrl.rxPool = [] := by rw [dev,idle]
  change (Kernel.Proofs.Checked.Ena.deliverAsyncRx a.nic.cfg z.nic z.ram (e.rxFrames a.stepNum) i).nic = x.nic.dev
  rw [rx_empty_async pool]
  exact dev.trans (congrArg NicState.dev raised)

theorem BootCheck.passive (path : Span e sig P k x j y) (ctrl : x.nic.dev.ctrl = {})
    (quiet : ∀ {n a b obs}, P n a b obs → obs.mmioWrites = []) :
    Span e sig (BootCheck e sig) k x j y ∧ y.nic.dev = x.nic.dev := by
  refine path.fold (fun n z => Span e sig (BootCheck e sig) k x n z ∧ z.nic.dev = x.nic.dev)
    ⟨.zero _ _,rfl⟩ ?_
  rintro n a b obs ⟨hist,eq⟩ edge step
  obtain ⟨chk,post⟩ := BootCheck.idle edge (by rw [eq,ctrl]) (quiet step)
  exact ⟨hist.snoc edge chk,post.trans eq⟩

theorem BootCheck.afterReset (path : Span e sig P k x j y) (pre : DmaCold.Ready x)
    (quiet : ∀ {n a b obs}, P n a b obs → obs.mmioWrites = []) :
    Span e sig (BootCheck e sig) k x j y :=
  (BootCheck.passive path (by rw [pre.dev]; rfl) quiet).1

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem BootCheck.cold (path : Span e sig P k x j y) (pre : Service.Cold w x)
    (quiet : ∀ {n a b obs}, P n a b obs → obs.mmioWrites = []) :
    Span e sig (BootCheck e sig) k x j y :=
  (BootCheck.passive path (by rw [pre.idle]) quiet).1

end Kernel.Proofs.Direct.RunIngress
