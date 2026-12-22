import Kernel.Proofs.RunServiceBetween
import Kernel.Proofs.DmaColdDevice
import Kernel.Proofs.RunServiceRxEmpty

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity Kernel.Spec.PageTable
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Unused (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop extends Scheduled e sig b k x where
  tx : EgressRun.BeforeTx e sig b k x
  device : DmaRun.BootIdle x.nic.dev
  cold : x.nic.dev = DmaCold.device ∨ x.nic.dev = { resetting := true }

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {K : Check}
  {t : BusCpu} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem Unused.ready (a : Unused e sig b k x) :
    DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external := by
  rcases a.cold with eq | eq <;> rw [eq] <;>
    exact .empty (.empty rfl rfl rfl rfl) rfl rfl rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Unused.history (a : Unused e sig b k x) :
    DmaRun.UserHistory (traceWith e sig b) (obsWith e sig b) k := by
  have atK := a.actual
  subst x
  have clear : (traceWith e sig b k).nic.dev.ctrl = {} := by
    rcases a.cold with eq | eq <;> rw [eq] <;> rfl
  refine ⟨a.device.read,.inr ⟨?_,?_,a.device.admin⟩,?_,?_,a.tx.cq.prior⟩
  · rw [clear]
  · rw [clear]
  · intro pending
    exact (pending (by rw [clear])).elim
  · intro tail live
    rw [a.device.admin] at live
    contradiction

omit [Kernel.Proofs.NetworkConfig] in
private theorem cold_capture {cfg : Ena.Config} {m : Ram} (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (no : s.nic.rx = none) (ev : MmioWriteEvent) (door : ev.offset = Reg.rxSqDb) :
    (handle s ev).nic = s.nic := by
  let t := setReg s ev.offset sentinel.toNat
  have same : t.nic = s.nic := field_nic s _ _ _ _
  have absent : t.nic.rx = none := by rw [same,no]
  have notify : ioNotify t false ev.value.toNat = t := by
    simp only [ioNotify,Id.run,queue,Bool.false_eq_true,ite_false,absent]
    rfl
  have reset : (ev.offset == Reg.devCtl) = false := by rw [door]; decide
  have read : (ev.offset == Reg.mmioRead) = false := by rw [door]; decide
  have admin : (ev.offset == Reg.aqDb) = false := by rw [door]; decide
  have credit : (ev.offset == Reg.aenqHead) = false := by rw [door]; decide
  have rx : (ev.offset == Reg.rxSqDb) = true := beq_iff_eq.mpr door
  simp only [handle,reset,read,admin,credit,rx,Bool.false_eq_true,ite_false,ite_true]
  split
  · exact same
  · exact (congrArg Kernel.Proofs.Checked.Ena.Step.nic notify).trans same

omit [Kernel.Proofs.NetworkConfig] in
private theorem cold_service (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (no : d.rx = none) (clear : d.ctrl = {})
    (events : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.rxSqDb) :
    (applyBar0Writes cfg d m i).nic = d := by
  let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
  have start : s.nic = d := by
    apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = d) _ _ rfl
    intro t eq ev hit
    exact (cold_capture t (by rw [eq,no]) ev (events ev hit)).trans eq
  let ctl := serviceControl s i
  have control : ctl.nic = d := by
    have phase := DmaRun.quiet_control s i (by rw [start,clear])
      (by rw [start,clear]) (.inr (by rw [start,clear]))
    rcases phase with eq | ⟨_,pending,_⟩
    · exact eq.trans start
    · exact (pending (by rw [start,clear])).elim
  have finish : finishRx ctl i = ctl := by
    have empty : ctl.nic.ctrl.pendingRx = none := by rw [control,clear]
    rw [finishRx,empty]
  let offs := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  let pre := offs.foldl Service.Shadow.repair (finishRx ctl i)
  have before : pre.nic = d := by
    refine (DmaRun.repaired _ _).1.trans ?_
    rw [finish,control]
  have tx : serviceTx pre i = pre := by
    have tail : pre.nic.ctrl.txTail = none := by rw [before,clear]
    have pending : pre.nic.ctrl.txPending = [] := by rw [before,clear]
    simp only [serviceTx,tail,completeTx,pending]
  change (serviceTx pre i).nic = d
  rw [tx,before]

theorem Unused.passive (a : Unused e sig b k x) (hb : Booted pin w e b)
    (step : Edge e sig k x y o) (events : ∀ ev ∈ o.mmioWrites, ev.offset = Reg.rxSqDb) :
    Unused e sig b (k+1) y := by
  have silent : EgressRun.QuietTx k x y o := by
    apply List.filter_eq_nil_iff.mpr
    intro ev hit test
    exact absurd ((events ev hit).symm.trans (beq_iff_eq.mp test)) (by decide)
  have tx := (a.tx.edge hb step silent).2
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  let u := raiseSignal (sig k) x
  let i := e.nicInput u.stepNum
  let io := applyBar0Writes u.nic.cfg u.nic.dev t.external.ram i
  have same : u.nic = x.nic := (raised_fields _ _).1
  have no : u.nic.dev.rx = none := by
    rcases a.cold with eq | eq <;> rw [same,eq] <;> rfl
  have clear : u.nic.dev.ctrl = {} := by
    rcases a.cold with eq | eq <;> rw [same,eq] <;> rfl
  have keep : io.nic = u.nic.dev := cold_service _ _ _ _ no clear events
  have pool : io.nic.ctrl.rxPool = [] := by rw [keep,clear]
  have post : (complete e u t).1.nic.dev = x.nic.dev := by
    change (deliverAsyncRx u.nic.cfg io.nic io.ram (e.rxFrames u.stepNum) i).nic = x.nic.dev
    rw [rx_empty_async pool]
    exact keep.trans (congrArg (fun n : NicState => n.dev) same)
  refine ⟨a.toScheduled.next bus,tx,?_,?_⟩
  · rw [post]; exact a.device
  · rw [post]; exact a.cold

theorem Unused.edge (a : Unused e sig b k x) (hb : Booted pin w e b)
    (step : Edge e sig k x y o) (empty : o.mmioWrites = []) : Unused e sig b (k+1) y := by
  apply a.passive hb step
  rw [empty]
  intro _ hit
  contradiction

theorem Unused.user (a : Unused e sig b k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) :
    Unused e sig b (k+1) (complete e (raiseSignal (sig k) x) t).1 :=
  a.edge hb ret.step.retire (UserRun.mmio_empty hb.1 a.armed.events ret.writes)

theorem Unused.through (a : Unused e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y) (quiet : ∀ {l c d obs}, K l c d obs → obs.mmioWrites = []) :
    Unused e sig b j y :=
  path.fold (Unused e sig b) a fun _ _ _ _ pre edge chk => pre.edge hb edge (quiet chk)

inductive UserBoundary (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  | unused : Unused e sig b k x → UserBoundary w e sig b k x
  | between {h : Nat} : Between e sig b h k x → UserBoundary w e sig b k x
  | teardown {h : Nat} : Runtime e sig b h k x →
      EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x →
      UserBoundary w e sig b k x

theorem UserBoundary.facts (a : UserBoundary w e sig b k x) :
    DmaRun.UserHistory (traceWith e sig b) (obsWith e sig b) k ∧
      EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x ∧
      DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external := by
  cases a with
  | unused pre => exact ⟨pre.history,.idle pre.device.tail pre.device.pending,pre.ready⟩
  | between pre => exact ⟨pre.idle.history.userHistory,pre.debt,pre.toResident.ready⟩
  | teardown pre debt => exact ⟨pre.history.userHistory,debt,pre.toResident.ready⟩

end Kernel.Proofs.Direct.RunService
