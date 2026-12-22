import Kernel.Proofs.NicExecPrePostInputs
import Kernel.Proofs.IngressRunBefore
import Kernel.Proofs.RunServicePreparing
import Kernel.Proofs.IngressRunAbsent

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open NicBar (ConfigBytes AdminRegs AenqRegs)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j : Nat} {o : StepObs} {P : Check} {t : BusCpu}

structure CommandKeep (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x y : PlatformState) (o : StepObs) : Prop where
  edge : CommandEdge e sig k x y o
  cpu : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame RunService.CqPage x.cpu.external m

theorem CommandKeep.writable (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (silent : o.mmioWrites = [])
    (cpu : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
      Frame x.nic.cfg.writable x.cpu.external m) :
    CommandKeep e sig k x y o := by
  obtain ⟨m,ret,fr⟩ := cpu
  refine ⟨.quiet silent ⟨m,ret,fr.mono fun _ hp => .inr hp⟩,m,ret,fr.mono ?_⟩
  intro p hp
  left
  rw [dma]
  exact RunService.cq_dma hp

theorem CommandKeep.door {off : Nat} {v : BitVec 32} {val : UInt32}
    (loc : off = Reg.aqDb ∨ off = Reg.aenqHead)
    (event : o.mmioWrites = [⟨off,val⟩])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (NicBar.store x.cpu.external off v)) :
    CommandKeep e sig k x y o := by
  have bound : off + 4 ≤ 0x2000 := by rcases loc with rfl | rfl <;> decide
  refine ⟨.door loc event ret,_,ret,away _ (0xa8000000 + off) v (by omega) ?_⟩
  intro p store cq
  unfold Window at store
  unfold RunService.CqPage Window at cq
  omega

theorem CommandKeep.bus (h : CommandKeep e sig k x y o)
    (step : BusStep e (raiseSignal (sig k) x) t) :
    Frame RunService.CqPage x.cpu.external t.external.ram := by
  obtain ⟨m,ret,frame⟩ := h.cpu
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact frame

structure BeforePostBase (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop extends RunService.Scheduled e sig b k x where
  history : RunIngress.BeforePosts e sig b k x
  pool : x.nic.dev.ctrl.rxPool = []
  pending : x.nic.dev.ctrl.pendingRx = none
  backlog : x.nic.dev.ctrl.rxBacklog = []

structure BeforePost (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop extends BeforePostBase e sig b k x where
  admin : AdminRegs x.nic.cfg x.cpu.external
  aenq : AenqRegs x.nic.cfg x.cpu.external
  read : x.nic.dev.ctrl.readRequest = none
  tail : x.nic.dev.ctrl.txTail = none
  txPending : x.nic.dev.ctrl.txPending = []

theorem BeforePost.noBuffers (h : BeforePost e sig b k x) : NoBuffers x :=
  ⟨h.dma,h.pool,h.pending,h.admin,h.aenq,h.read,h.tail,h.txPending⟩

theorem BeforePost.retire (h : BeforePost e sig b k x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (events : Admin.CommandEvents (barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram))
    (cpu : Frame ConfigBytes x.cpu.external t.external.ram) :
    let y := (complete e (raiseSignal (sig k) x) t).1
    BeforePost e sig b (k+1) y ∧ Frame RunService.CqPage t.external.ram y.cpu.external := by
  let z := raiseSignal (sig k) x
  have same := raised_fields (sig k) x
  have start : NoBuffers z := h.noBuffers.raise (sig k)
  have before : RunIngress.BeforeRx e z t :=
    .inr (start.idle.io events (e.nicInput z.stepNum)).idle.pool
  have prior := h.history.path.snoc bus.retire (before.edge bus bus.retire)
  rw [← same.2.2.2.2.1] at cpu
  obtain ⟨post,back,frame⟩ := start.service e t events cpu
  have empty : z.nic.dev.ctrl.rxBacklog = [] := by
    unfold z
    rw [same.1,h.backlog]
  exact ⟨⟨⟨h.toScheduled.next bus,⟨prior⟩,post.pool,post.pending,back empty⟩,
    post.admin,post.aenq,post.read,post.tail,post.txPending⟩,
    frame.mono fun _ hp => PrePostByte.rx hp⟩

theorem BeforePost.edge (h : BeforePost e sig b k x) (step : Edge e sig k x y o)
    (guard : CommandEdge e sig k x y o) :
    BeforePost e sig b (k+1) y ∧
      ∀ t, BusStep e (raiseSignal (sig k) x) t → Frame RunService.CqPage t.external.ram y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  obtain ⟨after,frame⟩ := h.retire bus guard.events (guard.registers.cpu bus.ram)
  refine ⟨after,?_⟩
  intro u issue
  rw [Option.some.inj (issue.ram.symm.trans bus.ram)]
  exact frame

theorem BeforePost.through (h : BeforePost e sig b k x) (path : Span e sig P k x j y)
    (guards : ∀ {i a c obs}, P i a c obs → CommandEdge e sig i a c obs) :
    BeforePost e sig b j y :=
  path.fold (BeforePost e sig b) h fun _ _ _ _ pre step q => (pre.edge step (guards q)).1

theorem BeforePost.inputs (h : BeforePost e sig b k x) (step : Edge e sig k x y o)
    (guard : CommandEdge e sig k x y o) : RunIngress.BootFrameAt e (raiseSignal (sig k) x) :=
  h.noBuffers.inputs step guard

theorem BeforePost.preserved (h : BeforePost e sig b k x) (path : Span e sig P k x j y)
    (checks : ∀ {i} {a c : PlatformState} {obs}, a.nic.cfg.dma = c6iMetalLayout.nicDma →
      P i a c obs → CommandKeep e sig i a c obs) :
    BeforePost e sig b j y ∧ Frame RunService.CqPage x.cpu.external y.cpu.external := by
  refine path.fold (fun l z => BeforePost e sig b l z ∧
    Frame RunService.CqPage x.cpu.external z.cpu.external) ⟨h,.refl _⟩ ?_
  rintro _ _ _ _ ⟨pre,frame⟩ edge q
  have chk := checks pre.dma q
  obtain ⟨next,keep⟩ := pre.edge edge chk.edge
  obtain ⟨u,bus,_⟩ := retired_iff.mp edge
  exact ⟨next,frame.trans ((chk.bus bus).trans (keep u bus))⟩

theorem BeforePost.prepare (h : BeforePost e sig b k x) (zero : RunService.ClearCq x.cpu.external)
    (queue : x.nic.dev.rx = some NicBar.firstRx) (enabled : RunService.Enabled x.nic.dev)
    (free : x.nic.dev.ctrl.adminTail = none) (tx : EgressRun.TxProgrammed x.nic.dev) :
    RunService.Preparing e sig b k x := by
  refine ⟨h.toScheduled,enabled,⟨queue,h.pool,h.pending,h.backlog⟩,zero,
    ⟨h.admin,h.aenq,tx,h.read,?_⟩,⟨h.read,free,h.tail,h.txPending⟩⟩
  intro tail pending
  rw [free] at pending
  contradiction

end Kernel.Proofs.Direct.NicExec
