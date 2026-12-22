import Kernel.Proofs.NicAdminSubmitPoll
import Kernel.Proofs.NicExecAttrHost
import Kernel.Proofs.DmaRunPollAccepted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c x y model : PlatformState} {i j k l h : Nat} {o : StepObs}
  {m n : Ram} {s ptr ret : Addr} {cmd : ByteArray}

theorem PollEdge.retired (chk : PollEdge w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    ∃ r, retiredMemory e (raiseSignal (sig k) x) = some r ∧
      Frame AdminInput x.cpu.external r ∧ Frame NicBar.ConfigBytes x.cpu.external r := by
  obtain ⟨r,cpu,fr⟩ := chk.cpu
  refine ⟨r,cpu,fr.mono ?_,fr.mono ?_⟩
  · intro p hp
    left
    rw [dma]
    exact hp.dma
  · exact fun _ hp => .inr (EgressRun.config_rest _ hp).1

omit [Kernel.Proofs.NetworkConfig] in
private theorem writableInput {x : PlatformState} {p : Addr}
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (hp : DmaRun.InputByte p) : x.nic.cfg.writable p := by
  left
  rw [dma]
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold DmaRun.InputByte at hp
  omega

structure Watching (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (h : Nat) (cmd : ByteArray) (k : Nat) (x : PlatformState) : Prop where
  cursor : RunMac.Cursor w e sig model k x
  hist : NicAdmin.History w e sig model k x
  before : PC.Before (traceWith e sig model) k
  regs : NicBar.AdminRegs x.nic.cfg x.cpu.external
  events : NicBar.AenqRegs x.nic.cfg x.cpu.external
  bytes : AqBytes x.cpu.external h (wire h cmd)
  poll : DmaRun.EarlyPoll x.nic.cfg x.nic.dev x.cpu.external

theorem Launched.watching (out : Launched w e sig model s ptr ret h cmd i b k x) :
    Watching w e sig model h cmd k x :=
  ⟨out.cursor,out.hist,out.before,out.regs,out.events,out.bytes,out.poll⟩

theorem Watching.adminEdge (pre : Watching w e sig model h cmd k x)
    (early : x.nic.dev.adminHead < 3)
    (chk : PC.protect (PollEdge w e sig) k x y o) : NicAdmin.AdminEdge e sig k x y o := by
  have nonio := chk.1.pre.live.quiet.2.2
  have dma := pre.hist.dma
  obtain ⟨r,cpu,_,bar⟩ := chk.1.retired dma
  obtain ⟨r',cpu',fr⟩ := chk.1.cpu
  have same : r' = r := Option.some.inj (cpu'.symm.trans cpu)
  subst same
  have pr : DmaRun.EarlyPoll x.nic.cfg x.nic.dev r' :=
    pre.poll.frame (fr.mono fun _ hp => writableInput dma hp) bar
  have raised := (raised_fields (sig k) x).1
  have doorbell : x.nic.dev.ctrl.adminTail = none ∨
      x.nic.dev.ctrl.adminTail = some (x.nic.dev.adminHead+1) := by
    cases hit : x.nic.dev.ctrl.adminTail with
    | none => exact .inl rfl
    | some v => exact .inr (congrArg some (pre.poll.single v hit))
  have wire : Fetched e (raiseSignal (sig k) x) o := by
    cases hit : x.nic.dev.ctrl.adminTail with
    | none => exact .inl ⟨nonio,by rw [raised]; exact hit⟩
    | some v =>
      obtain ⟨_,bytes⟩ := pr.pending (by simp [hit])
      exact .inr ⟨r',cpu',by rw [raised]; exact pr.admin,by rw [raised]; exact bytes⟩
  exact ⟨early,.inl nonio,doorbell,wire⟩

theorem Watching.step (pre : Watching w e sig model h cmd k x)
    (hw : valid w) (small : h < 13) (early : x.nic.dev.adminHead < 3)
    (edge : Edge e sig k x y o) (chk : PC.protect (PollEdge w e sig) k x y o) :
    Watching w e sig model h cmd (k+1) y ∧ Frame AdminInput x.cpu.external y.cpu.external := by
  have nonio := chk.1.pre.live.quiet.2.2
  have dma := pre.hist.dma
  obtain ⟨r,cpu,inputs,bar⟩ := chk.1.retired dma
  obtain ⟨r',cpu',fr⟩ := chk.1.cpu
  have same : r' = r := Option.some.inj (cpu'.symm.trans cpu)
  subst same
  have pr : DmaRun.EarlyPoll x.nic.cfg x.nic.dev r' :=
    pre.poll.frame (fr.mono fun _ hp => writableInput dma hp) bar
  obtain ⟨ev,config,devEq,mem⟩ := DmaRun.poll_result edge cpu'
  have quiet := ev.trans nonio
  have safe : ∀ u ∈ barEvents x.nic.cfg r', u.offset ≠ Reg.devCtl := by simp [quiet]
  have now : DmaRun.EarlyPoll x.nic.cfg (DmaRun.captureStep x.nic.cfg x.nic.dev r').nic
      (DmaRun.captureStep x.nic.cfg x.nic.dev r').ram := by
    simp only [DmaRun.captureStep,quiet,List.foldl_nil]
    exact pr
  obtain ⟨targets,after⟩ := now.service dma (e.nicInput x.stepNum) (e.rxFrames x.stepNum) safe
  have away := (DmaRun.service_away dma targets (e.rxFrames x.stepNum) adminAway).service
  try dsimp only at after
  try dsimp only at away
  rw [← devEq,← mem,← config] at after
  rw [← mem] at away
  have inputsY : Frame AdminInput x.cpu.external y.cpu.external := inputs.trans away
  have conf : Frame NicBar.ConfigBytes x.cpu.external y.cpu.external :=
    bar.trans (keepConfiguration edge cpu' (by simp [nonio]))
  have admin : RunMac.Admin e sig k x y o :=
    ⟨pre.adminEdge early chk,chk.1.pre.read.issued edge⟩
  obtain ⟨fresh,hist⟩ := pre.cursor.fresh.admin hw pre.hist
    ((Span.zero k x).snoc edge admin)
  have before := pre.before.succ (by rw [pre.hist.state]; exact chk.2)
  refine ⟨⟨⟨fresh,hist.covers,hist.state⟩,hist,before,?_,?_,
    pre.bytes.frame (by omega) (inputsY.mono fun _ hp => .inl hp),after⟩,inputsY⟩
  · rw [edge.timing.2.2.1]; exact pre.regs.keep conf
  · rw [edge.timing.2.2.1]; exact pre.events.keep conf

def inputAt (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState) (k : Nat) :=
  e.nicInput (traceWith e sig model k).stepNum

structure HostWatch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (bell k : Nat) (x : PlatformState) : Prop
    extends Watching w e sig model 0 hostBytes k x where
  host : HostData x.cpu.external
  back : HostBacked x.cpu.external
  effect : ∃ t, bell ≤ t ∧ t < k ∧ x.nic.dev = afterHost waitingHost (inputAt e sig model t)

theorem HostStarted.watch (out : HostStarted w e sig model i a k x) :
    ∃ l, k = l+1 ∧ HostWatch w e sig model l k x := by
  obtain ⟨l,rfl,effect⟩ := out.effect
  exact ⟨l,rfl,out.watching,out.host,out.ready.dmaBacked.host,l,Nat.le_refl _,Nat.lt_succ_self _,effect⟩

theorem HostWatch.waiting (pre : HostWatch w e sig model l k x)
    (pending : x.nic.dev = waitingHost) (edge : Edge e sig k x y o)
    (chk : PollEdge w e sig k x y o) :
    y.nic.dev = afterHost waitingHost (inputAt e sig model k) := by
  obtain ⟨r,cpu,fr,bar⟩ := chk.retired pre.hist.dma
  have bytes := pre.bytes.frame (by decide) (fr.mono fun _ hp => .inl hp)
  have area : Frame (Window 0x1608000 196) x.cpu.external r := fr.mono fun _ hp => .inr (.inr hp)
  let s := beginStep x.nic.cfg waitingHost r
  have ctrl := hostControl (s := s) (e.nicInput x.stepNum) pre.hist.dma
    (pre.regs.keep bar) (pre.events.keep bar) waitingHost.early rfl rfl rfl rfl
    bytes (pre.host.frame area) (pre.back.frame area)
  have post := after_control edge cpu (by simp [chk.pre.live.quiet.2.2])
  dsimp only at post
  rw [(raised_fields (sig k) x).1,(raised_fields (sig k) x).2.2.1,
    chk.pre.live.quiet.2.2,List.foldl_nil,pending] at post
  have quiet := afterHost_quiet waitingHost.quiet (e.nicInput x.stepNum)
  rw [inputAt,pre.hist.state]
  exact (post (ctrl.symm ▸ quiet)).1.trans ctrl

omit [Kernel.Proofs.NetworkConfig] in
theorem hostDone (u : Ena.Input) (now : u.adminReady = true) :
    let d := afterHost waitingHost u
    d.adminHead = 1 ∧ d.ctrl.adminTail = none ∧ d.resetting = false ∧
      d.resetFinished = true ∧ d.ctrl.pendingRx = none := by
  dsimp only
  rw [afterHost,ite_eq_left now]
  unfold completedDevice
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem HostWatch.step (pre : HostWatch w e sig model l k x) (hw : valid w)
    (edge : Edge e sig k x y o) (chk : PC.protect (PollEdge w e sig) k x y o) :
    HostWatch w e sig model l (k+1) y := by
  obtain ⟨t,lo,hi,eq⟩ := pre.effect
  have progress : x.nic.dev = waitingHost ∨ AdminIdle x.nic.dev ∧ x.nic.dev.adminHead = 1 := by
    by_cases now : (inputAt e sig model t).adminReady = true
    · obtain ⟨head,free,_,_,empty⟩ := hostDone _ now
      right
      have old := pre.hist.early
      rw [eq] at old ⊢
      exact ⟨⟨old,by omega,free,empty⟩,head⟩
    · left
      rw [eq,afterHost,ite_eq_right now]
  have small : x.nic.dev.adminHead < 3 := by
    rcases progress with wait | ⟨_,head⟩
    · rw [wait]; decide
    · omega
  obtain ⟨next,fr⟩ := pre.toWatching.step hw (by decide) small edge chk
  obtain ⟨data,back⟩ := AdminData.host (fr.mono fun _ hp => hp.input) pre.host pre.back
  refine ⟨next,data,back,?_⟩
  rcases progress with wait | ⟨idle,_⟩
  · exact ⟨k,by omega,Nat.lt_succ_self _,pre.waiting wait edge chk.1⟩
  · exact ⟨t,lo,by omega,(idle.step edge chk.1.pre.live.quiet.2.2).trans eq⟩

theorem HostWatch.through (pre : HostWatch w e sig model l k x) (hw : valid w)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k x j y) :
    HostWatch w e sig model l j y :=
  path.fold (HostWatch w e sig model l) pre fun _ _ _ _ old edge chk => old.step hw edge chk

theorem HostWatch.accepted (pre : HostWatch w e sig model l k x) (p : DmaRun.Polling 0 x)
    (ok : Accepted x.cpu.external (bump (slot 0)) 0) :
    AdminIdle x.nic.dev ∧ x.nic.dev.resetting = false ∧ AwaitAttributes (armAdmin x.nic.dev 2) := by
  obtain ⟨head,clean,free⟩ := p.accepted ok
  obtain ⟨t,_,_,eq⟩ := pre.effect
  have now : (inputAt e sig model t).adminReady = true := by
    apply Classical.byContradiction
    intro no
    rw [eq,afterHost,ite_eq_right no] at head
    exact (by decide : (0:Nat) ≠ 1) head
  obtain ⟨_,_,active,ready,pending⟩ := hostDone _ now
  rw [← eq] at active ready pending
  have success := afterHost_success (d := waitingHost) now (eq ▸ clean)
  rw [← eq] at success
  have h := pre.hist.early
  exact ⟨⟨h,by omega,free,pending⟩,active,
    ⟨⟨h.read,h.tx,h.rx,h.tail,h.pending,h.pool,h.credit,h.openAQ,h.extra,h.fresh,h.configured,
      h.empty,h.host⟩,pending,head,ready,clean,success.2.1,rfl⟩⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
