import Kernel.Proofs.NicAdminMacOffline
import Kernel.Proofs.NicAdminHistory
import Kernel.Proofs.DmaRunPollEarly
import Kernel.Proofs.DmaRunPollReady
import Kernel.Proofs.DmaRunPollService
import Kernel.Proofs.NicExecStopBar

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {d z : Ena.Device} {m n : Ram} {e : PlatformEnv} {sig : SignalSchedule}
  {b c x : PlatformState} {w : InitialWorld} {i j : Nat} {o : StepObs} {next : Addr}

def Recovering (x : PlatformState) :=
  Stopped x.nic.dev ∨ (DmaRun.EarlyPoll x.nic.cfg x.nic.dev x.cpu.external ∧
    x.nic.dev.adminHead < 3 ∧ (x.nic.dev.adminHead < 2 ∨ x.nic.dev.ctrl.adminTail = none))

theorem Recovering.quiet (h : Recovering x) :
    x.nic.dev.tx = none ∧ x.nic.dev.rx = none ∧ x.nic.dev.ctrl.txPending = [] := by
  rcases h with st | ⟨p,_⟩
  · exact ⟨st.tx,st.rx,st.pending⟩
  · exact ⟨p.early.tx,p.early.rx,p.early.pending⟩

private theorem delayed {cfg₀ : Ena.Config} (small : d.adminHead < 3)
    (pre : d.adminHead < 2 ∨ d.ctrl.adminTail = none) (single : DmaRun.SingleAdmin d)
    (regs : NicBar.AdminRegs cfg₀ m) (svc : DmaRun.AcqStep d m z n) :
    z.adminHead < 3 ∧ (z.adminHead < 2 ∨ z.ctrl.adminTail = none) := by
  obtain ⟨cfg,input,s,t,dma,before,_,notify,after,_,_,_,keep⟩ := svc
  have start := congrArg Ena.Device.adminHead before
  change s.nic.adminHead = d.adminHead at start
  have tail : s.nic.ctrl.adminTail = d.ctrl.adminTail :=
    congrArg (fun x => x.ctrl.adminTail) before
  have stop := congrArg Ena.Device.adminHead after
  change z.adminHead = t.nic.adminHead at stop
  have done : z.ctrl.adminTail = t.nic.ctrl.adminTail :=
    congrArg (fun x => x.ctrl.adminTail) after
  rw [stop,done]
  rcases notify with rfl | ⟨bell,pending,_,rfl⟩
  · rw [start,tail]
    exact ⟨small,pre⟩
  have live : d.adminHead < 2 := pre.resolve_right fun off => by
    rw [tail,off] at pending
    contradiction
  let a := withCtrl s {s.nic.ctrl with adminTail := none}
  have bound : a.nic.adminHead < 2 := by
    change s.nic.adminHead < 2
    rwa [start]
  have next : bell = a.nic.adminHead + 1 := (single.view before) bell pending
  change (adminNotify input a bell).nic.adminHead < 3 ∧
    ((adminNotify input a bell).nic.adminHead < 2 ∨
      (adminNotify input a bell).nic.ctrl.adminTail = none)
  rcases DmaRun.notify_header dma input a bell (by omega) (keep regs) next with same | ⟨_,_,reply⟩
  · rw [same]
    exact ⟨by omega,.inr rfl⟩
  · exact ⟨by rw [reply.head]; omega,.inr reply.tail⟩

private theorem writable_inputs {p : Addr} (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (hp : DmaRun.InputByte p) : b.nic.cfg.writable p := by
  left
  rw [dma]
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold DmaRun.InputByte at hp
  omega

theorem Recovering.step (h : Recovering b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig i b c o) (empty : o.mmioWrites = [])
    (cpu : ∃ m, retiredMemory e (raiseSignal (sig i) b) = some m ∧
      Frame b.nic.cfg.writable b.cpu.external m) :
    Recovering c ∧ RunMac.Silent b c o := by
  rcases h with st | ⟨p,small,pre⟩
  · obtain ⟨post,silent⟩ := st.edge edge empty
    exact ⟨.inl post,silent⟩
  obtain ⟨m,ret,fr⟩ := cpu
  have pm : DmaRun.EarlyPoll b.nic.cfg b.nic.dev m :=
    p.frame (fr.mono fun _ hp => writable_inputs dma hp)
      (fr.mono fun _ hp => .inr (hp.bar b.nic.cfg))
  obtain ⟨ev,config,dev,mem⟩ := DmaRun.poll_result edge ret
  have quiet := ev.trans empty
  have safe : ∀ u ∈ barEvents b.nic.cfg m, u.offset ≠ Reg.devCtl := by simp [quiet]
  have now : DmaRun.EarlyPoll b.nic.cfg (DmaRun.captureStep b.nic.cfg b.nic.dev m).nic
      (DmaRun.captureStep b.nic.cfg b.nic.dev m).ram := by
    simp only [DmaRun.captureStep,quiet,List.foldl_nil]
    exact pm
  obtain ⟨targets,ready⟩ := now.service dma (e.nicInput b.stepNum) (e.rxFrames b.stepNum) safe
  have door : DmaRun.Doors b.nic.cfg b.nic.dev m b.nic.dev := .data _ (by simp [quiet])
  have svc := DmaRun.acq_service dma (e.nicInput b.stepNum) (e.rxFrames b.stepNum) door safe targets
  dsimp only at svc ready
  rw [← dev,← mem] at svc
  rw [← dev,← mem,← config] at ready
  have bound := delayed small pre p.single pm.admin svc
  have raised := (raised_fields (sig i) b).1
  have first : Early (raiseSignal (sig i) b).nic.dev := raised.symm ▸ p.early
  have doorbell : (raiseSignal (sig i) b).nic.dev.ctrl.adminTail = none ∨
      (raiseSignal (sig i) b).nic.dev.ctrl.adminTail =
        some ((raiseSignal (sig i) b).nic.dev.adminHead+1) := by
    rw [raised]
    cases hit : b.nic.dev.ctrl.adminTail with
    | none => exact .inl rfl
    | some v => exact .inr (congrArg some (p.single v hit))
  have wire : Fetched e (raiseSignal (sig i) b) o := by
    cases hit : b.nic.dev.ctrl.adminTail with
    | none => exact .inl ⟨empty,by rw [raised]; exact hit⟩
    | some v =>
      obtain ⟨_,bytes⟩ := pm.pending (by simp [hit])
      exact .inr ⟨m,ret,by rw [raised]; exact pm.admin,by rw [raised]; exact bytes⟩
  obtain ⟨_,tx,rx⟩ := first.reaction edge (by rw [raised,dma]) (by rw [raised]; exact small)
    doorbell (.inl empty) wire
  exact ⟨.inr ⟨ready,bound⟩,tx,rx,by simp [empty],⟨p.early.tx,p.early.rx⟩,
    ready.early.tx,ready.early.rx⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Recovering.through (h : Recovering b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (NicExec.Quiet w e sig) i b j c) :
    Recovering c ∧ Span e sig Silent i b j c := by
  refine (path.fold (fun k a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Recovering a ∧ Span e sig Silent i b k a) ⟨dma,h,.zero _ _⟩ ?_).2
  rintro k a d obs ⟨cfg,old,hist⟩ edge q
  obtain ⟨after,silent⟩ := old.step cfg edge q.tracked.quiet.2.2 q.retired
  exact ⟨by rw [q.tracked.cfg,cfg],after,hist.snoc edge silent⟩

theorem Recovering.reset (h : Recovering b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (write : NicExec.ResetWrite w e sig next i b j c) : Span e sig Silent i b j c := by
  obtain ⟨k,a,obs,rfl,path,_,_,edge,ret⟩ := write.issued.last
  have quiet : Span e sig (NicExec.Quiet w e sig) i b k a := path.map fun _ _ _ _ _ p => p.quiet
  obtain ⟨before,silent⟩ := h.through dma quiet
  have old : (raiseSignal (sig k) a).nic.dev.tx = none ∧
      (raiseSignal (sig k) a).nic.dev.rx = none ∧
      (raiseSignal (sig k) a).nic.dev.ctrl.txPending = [] := by
    rw [(raised_fields (sig k) a).1]
    exact before.quiet
  have one : obs.mmioWrites = [⟨Reg.devCtl,1⟩] := ret.trigger (by decide)
  have clear := (begin_reset edge ret.ram old.2.2 one).2.2 ⟨old.1,old.2.1⟩
  exact silent.snoc edge (silent_raise _ clear)

end Kernel.Proofs.Direct.NicAdmin.Mac
