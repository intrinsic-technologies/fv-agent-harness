import Kernel.Proofs.EgressRunPassive
import Kernel.Proofs.EgressRunCqCpu
import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.DmaRunSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure IdleRank (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (p k : Nat) (x : PlatformState) : Prop where
  actual : traceWith e sig b k = x
  cover : CoveredPrefix e sig b k
  idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k
  slot : TxSlot x.nic.dev p
  ring : CqRing x.nic.dev x.cpu.external
  posted : Tx.publishedCount (obsWith e sig b) k = p
  sent : Tx.emittedCount (obsWith e sig b) k = p

structure Ranked (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (p k : Nat) (x : PlatformState) : Prop extends IdleRank e sig b p k x where
  words : TxWords x.cpu.external p

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {p k j h : Nat} {o : StepObs} {i : Fin 16} {t : BusCpu}
  {K : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem Passive.empty (empty : o.mmioWrites = []) : Passive o.mmioWrites := by
  rw [empty]
  intro _ mem
  contradiction

theorem IdleRank.edge (a : IdleRank e sig b p k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y o) (quiet : Passive o.mmioWrites) (cpu : CqCpu e sig k x)
    (next : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) (k+1))
    (service : RunIngress.ServiceAt e (raiseSignal (sig k) x)) :
    IdleRank e sig b p (k+1) y ∧ o.txFrames = [] := by
  obtain ⟨cov,atY,obs⟩ := edge.actual a.actual a.cover
  have posted : Tx.publishedCount (obsWith e sig b) (k+1) = p := by
    rw [published_succ,obs,quiet.noTx,a.posted]
    rfl
  have atK := a.actual
  subst x
  obtain ⟨u,bus,rfl,rfl⟩ := retired_iff.mp edge
  let z := steppedWith e sig b k
  have same : z.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have ram : z.cpu.external = (traceWith e sig b k).cpu.external :=
    (raised_fields _ _).2.2.2.2.1
  have slot : TxSlot z.nic.dev p := by rw [same]; exact a.slot
  have rd : z.nic.dev.ctrl.readRequest = none := by rw [same,a.idle.history.read]
  have empty : z.nic.dev.ctrl.adminTail = none := by rw [same,a.idle.empty]
  obtain ⟨post,silent⟩ := slot.passive (e := e) (t := u) quiet rd empty
  have init : CqRing z.nic.dev z.cpu.external := by rw [same,ram]; exact a.ring
  obtain ⟨m,ret,fr⟩ := cpu
  rw [← Option.some.inj (bus.ram.symm.trans ret)] at fr
  have req := slot.view (prepared_passive (cfg := z.nic.cfg) (m := u.external.ram)
    (e.nicInput z.stepNum) quiet rd empty)
  have ring := init.retire (e := e) (t := u) (DmaRun.config hb sig k).1
    (by rw [ram]; exact fr) (service.targets bus) (req.completed.trans slot.completed.symm)
    (.idle req.tail req.pending) (ReadsTx.idle req.tail req.pending).sources
  refine ⟨⟨atY,cov,next,post,ring,posted,?_⟩,silent⟩
  change (Direct.complete e (raiseSignal (sig k) (traceWith e sig b k)) u).2.txFrames = [] at silent
  rw [emitted_succ,obs,silent,a.sent]
  rfl

theorem IdleRank.kernel (a : IdleRank e sig b p k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y o) (priv : x.cpu.CPL = 0)
    (quiet : Passive o.mmioWrites) (cpu : CqCpu e sig k x)
    (service : RunIngress.ServiceAt e (raiseSignal (sig k) x)) :
    IdleRank e sig b p (k+1) y ∧ o.txFrames = [] := by
  have path : Span e sig DmaRun.KernelData k x (k+1) y :=
    (Span.zero _ _).snoc edge ⟨priv,fun event hit => .inr (quiet event hit)⟩
  exact a.edge hb edge quiet cpu (a.idle.through hb a.actual a.cover path).1 service

omit [Kernel.Proofs.NetworkConfig] in
theorem IdleRank.quietService (a : IdleRank e sig b p k x)
    (edge : Edge e sig k x y o) (empty : o.mmioWrites = [])
    (active : RunService.Active e sig b h [] k x) (safe : RunService.Preserves e sig k x y o) :
    RunIngress.ServiceAt e (raiseSignal (sig k) x) := by
  have admin : x.nic.dev.ctrl.adminTail = none := by rw [← a.actual,a.idle.empty]
  have rd : x.nic.dev.ctrl.readRequest = none := by rw [← a.actual,a.idle.history.read]
  obtain ⟨u,bus,rfl,rfl⟩ := retired_iff.mp edge
  have writes := active.targets edge bus safe
  have events : barEvents x.nic.cfg u.external.ram = [] := by
    rw [← (raised_fields (sig k) x).1]
    exact empty
  have slot := a.slot.view (prepared_quiet (e.nicInput x.stepNum) events rd admin)
  refine .of_raised bus writes (.quiet writes events (fun ne => (ne admin).elim) ?_)
    (.quiet events ?_)
  · intro _ _
    exact .idle slot.tail slot.pending
  · intro tail hit
    rw [admin] at hit
    contradiction

theorem IdleRank.kernelService (a : IdleRank e sig b p k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y o) (priv : x.cpu.CPL = 0)
    (empty : o.mmioWrites = []) (cpu : CqCpu e sig k x)
    (active : RunService.Active e sig b h [] k x) (safe : RunService.Preserves e sig k x y o) :
    IdleRank e sig b p (k+1) y ∧ o.txFrames = [] ∧
      RunIngress.ServiceAt e (steppedWith e sig b k) := by
  have service := a.quietService edge empty active safe
  obtain ⟨post,silent⟩ := a.kernel hb edge priv (.empty empty) cpu service
  refine ⟨post,silent,?_⟩
  change RunIngress.ServiceAt e (raiseSignal (sig k) (traceWith e sig b k))
  rw [a.actual]
  exact service

theorem IdleRank.through (a : IdleRank e sig b p k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y) (safe : ∀ {l c d r}, Edge e sig l c d r →
      traceWith e sig b l = c → K l c d r → c.cpu.CPL = 0 ∧ Passive r.mmioWrites ∧
        CqCpu e sig l c ∧ RunIngress.ServiceAt e (raiseSignal (sig l) c)) :
    IdleRank e sig b p j y ∧ Span e sig (fun _ _ _ r =>
      Tx.txDoorbellWrites r = [] ∧ r.txFrames = []) k x j y := by
  apply path.fold (fun n z => IdleRank e sig b p n z ∧ Span e sig (fun _ _ _ r =>
    Tx.txDoorbellWrites r = [] ∧ r.txFrames = []) k x n z) ⟨a,.zero _ _⟩
  rintro l c d r ⟨pre,hist⟩ step chk
  obtain ⟨priv,events,cpu,service⟩ := safe step pre.actual chk
  obtain ⟨post,silent⟩ := pre.kernel hb step priv events cpu service
  exact ⟨post,hist.snoc step ⟨events.noTx,silent⟩⟩

theorem IdleRank.throughQuiet (a : IdleRank e sig b p k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y) (receiver : ∃ h, RunService.Active e sig b h [] k x)
    (safe : ∀ {l c d r}, K l c d r → c.cpu.CPL = 0 ∧ r.mmioWrites = [] ∧
      RunService.CpuDma e sig l c ∧ RegisterStep e sig l c d r) :
    IdleRank e sig b p j y ∧ Span e sig (fun _ _ _ r =>
      Tx.txDoorbellWrites r = [] ∧ r.txFrames = []) k x j y := by
  obtain ⟨h,active⟩ := receiver
  refine (path.fold (fun n z => RunService.Active e sig b h [] n z ∧
    IdleRank e sig b p n z ∧ Span e sig (fun _ _ _ r =>
      Tx.txDoorbellWrites r = [] ∧ r.txFrames = []) k x n z)
    ⟨active,a,.zero _ _⟩ ?_).2
  rintro l c d r ⟨act,pre,hist⟩ step chk
  obtain ⟨priv,empty,cpu,reg⟩ := safe chk
  have keep := cpu.preserves empty reg
  obtain ⟨post,silent,_⟩ := pre.kernelService hb step priv empty (.dma cpu) act keep
  exact ⟨(act.edge step keep).1,post,hist.snoc step ⟨(Passive.empty empty).noTx,silent⟩⟩

end Kernel.Proofs.Direct.EgressRun
