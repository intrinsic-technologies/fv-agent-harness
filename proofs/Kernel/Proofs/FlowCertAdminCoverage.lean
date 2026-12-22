import Kernel.Proofs.FlowCertAdminPrepare
import Kernel.Proofs.FlowCertAdminService
import Kernel.Proofs.RunIngressCoverage

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Execution Kernel.Spec.Guarantees RunIngress
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b c : PlatformState} {o : StepObs} {m : Ram}

theorem AdminQuiet.edge (pre : AdminQuiet b) (step : Edge e sig i b c o)
    (ret : retiredMemory e (raiseSignal (sig i) b) = some m)
    (quiet : o.mmioWrites = []) (bar : Frame NicBar.ConfigBytes b.cpu.external m) :
    AdminQuiet c ∧ Frame AdminMemory m c.cpu.external ∧
      BootInputsAt e (raiseSignal (sig i) b) := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have eq := Option.some.inj (ret.symm.trans bus.ram)
  subst m
  let x := raiseSignal (sig i) b
  have front : Frame NicBar.ConfigBytes x.cpu.external t.external.ram := by
    unfold x
    rw [(raised_fields (sig i) b).2.2.2.2.1]
    exact bar
  have raised := pre.raise (sig i)
  have silent : barEvents x.nic.cfg t.external.ram = [] := quiet
  obtain ⟨next,frame⟩ := raised.service e t silent front
  have idle := raised.prepared (e.nicInput x.stepNum) silent front
  refine ⟨next,frame,.of_bus bus ⟨raised.prepare _ silent front,.inr ⟨idle.tail,idle.pending⟩,
    raised.inputs _ silent front,DmaRun.AdminGuard.empty ?_⟩⟩
  change (DmaRun.captureStep x.nic.cfg x.nic.dev t.external.ram).nic.ctrl.adminTail = none
  rw [DmaRun.captureStep,silent,List.foldl_nil]
  exact raised.idle.admin

theorem AdminQuiet.cover {P : Check} (pre : AdminQuiet b) (path : Span e sig P i b j c)
    (silent : ∀ {k x y z}, P k x y z → z.mmioWrites = [])
    (cpu : ∀ {k x y z}, P k x y z →
      ∃ r, retiredMemory e (raiseSignal (sig k) x) = some r ∧
        Frame x.nic.cfg.bar0Range.contains x.cpu.external r) :
    AdminQuiet c ∧ Span e sig (BootCheck e sig) i b j c := by
  refine path.fold (fun k x => AdminQuiet x ∧ Span e sig (BootCheck e sig) i b k x)
    ⟨pre,.zero _ _⟩ ?_
  rintro k x y z ⟨h,prior⟩ step chk
  obtain ⟨r,ret,fr⟩ := cpu chk
  obtain ⟨next,_,inputs⟩ := h.edge step ret (silent chk) (fr.mono fun _ hp => hp.bar x.nic.cfg)
  exact ⟨next,prior.snoc step inputs⟩

theorem AdminInput.afterService (edge : Edge e sig i b c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (ret : retiredMemory e (raiseSignal (sig i) b) = some m)
    (covered : BootFrameAt e (raiseSignal (sig i) b))
    (idle :
      let s := prepareService b.nic.cfg b.nic.dev m (e.nicInput b.stepNum) (barEvents b.nic.cfg m)
      s.nic.ctrl.txTail = none ∧ s.nic.ctrl.txPending = []) :
    Frame AdminInput m c.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  have eq := Option.some.inj (ret.symm.trans bus.ram)
  subst m
  let x := raiseSignal (sig i) b
  let u := e.nicInput x.stepNum
  let s := prepareService x.nic.cfg x.nic.dev t.external.ram u (barEvents x.nic.cfg t.external.ram)
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram u
  let out := deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) u
  have layout : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    unfold x
    rw [(raised_fields (sig i) b).1,dma]
  have no : s.nic.ctrl.txTail = none ∧ s.nic.ctrl.txPending = [] := by
    unfold s u x
    rw [(raised_fields (sig i) b).1,(raised_fields (sig i) b).2.2.1]
    exact idle
  have unchanged : serviceTx s u = s := by
    simp only [serviceTx,no.1,completeTx,no.2]
  have front : Frame AdminInput t.external.ram io.ram := by
    change Frame AdminInput _ (serviceTx s u).ram
    rw [unchanged]
    apply (DmaRun.prepare_writes layout (covered.prepare bus)).frame
    intro p hit input
    unfold DmaRun.PrepareStore DmaRun.BarStore DmaRun.ControlStore at hit
    unfold AdminInput Window at input
    omega
  apply front.trans
  apply DmaRun.JournalAway.step (s := out)
  intro w hw hp
  have bounds := DmaRun.async_writes (m := io.ram) (f := e.rxFrames x.stepNum) (i := u)
    layout (covered.inputs bus).targets hw
  unfold AdminInput Window at hp
  omega

end Kernel.Proofs.Direct.FlowCert
