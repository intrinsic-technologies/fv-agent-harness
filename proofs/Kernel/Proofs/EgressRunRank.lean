import Kernel.Proofs.EgressRunIdleRank
import Kernel.Proofs.RunServiceRetire
import Kernel.Proofs.FlowCertQueueCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {p k j h : Nat} {o : StepObs} {i : Fin 16} {t : BusCpu}
  {K : Check}

theorem Ranked.first (hb : Booted pin w e b) (pre : BootCq e sig b k x)
    (between : RunService.Between e sig b h k x) (hw : DmaRun.Hardware x.nic.dev)
    (tx : x.nic.dev.tx = some FlowCert.txSq) (words : TxWords x.cpu.external 0)
    (prior : RunIngress.BootCoverage e sig b k) (enabled : x.nic.dev.ctrl.txSqDestroyed = false) :
    Ranked e sig b 0 k x := by
  refine ⟨⟨pre.tx.state,pre.tx.cover,between.idle,.initial hb pre.tx hw ?_ enabled,pre.ring prior,
    pre.tx.publications,pre.tx.emissions⟩,words⟩
  intro q eq _
  obtain rfl := Option.some.inj (eq.symm.trans tx)
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Ranked.user (a : Ranked e sig b p k x) (hb : Booted pin w e b)
    (between : RunService.Between e sig b h k x) (ret : UserRun.Retired w e sig k x i t) :
    let out := Direct.complete e (raiseSignal (sig k) x) t
    Ranked e sig b p (k+1) out.1 ∧ out.2.txFrames = [] := by
  have empty := UserRun.mmio_empty (e := e) hb.1 between.armed.events ret.writes
  obtain ⟨_,active⟩ := between.toResident.receiver
  have service := a.toIdleRank.quietService ret.step.retire empty active
    (.ofNic hb.1 empty ret.step.ram ret.writes.nic)
  obtain ⟨post,silent⟩ := a.toIdleRank.edge hb ret.step.retire (.empty empty)
    (.dma (.user ret)) (between.retire hb ret).idle service
  refine ⟨⟨post,a.words.frame ?_⟩,silent⟩
  apply (UserRun.stable hb.1 ret.writes ret.step between.dma
    ((Service.bar_base _).trans (nic_addr hb.1).symm)).mono
  intro r hr
  left
  unfold TxIndices Window at hr
  change 0x200000 ≤ r.toNat ∧ r.toNat < 0x1200000
  omega

end Kernel.Proofs.Direct.EgressRun
