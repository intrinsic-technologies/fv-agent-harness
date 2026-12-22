import Kernel.Proofs.EgressRunFlight
import Kernel.Proofs.EgressRunFill
import Kernel.Proofs.FlowCertDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k p h : Nat} {f : ByteArray} {r : StepObs} {len : BitVec 32}

theorem IdleRank.publish (pre : IdleRank e sig b p k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y r) (active : RunService.Active e sig b h [] k x)
    (cpu : RunService.CpuDma e sig k x) (back : FlowCert.DmaBacked x.cpu.external)
    (bell : r.mmioWrites = [txBell p])
    (pub : Tx.publication KernelLinkMap.pinned pin w (traceWith e sig b)
      (obsWith e sig b) k p 0 f) (reg : RegisterStep e sig k x y r) :
    InFlight w e sig b k p f (k+1) y ∧
    (∀ covered : Nat → Prop,
      (∀ l, k ≤ l → covered (l+1) → Quarantined (traceWith e sig b) (obsWith e sig b) l) →
      Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w (traceWith e sig b) (obsWith e sig b) k covered) ∧
    RunIngress.ServiceAt e (steppedWith e sig b k) := by
  have atK := pre.actual
  subst x
  obtain ⟨_,atY,obs⟩ := edge.actual rfl pre.cover
  obtain ⟨t,step,_⟩ := retired_iff.mp edge
  have current := active
  obtain ⟨_,live⟩ := active
  have origin := Submitted.start pub fun i hi =>
    back _ (DmaRun.input_dma _ ((descriptor_inside p).byte i hi))
  have data : ∀ event ∈ (obsWith e sig b k).mmioWrites, event.offset = Reg.txSqDb := by
    rw [obs,bell]
    intro event mem
    rw [List.mem_singleton.mp mem]
    rfl
  have posted : Tx.publishedCount (obsWith e sig b) (k+1) = p+1 := by
    rw [published_succ,pub.2.2.2.2.1,pre.posted]
    rfl
  let z := steppedWith e sig b k
  have same : z.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have slot : TxSlot z.nic.dev p := by rw [same]; exact pre.slot
  have bar : barEvents z.nic.cfg t.external.ram = [txBell p] := by
    rw [same,← DmaRun.events_at (b := b) (sig := sig) (k := k) step,obs,bell]
  have ready := slot.issue (e.nicInput z.stepNum) (by rw [same]; exact live.enabled.1)
    (by rw [same]; exact live.enabled.2) (by rw [same,pre.idle.history.read])
    (by rw [same,pre.idle.empty]) bar
  have stage : OnTx (prepared z.nic.cfg z.nic.dev t.external.ram (e.nicInput z.stepNum)).nic
      p (Tx.emittedCount (obsWith e sig b) k) := by
    rw [pre.sent]
    exact .queued ready
  have checked : RegisterStep e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k) := by rw [atY,obs]; exact reg
  obtain ⟨post,sent,_,service⟩ := origin.tick hb pre.cover pre.idle pre.ring pub.1.1 step cpu
    current checked data posted stage
  refine ⟨atY ▸ post,(fun _ held => origin.authority sent (fun _ => rfl) held ?_),service⟩
  intro user
  exact absurd (pub.1.1.symm.trans user) (by decide)

end Kernel.Proofs.Direct.EgressRun
