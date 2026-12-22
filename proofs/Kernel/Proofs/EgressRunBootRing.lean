import Kernel.Proofs.EgressRunCqService
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.DmaRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j : Nat} {o : StepObs}

def CqCpu (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (x : PlatformState) : Prop :=
  ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧ Frame CqBytes x.cpu.external m

omit [Kernel.Proofs.NetworkConfig] in
theorem cq_dma {a : Addr} (hp : CqBytes a) : c6iMetalLayout.nicDma.contains a := by
  unfold CqBytes Window at hp
  change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
  omega

structure BootCq (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop where
  tx : BeforeTx e sig b k x
  ring : RunIngress.BootCoverage e sig b k → CqRing x.nic.dev x.cpu.external

theorem BootCq.dma (h : BootCq e sig b k x) (hb : Booted pin w e b) :
    x.nic.cfg.dma = c6iMetalLayout.nicDma := by
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = _ at dma
  rw [h.tx.state,(raised_fields _ _).1] at dma
  exact dma

theorem BootCq.edge (h : BootCq e sig b k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y o) (quiet : QuietTx k x y o) (cpu : CqCpu e sig k x) :
    BootCq e sig b (k+1) y := by
  refine ⟨(h.tx.edge hb edge quiet).2,?_⟩
  intro prior
  have ring := h.ring (prior.mono (Nat.le_succ _))
  have checked : RunIngress.BootInputsAt e (raiseSignal (sig k) x) := by
    rw [← h.tx.state]
    exact prior k (Nat.lt_succ_self _)
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  obtain ⟨r,ret,fr⟩ := cpu
  rw [← Option.some.inj (bus.ram.symm.trans ret)] at fr
  let a := raiseSignal (sig k) x
  have same : a.nic = x.nic := (raised_fields _ _).1
  have mem : a.cpu.external = x.cpu.external := (raised_fields _ _).2.2.2.2.1
  have pre : CqRing a.nic.dev a.cpu.external := by rw [same,mem]; exact ring
  exact pre.before (e := e) (t := t) (by rw [same]; exact h.dma hb)
    (by rw [mem]; exact fr) (by rw [same]; exact h.tx.idle) quiet
    (checked.prepare bus) (checked.inputs bus).targets

theorem BootCq.through {K : Check} (h : BootCq e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y)
    (ok : ∀ {l} {a c : PlatformState} {r}, a.nic.cfg.dma = c6iMetalLayout.nicDma → K l a c r →
      QuietTx l a c r ∧ CqCpu e sig l a) : BootCq e sig b j y := by
  refine path.fold (BootCq e sig b) h ?_
  intro l a c r pre step chk
  obtain ⟨quiet,cpu⟩ := ok (pre.dma hb) chk
  exact pre.edge hb step quiet cpu

end Kernel.Proofs.Direct.EgressRun
