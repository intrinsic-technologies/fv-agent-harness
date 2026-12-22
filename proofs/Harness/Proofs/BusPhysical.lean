import Harness.Proofs.BusOutside
import Harness.Proofs.BusSites

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

def stage (r : KernelRun) (k : Nat) : Cpu :=
  let b := before r k
  { b.cpu with external := { ram := b.cpu.external, status := r.env.uartStatus b.stepNum } }

abbrev binding (r : KernelRun) (k : Nat) : Bindings :=
  let b := before r k
  mkStepBindings r.env.staticBindings b.tsc

theorem stage_ram (r : KernelRun) (k : Nat) :
    (stage r k).external.ram = (r.state k).cpu.external := raised_ram _ _

def EffectAt (r : KernelRun) (k : Nat) (root : Word) (t : Cpu) (p a : Word) (v : BitVec n) :=
  letI := binding r k
  WriteEdge root (stage r k) t p a v

theorem EffectAt.processor (_kernel : Kernel) (h : EffectAt r k root t p a v) :
    Device.processor r.env (before r k) = (some (.next (raw t)),[]) := by
  letI := binding r k
  have u : Uart.instruction (before r k).cpu (r.env.uartStatus (before r k).stepNum) =
      some (.next t) := h.step
  unfold Device.processor cpuStep
  change Uart.runCpu (before r k).cpu (r.env.uartStatus (before r k).stepNum) = _
  unfold Uart.runCpu
  rw [u]
  simp only [h.quiet]
  rfl

theorem EffectAt.cpu (kernel : Kernel) (h : EffectAt r k root t p a v) :
    Device.memory r.env (before r k) = some (memStore (r.state k).cpu.external a v) ∧
    prints r.env (before r k) = 0 := by
  unfold Device.memory prints
  rw [h.processor kernel]
  change some t.external.ram = _ ∧ _
  letI := binding r k
  rw [h.ram,stage_ram]
  exact ⟨rfl,rfl⟩

theorem EffectAt.after (kernel : Kernel) (cov : r.Covered k) (h : EffectAt r k root t p a v)
    (low : x.toNat < 0x1600000) :
    (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external a v)[x]? := by
  rw [Device.ordinary kernel cov (congrArg Prod.fst (h.processor kernel)) low]
  change t.external.ram[x]? = _
  letI := binding r k
  rw [h.ram,stage_ram]

theorem EffectAt.driven {σ : Type} {m : Monitor σ} {action : Device.Action σ}
    (kernel : Kernel) (h : EffectAt r k root t p a v)
    (low : a.toNat + n/8 ≤ 0x1600000) (sync : Synced m r k)
    (env : action.input = environment r.env m.bus.index)
    (empty : action.writes = []) (count : action.count = 0) :
    Driven action m.bus r k := by
  apply Device.quiet sync env _ empty (count.trans (h.cpu kernel).2.symm)
  obtain ⟨b,link,cfg⟩ := actual kernel r k
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  intro mem found x hit
  rw [(h.cpu kernel).1] at found
  cases found
  rw [same] at hit
  refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
  intro i hi eq
  have lo := (Boot.siteBounds hit).1
  rw [←eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)] at lo
  omega

end JobChannel.HTTPS.Agent.Low
