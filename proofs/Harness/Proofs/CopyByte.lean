import Harness.Proofs.CopyFlow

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

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}
open Pipes
variable {l u : Nat} {P Q : Word → Prop} {w z : Word}

variable {b : BitVec 8}

theorem noIssue (kernel : Kernel) (h : EffectAt r k root t p a b)
    (place : Place a) : NoIssue r k := by
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty (count.trans (h.cpu kernel).2.symm)
  obtain ⟨bus,link,cfg⟩ := actual kernel r k
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  intro mem found x hit
  rw [(h.cpu kernel).1] at found
  cases found
  rw [same] at hit
  refine (memStore_getElem?_of_ne _ _ _ _ ?_).symm
  intro i hi eq
  rw [show i = 0 by change i < 1 at hi; omega,show a + BitVec.ofNat 64 0 = a by simp] at eq
  exact place.protectedByte.excluded (eq.symm ▸ hit)

theorem physicalByte (kernel : Kernel) (cov : r.Covered k) (h : EffectAt r k root t p a b)
    (x : Word) (hx : Protected x) :
    (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external a b)[x]? := by
  letI := binding r k
  rw [Device.outside kernel cov (congrArg Prod.fst (h.processor kernel)) hx.excluded]
  change t.external.ram[x]? = _
  rw [h.ram,stage_ram]

theorem storeFlow (o : Ordinary r) (cov : r.Covered k) (h : EffectAt r k root t p a b)
    (place : Place a) : Flow r k (k+1) (fun x => x = a) := by
  letI := binding r k
  have ok : quietResult r k t := h.processor o.booted
  have keep : ∀ x, Protected x → x ≠ a →
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    intro x hx ne
    rw [physicalByte o.booted cov h x hx]
    refine memStore_getElem?_of_ne _ _ _ _ ?_
    intro i hi eq
    rw [show i = 0 by change i < 1 at hi; omega,show a + BitVec.ofNat 64 0 = a by simp] at eq
    exact ne eq.symm
  refine ⟨by omega,?_,?_,?_,keep,?_⟩
  · intro j lo hi
    rw [show j = k by omega]
    exact noIssue o.booted h place
  · rw [ok.next o]
    exact h.fixed
  · intro j lo hi x low ne
    rw [show j = k by omega]
    exact keep x (.inl (by omega)) ne
  · intro x hx live
    rw [physicalByte o.booted cov h x hx]
    exact memStore_isSome _ _ _ _ live

structure Pair (r : KernelRun) (k : Nat) (root src dst : Word) : Prop where
  dest : Reached r (k+2) root 0x206e78
  flow : Flow r k (k+2) (fun x => x = dst)
  regs : ∀ j, j ≠ 7 → reg (stage r (k+2)) j = reg (stage r k) j
  copied : (r.state (k+2)).cpu.external[dst]? = (r.state k).cpu.external[src]?

theorem pair (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Mapped r k root) (src : Place a) (dst : Place x)
    (ia : input (stage r k) = virtualAt a) (oa : output (stage r k) = virtualAt x)
    (read : ((r.state k).cpu.external[a]?).isSome)
    (write : ((r.state k).cpu.external[x]?).isSome) : Pair r k root a x := by
  have load := readInput o h map src ia read
  have transit : Flow r k (k+1) (fun y => y = x) := Flow.plain load.still
  have out : output (stage r (k+1)) = virtualAt x := by
    unfold output
    rw [load.other 0 (by decide),load.other 1 (by decide)]
    exact oa
  obtain ⟨cpu,store⟩ := writeOutput load.dest (map.keep load.high) dst out
    (transit.live _ dst.protectedByte write)
  letI := binding r (k+1)
  let v := (reg (stage r (k+1)) 7).setWidth 8
  have eff : EffectAt r (k+1) root cpu 0x206e78 x v := store.toWriteEdge
  have step : quietResult r (k+1) cpu := eff.processor o.booted
  refine ⟨step.atNext o store.ready store.pc load.dest.covered,transit.trans (storeFlow o load.dest.covered eff dst),?_,?_⟩
  · intro j ne
    rw [show k+2 = k+1+1 by rfl,step.next o]
    exact (store.regs j).trans (load.other j ne)
  · have self := memStore_getElem?_self_of_le (r.state (k+1)).cpu.external x v
      (by decide) 0 (by decide)
    rw [show x + BitVec.ofNat 64 0 = x by simp] at self
    refine (physicalByte o.booted load.dest.covered eff x dst.protectedByte).trans (self.trans ?_)
    rw [(by decide +kernel : ∀ x : BitVec 8, storedByte x 0 = UInt8.ofBitVec x) v]
    unfold v
    rw [load.val,truncate8,memLoad_8]
    change some (((r.state k).cpu.external[a]?).getD 0) = _
    obtain ⟨byte,eq⟩ := Option.isSome_iff_exists.mp read
    rw [eq,Option.getD_some]

end Direct
end JobChannel.HTTPS.Agent.Low
