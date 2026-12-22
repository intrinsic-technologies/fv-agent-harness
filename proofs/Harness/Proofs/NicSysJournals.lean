import Harness.Proofs.SysNetRx

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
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

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

variable {baseTime first last : Nat}

def UnchangedNic (r : KernelRun) (j : Nat) :=
  ∀ mem, Device.memory r.env (before r j) = some mem →
    Nic.Agree (Boot.card r.world.deviceMac) (M r j) mem

theorem noIssue_image (o : Ordinary r) (h : NoIssue r k) : UnchangedNic r k := by
  obtain ⟨b,link,cfg⟩ := actual o.booted r k
  let m : Monitor Unit := ⟨(),b,(serial r k).length⟩
  let a : Device.Action Unit := ⟨(),environment r.env b.index,[],0⟩
  have sync : Synced m r k := ⟨link,rfl⟩
  have driven := h.driven (action := a) sync rfl rfl rfl
  intro mem found x hit
  rw [←cfg] at hit
  have eq : b.ram[x]? = mem[x]? := driven.cpu mem found x hit
  rw [←link.ram] at eq
  exact (Nic.mask_agree _ _ x hit).symm.trans eq

theorem Trace.noIssue_iff (tr : Trace r k l P) (o : Ordinary r) (lo : k ≤ i) (hi : i < l) :
    NoIssue r i ↔ UnchangedNic r i := by
  refine ⟨noIssue_image o,?_⟩
  intro fixed
  obtain ⟨_,t,step,_⟩ := tr.cpu i lo hi
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty
  · unfold prints
    rw [show Device.processor _ _ = _ from step]
    exact count
  obtain ⟨b,link,cfg⟩ := actual o.booted r i
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  rw [same]
  exact fixed

theorem Confinement.waits_iff (cf : Confinement r k l) (o : Ordinary r)
    (tr : Trace r k l P) (start : baseTime+first = k) (stop : baseTime+last = l)
    (init : Frames r baseTime first) (a b : Nat) (lo : first ≤ a) (le : a ≤ b) (hi : b ≤ last) :
    Waits r baseTime a b ↔ ∀ j, a ≤ j → j < b → UnchangedNic r (baseTime+j) := by
  obtain ⟨frames,idle,_⟩ := cf.journals _ _ _ start stop init
  constructor
  · exact fun w j jl jh => noIssue_image o (w.quiet j jl jh)
  intro same
  refine ⟨le,frames.cut hi,fun j jl jh => idle j (by omega) (by omega),?_⟩
  intro j jl jh
  exact (tr.noIssue_iff o (by omega) (by omega)).mpr (same j jl jh)

theorem changedStore_excludes_waits (o : Ordinary r) (store : StoreAt r (baseTime+i) a v)
    (hit : (Boot.card r.world.deviceMac).writable x)
    (changed : (M r (baseTime+i))[x]? ≠ (memStore (M r (baseTime+i)) a v)[x]?)
    (lo : first ≤ i) (hi : i < last) : ¬ Waits r baseTime first last :=
  fun waits => changed (noIssue_image o (waits.quiet i lo hi) _ store x hit)

end JobChannel.HTTPS.Agent.Low.NicSys
