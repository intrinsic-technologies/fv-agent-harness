import Harness.Proofs.PipeCountPublication
import Harness.Spec.Agent.PipesTape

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

variable {dst : BitVec 5}

theorem EffectAt.noIssue (h : EffectAt r k root t p a v) (kernel : Kernel)
    (lo : a.toNat + n/8 ≤ 0x1600000) : NoIssue r k :=
  ⟨fun sync env empty count => h.driven kernel lo sync env empty count⟩

theorem remoteByte.excluded {mac : Kernel.Spec.PacketFilter.MacAddr} (hi : remoteByte x) :
    ¬ (Boot.card mac).writable x := by
  intro hit
  obtain ⟨_,sep,bd⟩ := Boot.siteBounds hit
  unfold remoteByte at hi
  unfold Boot.separate at sep
  omega

theorem High.trans {a b c : Ram} (u : High a b) (v : High b c) : High a c :=
  fun x hi => (u x hi).trans (v x hi)

theorem EffectAt.high (h : EffectAt r k root t p a v) (kernel : Kernel) (cov : r.Covered k)
    (lo : a.toNat + n/8 ≤ 0x1600000) :
    High (r.state (k+1)).cpu.external (r.state k).cpu.external := by
  intro x hi
  letI := binding r k
  rw [Device.outside kernel cov (congrArg Prod.fst (h.processor kernel))
    hi.excluded]
  change t.external.ram[x]? = _
  rw [h.ram,stage_ram]
  refine memStore_getElem?_of_ne _ _ _ _ ?_
  intro j lt eq
  have val := Pipes.small_add (a := a) (i := j) (by omega)
  rw [eq] at val
  unfold remoteByte at hi
  omega

structure Held (r : KernelRun) (l u : Nat) : Prop where
  ram : High (r.state u).cpu.external (r.state l).cpu.external
  fixed : fixedPart (stage r u) = fixedPart (stage r l)

theorem Held.refl : Held r k k := ⟨fun _ _ => rfl,rfl⟩

theorem Held.trans {l u : Nat} (b : Held r l u) (a : Held r k l) : Held r k u :=
  ⟨b.ram.trans a.ram,b.fixed.trans a.fixed⟩

theorem EffectAt.held (h : EffectAt r k root t p a v) (o : Ordinary r) (cov : r.Covered k)
    (lo : a.toNat + n/8 ≤ 0x1600000) : Held r k (k+1) := by
  letI := binding r k
  have ok : quietResult r k t := h.processor o.booted
  refine ⟨h.high o.booted cov lo,?_⟩
  rw [ok.next o]
  exact h.fixed

structure Next (r : KernelRun) (k : Nat) (root q : Word) : Prop where
  dest : Reached r (k+1) root q
  below : Pipes.Below (r.state (k+1)).cpu.external (r.state k).cpu.external
  quiet : NoIssue r k
  high : Held r k (k+1)

structure Changed (r : KernelRun) (k : Nat) (root q : Word) (d : BitVec 5) (v : Word) : Prop
    extends Next r k root q where
  val : reg (stage r (k+1)) d = v
  other : ∀ j, j ≠ d → reg (stage r (k+1)) j = reg (stage r k) j

structure Retained (r : KernelRun) (k : Nat) (root q : Word) : Prop
    extends Next r k root q where
  regs : ∀ j, reg (stage r (k+1)) j = reg (stage r k) j

section Single
variable [Bindings]

structure Edge (root : Word) (s t : Cpu) (q : Word) (C : Prop) : Prop where
  step : X86.Machine.step s = some (.next t)
  ready : Active root t
  pc : t.RIP = q
  mem : t.external = s.external
  fixed : fixedPart t = fixedPart s
  covered : C

theorem plain {op : Cpu → X86Proofs.Effect} {pre : Cpu → Prop}
    {C : Prop} (h : At root s p C) (q : Word)
    (run : @StepEffect Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (same : @StepExact Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (ok : pre s) (part : Slice p bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = q) :
    letI : MemoryLayout Uart.Bus := layout
    ∃ t, Edge root s t q C ∧ (op s).Holds s t := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have here := part.fetch (s := s) h.code
  obtain ⟨t,step,ready,e⟩ := run s h.ready.toReady here ok
  have eq := (same s h.ready.toReady here ok t step).trans mem
  exact ⟨t,⟨step,Ready.active (root := root) ready,e.rip.trans dest,eq,e.agrees.rest,h.covered⟩,e⟩
end Single

abbrev Fetched (r : KernelRun) (k : Nat) (root : Word) (t : Cpu) (q : Word) :=
  @Edge (binding r k) root (stage r k) t q (r.Covered k)

theorem Fetched.result (h : Fetched r k root t q) (_o : Ordinary r) :
    quietResult r k t := by
  letI := binding r k
  have u : Uart.instruction (before r k).cpu (r.env.uartStatus (before r k).stepNum) =
      some (.next t) := h.step
  unfold quietResult Device.processor cpuStep
  change Uart.runCpu (before r k).cpu (r.env.uartStatus (before r k).stepNum) = _
  unfold Uart.runCpu
  rw [u]
  have eq : t.external.writesRev = (stage r k).external.writesRev :=
    congrArg Uart.Bus.writesRev h.mem
  simp only [eq]
  rfl

theorem Fetched.advance (h : Fetched r k root t q) (o : Ordinary r) :
    Next r k root q := by
  letI := binding r k
  have output := h.result o
  refine ⟨output.atNext o h.ready h.pc h.covered,?_,?_,?_⟩
  · intro x lo
    rw [Device.ordinary o.booted h.covered (congrArg Prod.fst output) lo]
    change t.external.ram[x]? = _
    rw [h.mem,stage_ram]
  · constructor
    intro σ m action sync env empty count
    apply Device.quiet sync env _ empty
    · unfold prints
      rw [show Device.processor _ _ = _ from output]
      exact count
    · intro mem found x _
      unfold Device.memory at found
      rw [show Device.processor _ _ = _ from output] at found
      cases found
      change (r.state k).cpu.external[x]? = t.external.ram[x]?
      rw [h.mem,stage_ram]
  · refine ⟨?_,by rw [output.next o]; exact h.fixed⟩
    intro x hi
    rw [Device.outside o.booted h.covered (congrArg Prod.fst output)
      hi.excluded]
    change t.external.ram[x]? = _
    rw [h.mem,stage_ram]

theorem Fetched.regs (h : Fetched r k root t q) (o : Ordinary r) (j : BitVec 5) :
    reg (stage r (k+1)) j = reg t j := by
  rw [(h.result o).next o]
  rfl

theorem Fetched.change (h : Fetched r k root t q) (o : Ordinary r) {w : Word}
    (val : reg t dst = w) (other : ∀ j, j ≠ dst → reg t j = reg (stage r k) j) :
    Changed r k root q dst w :=
  ⟨h.advance o,(h.regs o _).trans val,fun j ne => (h.regs o _).trans (other j ne)⟩

theorem Fetched.keep (h : Fetched r k root t q) (o : Ordinary r)
    (other : ∀ j, reg t j = reg (stage r k) j) :
    Retained r k root q :=
  ⟨h.advance o,fun j => (h.regs o _).trans (other j)⟩

end JobChannel.HTTPS.Agent.Low
