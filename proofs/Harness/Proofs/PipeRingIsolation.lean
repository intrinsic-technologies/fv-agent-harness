import Harness.Proofs.PipeMemoryLayout
import Harness.Proofs.PublicDriverUserStep
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}

open Kernel.Spec.Guarantees Kernel.Spec.Statement

private theorem awayUser {i : Fin 16} (r : KernelRun) (low : x.toNat < 0x220000) :
    ¬(large.layout.slotRange i).contains x ∧ ¬TrapFrameBytes large.layout x ∧
      ¬NicMemory large r.world x := by
  have slot : ∀ j : Fin 16, 0x220000 ≤ (large.layout.slotRange j).base.toNat := by decide +kernel
  have stk : 0x220000 ≤ (kernelStackTop large.layout - 48#64).toNat := by decide
  have dbg : 0x220000 ≤ (debugStackTop large.layout - 48#64).toNat := by decide
  have dma : 0x220000 ≤ large.layout.nicDma.base.toNat := by decide
  have mmio : 0x220000 ≤ r.world.nicMmioBase.toNat := by rw [Device.Boot.geometry r.boot.1]; decide
  have out : ∀ b : Word, 0x220000 ≤ b.toNat → ∀ n : Nat, ¬ (PhysRange.mk b n).contains x :=
    fun _ lo _ hit => (Nat.not_le_of_gt low) (Nat.le_trans lo hit.1)
  exact ⟨out _ (slot i) _,fun trap => trap.elim (out _ stk _) (out _ dbg _),
    fun hit => hit.elim (out _ dma _) fun rest => out _ mmio _ rest⟩

theorem userStays {i : Fin 16} (proof : Device.Confined) (u : Device.User r k i) :
    Stays r k := by
  intro x lo
  obtain ⟨slot,trap,nic⟩ := awayUser (i := i) r lo
  exact u.unchanged proof x slot trap nic

theorem Stays.byte (h : Stays r k) (lt : p.toNat < 0x220000) :
    ramReadByte (r.state (k+1)).cpu.external p = ramReadByte (r.state k).cpu.external p :=
  congrArg (fun o : Option UInt8 => o.getD 0) (h _ lt)

theorem Stays.word (h : Stays r k) (lt : p.toNat + 4 ≤ 0x220000) :
    ramReadU32 (r.state (k+1)).cpu.external p = ramReadU32 (r.state k).cpu.external p := by
  apply word_congr
  intro i hi
  apply h.byte
  rw [small_add (by omega)]
  omega

theorem Stays.all (h : Stays r k) (d : Pipe) : Stationary r k d := by
  have bd := baseLow d
  have count := countVal d
  constructor
  · exact congrArg (fun w : UInt32 => w == 1) (h.word (p := base d) (by omega))
  · exact congrArg UInt32.toNat (h.word (p := base d+16) (by omega))
  · intro i hi
    have addr := cellVal d hi
    unfold chunkMax at hi
    exact h.byte (p := cell d i) (by omega)

end JobChannel.HTTPS.Agent.Pipes
