import Harness.Proofs.ByteIteration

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
open Loop Transfer
variable {src dst : Nat → Word} {len : Nat} {y : Word}

def Seen (dst : Nat → Word) (n : Nat) (x : Word) := ∃ j < n, x = dst j

structure Moved (r : KernelRun) (k l : Nat) (src dst : Nat → Word) (n : Nat)
    (P : Word → Prop) : Prop where
  flow : Flow r k l (fun x => P x ∨ Seen dst n x)
  copied : ∀ j < n, (r.state l).cpu.external[dst j]? = (r.state k).cpu.external[src j]?

theorem Range.take (a : Range mem src len) (le : i ≤ len) : Range mem src i :=
  ⟨fun j hj => a.place j (by omega),fun j hj => a.present j (by omega),
    fun j hj => a.linear j (by omega)⟩

theorem Batch.take (a : Batch mem src dst len) (le : i ≤ len) : Batch mem src dst i :=
  ⟨a.source.take le,a.target.take le,fun i hi j hj => a.separate i (by omega) j (by omega),
    fun i hi j hj => a.unique i (by omega) j (by omega)⟩

theorem Moved.mapped (a : Moved r k l src dst len P)
    (batch : Batch (r.state k).cpu.external src dst len)
    (map : Mapped r k root) (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) :
    Mapped r l root := by
  apply a.flow.mapped map
  intro x hit hx
  rcases hx with left | ⟨j,hj,rfl⟩
  · exact sep x hit left
  · exact (batch.target.place j hj).noTable hit

theorem Moved.advance (a : Moved r k l src dst i (fun _ => False))
    (batch : Batch (r.state k).cpu.external src dst len) (lt : i < len)
    (step : Flow r l u (fun x => x = dst i))
    (new : (r.state u).cpu.external[dst i]? = (r.state l).cpu.external[src i]?) :
    Moved r k u src dst (i+1) (fun _ => False) := by
  refine ⟨(a.flow.join step).allow ?_,?_⟩
  · intro x hx
    right
    rcases hx with (bad | ⟨j,hj,hx⟩) | hx
    · contradiction
    · exact ⟨j,by omega,hx⟩
    · exact ⟨i,by omega,hx⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      refine new.trans (a.flow.frame _ (batch.source.place i lt).protectedByte ?_)
      rintro (bad | ⟨q,hq,eq⟩)
      · contradiction
      exact batch.separate i lt q (by omega) eq
    · refine (step.frame _ (batch.target.place j (by omega)).protectedByte ?_).trans
        (a.copied j (by omega))
      exact fun hit => eq (batch.unique j (by omega) i lt hit)

theorem byteLoop (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Mapped r k root)
    (batch : Batch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = 0) (dx : reg (stage r k) 2 = num len)
    (pos : 0 < len) (cap : len ≤ 4096) (hi : i ≤ len) :
    Progress r k (k+5*i) root i len ∧ Moved r k (k+5*i) src dst i (fun _ => False) := by
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨⟨by simpa only [loopPc,pos,↓reduceIte] using h,cx,fun _ _ _ => rfl⟩,
      .refl,fun j hj => by omega⟩
  | succ i ih =>
    have lt : i < len := hi
    obtain ⟨run,prev⟩ := ih (by omega)
    have here := run.dest
    simp only [loopPc,lt,↓reduceIte] at here
    obtain ⟨next,step,done⟩ := byteStep o here
      (prev.mapped (batch.take (by omega)) map (fun _ _ => id)) (batch.grow prev.flow)
      ((run.regs 0 (by decide) (by decide)).trans ax)
      ((run.regs 6 (by decide) (by decide)).trans si) run.val
      ((run.regs 2 (by decide) (by decide)).trans dx) lt cap
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨⟨next.dest,next.val,fun j n1 n7 =>
      (next.regs j n1 n7).trans (run.regs j n1 n7)⟩,prev.advance batch lt step done⟩

end Direct
end JobChannel.HTTPS.Agent.Low
