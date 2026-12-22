import Harness.Proofs.CopyAccess
import Harness.Proofs.PipeStackStores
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

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}
open Pipes
variable {l u : Nat} {P Q : Word → Prop} {w z : Word}

theorem Protected.excluded {mac : Kernel.Spec.PacketFilter.MacAddr} (a : Protected x) :
    ¬ (Boot.card mac).writable x := by
  rcases a with low | high
  · exact fun hit => Nat.not_lt_of_ge (Boot.siteBounds hit).1 low
  · exact high.excluded

theorem Place.protectedByte (a : Place x) : Protected x := by
  rcases a with h | h
  · exact .inl (by omega)
  · exact .inr (.inr h.1)

structure Flow (r : KernelRun) (k l : Nat) (P : Word → Prop) : Prop where
  order : k ≤ l
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  fixed : fixedPart (stage r l) = fixedPart (stage r k)
  tick : ∀ j, k ≤ j → j < l → ∀ x : Word, x.toNat < 0x1200000 → ¬ P x →
    (r.state (j+1)).cpu.external[x]? = (r.state j).cpu.external[x]?
  frame : ∀ x : Word, Protected x → ¬ P x →
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]?
  live : ∀ x : Word, Protected x → ((r.state k).cpu.external[x]?).isSome →
    ((r.state l).cpu.external[x]?).isSome

theorem Flow.allow (a : Flow r k l P) (inc : ∀ x, P x → Q x) : Flow r k l Q :=
  ⟨a.order,a.quiet,a.fixed,fun j lo hi x low ne => a.tick j lo hi x low (ne ∘ inc x),
    fun x hx ne => a.frame x hx (ne ∘ inc x),a.live⟩

theorem Flow.trans (a : Flow r k l P) (b : Flow r l u P) : Flow r k u P := by
  refine ⟨Nat.le_trans a.order b.order,?_,b.fixed.trans a.fixed,?_,
    fun x hx ne => (b.frame x hx ne).trans (a.frame x hx ne),
    fun x hx live => b.live x hx (a.live x hx live)⟩
  · intro j lo hi
    by_cases lt : j < l
    · exact a.quiet j lo lt
    · exact b.quiet j (by omega) hi
  · intro j lo hi
    by_cases lt : j < l
    · exact a.tick j lo lt
    · exact b.tick j (by omega) hi

theorem Flow.join (a : Flow r k l P) (b : Flow r l u Q) : Flow r k u (fun x => P x ∨ Q x) :=
  (a.allow fun _ => Or.inl).trans (b.allow fun _ => Or.inr)

theorem Flow.refl : Flow r k k P :=
  ⟨Nat.le_refl _,by intros; omega,rfl,by intros; omega,
    fun _ _ _ => rfl,fun _ _ h => h⟩

theorem Flow.plain (h : Still r k l) : Flow r k l P := by
  have frame : ∀ x, Protected x → (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    intro x hx
    exact hx.elim (h.frame x) (h.high.ram x)
  refine ⟨h.order,h.quiet,h.high.fixed,fun j lo hi x low _ => h.below j lo hi x (by omega),
    fun x hx _ => frame x hx,?_⟩
  intro x hx hp
  rw [frame x hx]
  exact hp

def StackPart (sp x : Word) := 0x1200000 ≤ x.toNat ∧ x.toNat < sp.toNat

theorem Flow.push (h : Pushed r k root q a w) (top : a.toNat + 8 ≤ z.toNat) :
    Flow r k (k+1) (StackPart z) := by
  refine ⟨by omega,h.over.quiet,h.high.fixed,fun j lo hi x low _ => h.over.static j lo hi x low,?_,?_⟩
  · intro x hx ne
    rcases hx with hx | hx
    · rw [h.store x hx]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro i hi eq
      have := h.entry.lo
      have bd := h.entry.hi
      have val := small_add (a := a) (i := i) (by omega)
      rw [eq] at val
      unfold StackPart at ne
      omega
    · exact h.high.ram x hx
  · intro x hx hp
    rcases hx with hx | hx
    · rw [h.store x hx]
      exact memStore_isSome _ _ _ _ hp
    · rw [h.high.ram x hx]
      exact hp

theorem Flow.cell (h : Flow r k l P) (b : Cell (r.state k).cpu.external a) :
    Cell (r.state l).cpu.external a := by
  refine ⟨b.lo,b.hi,?_⟩
  intro i hi
  apply h.live _ _ (b.live i hi)
  have := b.hi
  exact .inl (by rw [small_add (by omega)]; omega)

theorem Flow.mapped (h : Flow r k l P) (m : Mapped r k root)
    (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) : Mapped r l root := by
  letI := binding r k
  have update : Enabled root (stage r l) := Enabled.keep m h.fixed (by
    intro x hx
    rw [stage_ram,stage_ram]
    exact h.frame x (.inr (.inl hx)) (sep x hx))
  exact @Enabled.mk (binding r l) root _ update.width update.typed update.high

end Direct
end JobChannel.HTTPS.Agent.Low
