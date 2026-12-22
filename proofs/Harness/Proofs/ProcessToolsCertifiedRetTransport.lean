import Harness.Proofs.ProcessToolsCertifiedRetBus
import Harness.Proofs.ProcessToolsCertifiedRetGuest
import Harness.Proofs.ProcessSlotStore
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified.Ret
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input bindAt)
open Kernel.Proofs.Direct.UserStepBus (viewOf)
open Kernel.Proofs.Direct.UserAccess (canonical48)
open JobChannel.Startup Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem retWord {home : Window.Home} {live : Window.Present}
    {p : Fin 16} {known : Nat → Bool} {s : Virtual.Cpu home live}
    {x : PlatformState} (st : UInt8) (agree : Agree p known s x)
    (span : Window.Span live (stackPtr s).toNat 8)
    (trans : ∀ k < 8, (slotSpace p live).vaToPa (stackPtr s + BitVec.ofNat 64 k) =
      some (slotByte p ((stackPtr s).toNat + k))) :
    stackTop s = stackTop (viewOf (slotSpace p live) (busOf x.cpu st)) := by
  have sp : stackPtr s = stackPtr (viewOf (slotSpace p live) (busOf x.cpu st)) :=
    agree.regs.gpr 4
  simp only [stackTop, Operand.read]
  rw [← sp]
  apply Harness.Proofs.ProcessSlotTransport.memLoad_congr (n := 64)
  intro k hk
  have g := agree.bytes _ (span k hk)
  simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at g
  show PhysicalMemory.read s.external (stackPtr s + BitVec.ofNat 64 k) =
    ((slotSpace p live).vaToPa (stackPtr s + BitVec.ofNat 64 k)).bind
      (fun pa => x.cpu.external[pa]?)
  rw [trans k hk]
  exact g

def canonicalForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  letI := guest
  bytes = [0xC3] ∧ DataReadable s (stackPtr s) 8 ∧ canonical48 (stackTop s) = true ∧
    next = known

theorem canonicalTransport : SlotTransportFor canonicalForm := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  letI : Bindings := guest
  obtain ⟨rfl,read,canonical,nextEq⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  let x := steppedWith e sig b j
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have sp : stackPtr s = stackPtr (input e x) := rb.gpr 4
  have live8 : Window.Span live (stackPtr s).toNat 8 := read.mem.1
  have trans := slotSpan (live := live) (a := stackPtr s) (len := 8) p live8
  let A := slotSpace p live
  have top : stackTop s = stackTop (viewOf A (input e x)) :=
    retWord (e.uartStatus x.stepNum) ax live8 trans
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,-,-,-,-,hold⟩ := bus (inst := bindAt e x) (live := live) (i := p)
    (input e x) A armedIn
    (by
      intro q hq
      show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
      rw [raise_external]
      exact backed q hq)
    h.roles.stack h.ssCode h.ssData
    (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
    (by rw [← sp]; exact live8)
    (by rw [← sp]; exact trans)
    (by rw [← top]; exact canonical)
  have same : retEffect s = retEffect (viewOf A (input e x)) := by
    have sp' : stackPtr s = stackPtr (viewOf A (input e x)) := sp
    unfold retEffect
    rw [top,sp']
  rw [← same] at hold
  have ghold := guestEffect ready code read canonical gstep
  have flags : Harness.Proofs.ProcessSlotTransport.after known (retEffect s) = known := by
    funext i
    simp only [Harness.Proofs.ProcessSlotTransport.after, retEffect, ite_self]
  have result := stepOfBus bus armedOut hold ghold
    (fun w hw => by
      simp only [retEffect,List.mem_singleton] at hw
      subst w; exact ⟨rfl,by decide⟩)
    (fun w hw => by
      simp only [retEffect,List.mem_singleton] at hw
      subst w; rfl)
    boot cov user step root mapped agree
  rw [flags] at result
  rw [nextEq]
  exact result

end JobChannel.HTTPS.Agent.ProcessTools.Certified.Ret
