import Kernel.Proofs.BootContinuationAttempt
import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.RunNmiEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.GrubBoot (Suffix)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {x y : PlatformState} {original : Ram} {sig : SignalSchedule} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem nmiDeclared {p : Addr} (hit : NmiFrameBytes awsInterruptProfile p) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  refine .inr (.inl ?_)
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
  rw [InterruptFrame.inside] at hit
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.interruptFrame (rel : Rel w s original x y) :
    Frame InterruptReplay.Region y.cpu.external x.cpu.external := by
  intro p hp
  apply rel.mem
  rcases hp with support | desc | saved
  · exact support_declared support
  · refine .inr (.inl ?_)
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    unfold Descriptors.Area at desc
    omega
  · exact nmiDeclared saved

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.nmiBus (rel : Rel w s original x y) (suffix : Suffix source tail s) :
    BusPair w s original (RunNmi.enter (input source x)) (RunNmi.enter (input tail y)) := by
  have pushed : (RunNmi.enter (input source x)).external =
      InterruptFrame.pushed y.cpu (input source x).external := by
    rw [RunNmi.enter_bus]
    have same := congrArg (fun b => InterruptFrame.pushed b (input source x).external) rel.cpu
    exact same
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · let added := List.replicate 5 ("isa.memory","store") ++ List.replicate 4 ("isa.memory","load")
    change added ++ x.cpu.traceEventsRev = (added ++ y.cpu.traceEventsRev) ++ s.cpu.traceEventsRev
    rw [rel.trace]
    exact (List.append_assoc added y.cpu.traceEventsRev s.cpu.traceEventsRev).symm
  · rw [rel.inputSuffix suffix]
    rfl
  · rw [pushed,RunNmi.enter_bus,InterruptFrame.quiet,InterruptFrame.quiet]
    rfl
  · rw [pushed,RunNmi.enter_bus]
    have same : (InterruptFrame.pushed y.cpu (input source x).external).storesRev.reverse =
        (InterruptFrame.pushed y.cpu (input tail y).external).storesRev.reverse := by
      rw [InterruptFrame.chronological,InterruptFrame.chronological]
      rfl
    have rev := congrArg List.reverse same
    rw [List.reverse_reverse,List.reverse_reverse] at rev
    exact rev
  · rw [pushed,RunNmi.enter_bus]
    intro p hp
    exact InterruptFrame.pushed_agree (S := fun q => ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w q)
      y.cpu (input source x).external (input tail y).external
      (fun a ha => rel.mem a (Classical.byContradiction ha)) p (fun h => h hp)
  · rw [pushed]
    intro p hp
    exact (InterruptFrame.frame y.cpu (input source x).external p
      (fun hit => hp (nmiDeclared hit))).trans (rel.outside p hp)

def Delivery (e : PlatformEnv) (y : PlatformState) : Prop :=
  letI : Bindings := bindAt e y
  ∀ (m : Ram) (status : UInt8) (older : Events), Frame InterruptReplay.Region y.cpu.external m →
    let q : BusCpu := {input e y with
      traceEventsRev := y.cpu.traceEventsRev ++ older
      external := ⟨m,status,[],[]⟩}
    X86.Machine.step q = some (.next (RunNmi.enter q))

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.nmiStep (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (h : Delivery tail y) (m : Ram) (status : UInt8)
    (frame : Frame InterruptReplay.Region x.cpu.external m) :
    letI : Bindings := bindAt source x
    let q : BusCpu := {input source x with external := ⟨m,status,[],[]⟩}
    X86.Machine.step q = some (.next (RunNmi.enter q)) := by
  dsimp only
  rw [show bindAt source x = bindAt tail y from rel.bindings suffix,rel.inputSuffix suffix]
  exact h m status s.cpu.traceEventsRev (rel.interruptFrame.trans frame)

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.nmiUniform (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (h : Delivery tail y) :
    InterruptReplay.Uniform source x (RunNmi.enter (input source x)) := by
  have step : BusStep source x (RunNmi.enter (input source x)) :=
    rel.nmiStep suffix h _ (source.uartStatus x.stepNum) (.refl _)
  apply InterruptReplay.enterUniform x.cpu step (RunNmi.enter_bus source x)
  intro m st frame
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨RunNmi.enter {input source x with external := u},rel.nmiStep suffix h m st frame,
    (Nmi.push_other (input source x) u).trans (Nmi.push_input source x u),rfl⟩

theorem ModelReplay.nmiDelivery (delivery : Delivery tail (raiseSignal (sig k) y)) :
    ModelReplay w tail sig k y := by
  intro s source start model J x h
  have rel := h.rel.raise (sig k)
  have left := rel.nmiUniform h.suffix delivery
  let a := raiseSignal (sig k) y
  have right : BusStep tail a (RunNmi.enter (input tail a)) := by
    have step := delivery a.cpu.external (tail.uartStatus a.stepNum) [] (.refl _)
    dsimp only at step
    rw [List.append_nil] at step
    exact step
  exact .inr ⟨_,_,left.1,right,rel.nmiBus h.suffix,fun _ => left.noMmio h.boot.1⟩

end Kernel.Proofs.Direct.BootPair
