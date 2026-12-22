import Kernel.Proofs.ProcessPipeCallAttribution
import Kernel.Proofs.ProcessPipeCallReadExit
import Kernel.Proofs.ProcessPipeCallTaken

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy.Pipe (head dataAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {s : TraceStates} {j k d l t u : Nat} {i : Slot}
  {p : Rings.Pipe} {wr : Bool} {xs : List UInt8} {c : PlatformState}
  {sp ret : Addr} {y : View} {D : Addr → Prop}

theorem scalarIssuer (start : k ≤ j) (order : j < t)
    (call : Call pin s i j) (endpt : Endpoint s i j p wr) (number : nr s j = scalar wr)
    (away : Away s i j (t+1)) (same : pid s t i = pid s j i)
    (data : Copied s i j t p wr xs) : Issuer pin s k t p wr xs i j :=
  ⟨⟨start,order⟩,call,endpt,away,same,.inl ⟨number,data⟩⟩

theorem positiveResult (start : k ≤ j) (order : j < t) (lt : t < l)
    (call : Call pin s i j) (endpt : Endpoint s i j p wr) (number : nr s j = scalar wr)
    (next : Next s i j l) (same : pid s t i = pid s j i)
    (step : Rings.Step s k (t-k)) (slot : i = owner p wr)
    (hit : Commit s k t p wr xs) (data : Copied s i j t p wr xs)
    (answer : (s l).cpu.GPR[0].toNat = xs.length)
    (frame : ProcessView.Frame i (s j) (s l)
      (Buffer (s j) i (s j).cpu.GPR[6].toNat (if wr then 0 else xs.length)))
    (bytes : wr = false → BytesAt (s l) i (s j).cpu.GPR[6].toNat xs) :
    PipeResult (who s k) pin s k i j l p wr := by
  have away : Away s i j (t+1) := fun u uj ut => next.away u uj (by omega)
  exact .inr ⟨t,lt,xs,hit,whoEq step hit slot next.start order away,
    scalarIssuer start order call endpt number away same data,data,answer,frame,bytes⟩

end Kernel.Proofs.Direct.ProcessPipeCall
