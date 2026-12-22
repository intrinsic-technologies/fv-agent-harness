import Kernel.Proofs.NicBarNetTxTeardownPre
import Kernel.Proofs.VisitTxSendBody

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant Widen PassiveBytes)
open Direct.EgressRun (InFlight)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid.TxFlag (stopped)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {j k l t p : Nat} {f : ByteArray}

def Above (q : Addr) : Prop := Window 0x123fed8 72 q ∨ Window 0x62a9e0 2 q

theorem Above.input {q : Addr} (h : Above q) : Inputs q := by
  rcases h with s | t
  · exact SlotModel.Workspace.input (.inr (.inl (by unfold Window at s; omega)))
  · exact PassiveBytes.input (.inr (.inr (.inr (.inr t))))

theorem flagWin.input {q : Addr} (h : Window 0x62a9d8 4 q) : Inputs q :=
  SlotModel.Workspace.input (.inl (by unfold Window at h; omega))

theorem aboveApart {a : Addr} {n : Nat} (h : a.toNat + n ≤ 0x62a9e0) : Apart Above a n :=
  ⟨by omega,fun q hq => .inr (by rcases hq with s | t <;> (unfold Window at *; omega))⟩

theorem stackApart {a : Addr} {n : Nat} (lo : 0x62a9e2 ≤ a.toNat) (h : a.toNat + n ≤ 0x123fed8) :
    Apart Above a n :=
  ⟨by omega,fun q hq => by rcases hq with s | t <;> (unfold Window at *; omega)⟩

theorem winApart {a : Addr} {n s r : Nat} (h : a.toNat + n ≤ s) (hi : a.toNat + n ≤ 2^64) :
    Apart (Window s r) a n :=
  ⟨hi,fun q hq => .inr (by unfold Window at hq; omega)⟩

theorem winApartBelow {a : Addr} {n s r : Nat} (lo : s + r ≤ a.toNat) (h : a.toNat + n ≤ 2^64) :
    Apart (Window s r) a n :=
  ⟨h,fun q hq => .inl (by unfold Window at hq; omega)⟩

theorem offFrame {y y' : PlatformState} (off : Tx.nicOffline FsRun.lm y)
    (fr : Frame (Window 0x62a9d8 4) y.cpu.external y'.cpu.external) : Tx.nicOffline FsRun.lm y' := by
  have area : Inside (Window 0x62a9d8 4) 0x62a9d8 4 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have zero : memLoad y.cpu.external 0x62a9d8 32 = 0 :=
    (NicExec.flagLoad _).trans (congrArg UInt32.toBitVec off)
  have eq := (NicExec.flagLoad _).symm.trans ((fr.load (n := 32) area).trans zero)
  exact UInt32.toBitVec_inj.mp eq

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
