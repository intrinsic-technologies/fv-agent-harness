import Kernel.Proofs.FamilyForkNoMem
import Kernel.Proofs.FamilyForkRun
import Kernel.Proofs.FamilyForkTameFinish
import Kernel.Proofs.HighCertSession
import Kernel.Proofs.FamilyForkPrepPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Direct.LoaderBoundary (PidBound)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall
  ForkNM ForkScratch trapWord)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open Assembly.Slice (CheckedTick StrongTick StrongCosted UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k n : Nat} {i : Fin 16} {ip : Addr}

def CopyHandoff (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (f : PlatformState) : Prop :=
  ∃ k' a h x l0 d0, Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a ∧
    AtDispatchEntry w e sig b k i ip k' a ∧ Span e sig (FStep w e sig) k' a h x ∧
    ForkWithTrapWords w e sig b k i h x ∧ Span e sig (FStep w e sig) h x l0 d0 ∧
    Span e sig (PrepP w e sig i) l0 d0 l f ∧
    Frame (ForkNM i) (traceWith e sig b k).cpu.external f.cpu.external ∧
    ∃ c : Fin 16, i ≠ c ∧ 3 ≤ c.val ∧ memLoad x.cpu.external (fieldAddr c 688) 32 = 0 ∧
      Selected w e i f ∧ Kept x f ∧ DataKept x f ∧ f.cpu.MXCSR = x.cpu.MXCSR ∧
      FlowCert.DmaBacked f.cpu.external ∧ restricted w f.cpu.external ∧
      CopySource (view x).regs i c (view f) ∧ ForkResources i f.cpu.external ∧
      Direct.UserImage.acceptable (copyRam f.cpu.external) i c

omit [Kernel.Proofs.NetworkConfig] in
theorem spanLe {P : Check} {t u : Nat} {a c : PlatformState} (h : Span e sig P t a u c) : t ≤ u :=
  h.fold (fun j _ => t ≤ j) (Nat.le_refl _) fun _ _ _ _ hle _ _ => Nat.le_succ_of_le hle

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
