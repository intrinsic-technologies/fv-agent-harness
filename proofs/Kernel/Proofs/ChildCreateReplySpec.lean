import Kernel.Proofs.ChildCreateSpec
import Kernel.Proofs.FsSyscallPipe2Replied

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView (link BytesAt Next)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold.Fresh (RepliedW)

def Available (m : Ram) : Prop :=
  let fd := fun (f : Fin 32) => ramReadU16 m (Transport.fdAddr link 1 f)
  fd 0 ≠ 0 ∧ fd 1 ≠ 0 ∧ fd 2 = 0 ∧ fd 3 = 0

def field (m : Ram) (row : Fin 16) (offset : Nat) : Nat :=
  (ramReadU32 m (Transport.pipeAddr link row.val + BitVec.ofNat 64 offset)).toNat

def pairBytes : List UInt8 := [2,0,0,0,3,0,0,0]

structure Allocation (x y : PlatformState) (row : Fin 16) : Prop where
  returned : y.cpu.GPR[0] = 0
  copied : BytesAt y 1 x.cpu.GPR[7].toNat pairBytes
  fresh : field x.cpu.external row 0 = 0
  live : field y.cpu.external row 0 = 1
  head : field y.cpu.external row 12 = 0
  count : field y.cpu.external row 16 = 0
  reader : Binding y 1 2 row false
  writer : Binding y 1 3 row true
  only : ∀ p fd wr, Binding y p fd row wr → p = 1 ∧ fd = (if wr then 3 else 2)

def PipeReply : Prop :=
  ∀ {w e sig b j n ip l}, PhysicalEntry LiveQueueVisits w e sig b j 1 →
    IssuedCall w e sig b j 1 n ip →
    let s := traceWith e sig b
    (s j).cpu.GPR[0].toNat = 27 → (s j).cpu.GPR[6].toNat = 0 →
    Available (s j).cpu.external → j < l → (s l).cpu.CPL = 3 →
    ∃ t, j + 2 ≤ t ∧ t ≤ l ∧ CoveredPrefix e sig b t ∧
      RepliedW w e sig b j 1 ip t (s t) ∧
      (s t).cpu.GPR[0] ≠ KernelObjects.Dispatch.kBlock ∧
      (0 ≤ (s t).cpu.GPR[0].toInt → ∃ row, Allocation (s j) (s t) row)

def PipeResume : Prop :=
  ∀ {w e sig b j n ip t l}, PhysicalEntry LiveQueueVisits w e sig b j 1 →
    IssuedCall w e sig b j 1 n ip →
    let s := traceWith e sig b
    (s j).cpu.GPR[0].toNat = 27 → (s j).cpu.GPR[6].toNat = 0 →
    Available (s j).cpu.external → Next s 1 j l → CoveredPrefix e sig b l →
    j + 2 ≤ t → t ≤ l → CoveredPrefix e sig b t → RepliedW w e sig b j 1 ip t (s t) →
    (s t).cpu.GPR[0] ≠ KernelObjects.Dispatch.kBlock →
    (0 ≤ (s t).cpu.GPR[0].toInt → ∃ row, Allocation (s j) (s t) row) →
    0 ≤ (s l).cpu.GPR[0].toInt → ∃ row, Allocation (s j) (s l) row

end Kernel.Proofs.Direct.ChildCreate
