import Kernel.Proofs.ProcessFilesMarked
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Statement
open ProcessView (link descriptor)

def Binding (x : PlatformState) (p : Fin 16) (fd : Nat) (row : Fin 16) (write : Bool) : Prop :=
  ∃ (f : Fin 32) (o : Fin 128), f.val = fd ∧ descriptor x p f o ∧
    (ramReadU32 x.cpu.external (Transport.openFileAddr link o.val + 4)).toNat =
      (if write then 4 else 3) ∧
    (ramReadU32 x.cpu.external (Transport.openFileAddr link o.val + 8)).toNat = row.val

def Inheritable (x : PlatformState) (p : Fin 16) (f : Fin 32) : Prop :=
  (FsRecovery.entry x.cpu.external p f).extractLsb' 16 8 &&& 2 = 0

def ForkBindings (x y : PlatformState) (p : Fin 16) : Prop :=
  ∃ c : Fin 16, p ≠ c ∧ 3 ≤ c.val ∧
    (Transport.procField link y c link.procPidOff).toNat = y.cpu.GPR[0].toNat ∧
    Transport.procField link y c link.procStateOff = 1 ∧
    (∀ (f : Fin 32) row write, Binding y c f.val row write ↔
      Inheritable x p f ∧ Binding x p f.val row write) ∧
    (∀ i, i ≠ c → ∀ fd row write, Binding y i fd row write ↔ Binding x i fd row write)

structure DupBindings (x y : PlatformState) (p : Fin 16) : Prop where
  alias : ∀ row write, Binding x p x.cpu.GPR[7].toNat row write →
    y.cpu.GPR[0] = -9 ∨ y.cpu.GPR[0] = x.cpu.GPR[6] ∧
      Binding y p x.cpu.GPR[6].toNat row write
  prior : ∀ i fd row write, Binding y i fd row write →
    Binding x i fd row write ∨ i = p ∧ ∃ old, Binding x i old row write

def ForkTransfer : Prop :=
  ∀ {w e sig b j t p}, Booted pin w e b → CoveredPrefix e sig b t →
    ProcessView.Call pin (traceWith e sig b) p j →
    (traceWith e sig b j).cpu.GPR[0].toNat = 22 →
    ProcessView.Files.Applied (traceWith e sig b) j t →
    0 < (traceWith e sig b t).cpu.GPR[0].toInt →
    ForkBindings (traceWith e sig b j) (traceWith e sig b t) p

def DupTransfer : Prop :=
  ∀ {w e sig b j t p}, Booted pin w e b → CoveredPrefix e sig b t →
    ProcessView.Call pin (traceWith e sig b) p j →
    (traceWith e sig b j).cpu.GPR[0].toNat = 28 →
    ProcessView.Files.Applied (traceWith e sig b) j t →
    DupBindings (traceWith e sig b j) (traceWith e sig b t) p

end Kernel.Proofs.Direct.ChildCreate
