import Kernel.Proofs.ProcessFilesWriteLeafMap
import Kernel.Proofs.ProcessFilesWriteCountResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.DwordCompare.Write (filePos LowReturn Written)
open RunGuardCold.Fresh (Replied)
set_option autoImplicit false

def Limit (pos v : Addr) : Prop :=
  v = SlotModel.ColdGuardWrite.noSpace ∨ v = 0 ∨ pos.toNat + v.toNat ≤ 0x800000

def Final (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr) (z : View) : Prop :=
  (LowReturn x i s ret z ∨ ∃ o v, Written w x i s ret o v z ∧
    SlotModel.RamfsWrite.CountOrFull v ∧ Limit (filePos x.ram o) v) ∧ Change x.ram z.ram

def MappedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 1 l h ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.HighCopy.PoolLog w) w e sig) l h t c ∧
      SlotModel.HighCert.TrapResult (fun _ => False) w e h
        (Final w (view h) i 0x123feb0 0x200cae) c

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
