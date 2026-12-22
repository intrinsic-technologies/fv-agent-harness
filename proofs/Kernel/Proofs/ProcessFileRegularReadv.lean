import Kernel.Proofs.ProcessFilesReadTables
import Kernel.Proofs.FamilyVectorIOParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.VectorIO (Caller Env SegCheck NoDev ReadvDoneS)
open SlotModel.SysSeek (ReadByte rowRead)
open SlotModel.DwordCompare.Write (position)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ReadvMotion : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
      {i : Fin 16} {t ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller t ret (view a) → Env i t (view a) → (C → i ≠ 0) →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (SegCheck w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (ReadvDoneS w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ ReadMotion a.cpu.external c.cpu.external)

variable {m n r : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadMotion.ofFrame (fr : Frame ReadByte m n) : ReadMotion m n := by
  have tab : Frame FsRun.TableBytes m n := fr.mono fun _ hp => .inl hp
  refine ⟨tab.mono fun _ hp => .inl hp,FsRun.TableBytes.ofile tab,?_⟩
  exact fun k _ _ => .inl (show position n k = position m k from rowRead fr k 16 64 (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadMotion.trans (left : ReadMotion m n) (right : ReadMotion n r) :
    ReadMotion m r := by
  refine ⟨left.keep.trans right.keep,fun k => (right.headers k).trans (left.headers k),?_⟩
  intro k u obj
  rcases right.positions k u ((left.obj k).trans obj) with same | bound
  · rw [same]
    exact left.positions k u obj
  right
  rw [left.agree.size u.isLt]
  exact bound

end Kernel.Proofs.Direct.ProcessFiles.Regular
