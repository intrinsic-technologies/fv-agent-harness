import Kernel.Proofs.PrepTablesModel
import Kernel.Proofs.UserInstrPrefix

namespace Kernel.Proofs.Direct.UserInstr
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure PortBitmap (m : Ram) : Prop where
  lo : peek m 0x1202066 = some 0x68
  hi : peek m 0x1202067 = some 0
  permission : ∀ p : Addr, 0x1202068 ≤ p.toNat → p.toNat < 0x1204069 → peek m p = some 0xff

namespace PortBitmap

variable {m r : Ram} {i : Fin 16} {s z : BusCpu}
variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

private theorem fill (m : Ram) :
    PortBitmap (put (ramWriteU16 m 0x1202066 0x68) 0x1202068 8193 (fun _ => 0xff)) := by
  constructor
  · rw [peek_put _ _ _ _ _ (by decide),ite_eq_right (by decide)]
    unfold ramWriteU16
    rw [peek_write,ite_eq_right (by decide),peek_write,ite_eq_left rfl] <;> rfl
  · rw [peek_put _ _ _ _ _ (by decide),ite_eq_right (by decide)]
    unfold ramWriteU16
    rw [peek_write,ite_eq_left (by decide)] <;> rfl
  · intro p lo hi
    rw [peek_put _ _ _ _ _ (by decide),ite_eq_left (And.intro lo hi)]

theorem tables (m : Ram) : PortBitmap (Descriptors.tables m) := by
  unfold Descriptors.tables
  exact fill _

theorem frame (io : PortBitmap m) (f : Frame (DescriptorTables c6iMetalLayout).contains m r) :
    PortBitmap r := by
  refine ⟨(f 0x1202066 (by decide)).trans io.lo,(f 0x1202067 (by decide)).trans io.hi,?_⟩
  intro p lo hi
  have inside : (DescriptorTables c6iMetalLayout).contains p :=
    ⟨Nat.le_trans (by decide : 0x1200000 ≤ 0x1202068) lo,hi⟩
  exact (f p inside).trans (io.permission p lo hi)

theorem boot [NetworkConfig] (hb : Booted pin w e b) : PortBitmap b.cpu.external := by
  obtain ⟨m,h⟩ := PrepTables.model_tables hb
  exact (tables m).frame (h.mono fun _ hp => ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (by decide)⟩)

theorem variant (io : PortBitmap s.external.ram) (v : Prefix.Variant i s z) :
    PortBitmap z.external.ram := by
  obtain ⟨_,_,_,agree,rfl⟩ := v
  exact io.frame (fun p hp => agree p (.inr (.inr hp)))

end PortBitmap
end Kernel.Proofs.Direct.UserInstr
