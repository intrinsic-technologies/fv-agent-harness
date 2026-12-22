import Kernel.Proofs.PrepJoinBacking
import Kernel.Proofs.BootTablesLong

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {p : Addr} {w : InitialWorld} {cpu : X86.State Ram} {l : Loader}
variable {e tail : PlatformEnv} {s : GrubBoot.State} {model : PlatformState}

theorem table_byte {t : Table} {m n : Ram} (bound : t.bounded)
    (left : t.Holds m) (right : t.Holds n) (hit : t.region.contains p) :
    peek m p = peek n p := by
  change t.base.toNat ≤ p.toNat ∧ p.toNat < t.base.toNat + 8*t.count at hit
  unfold Table.bounded at bound
  let i := (p.toNat - t.base.toNat) / 8
  let j := (p.toNat - t.base.toNat) % 8
  have hi : i < t.count := by unfold i; omega
  have hj : j < 8 := by unfold j; omega
  have offset := addr_sum t.base (8*i) (by omega)
  have pos : t.base + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j = p := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_sum _ _ (by omega),offset]
    unfold i j
    omega
  rw [← pos,left i hi j hj,right i hi j hj]

def Hole (p : Addr) : Prop := ¬ ∃ t ∈ BootPT.tables, t.region.contains p

theorem hole_byte (hole : Hole p) (m : Ram) :
    peek (installBootPageTables c6iMetalLayout m) p =
      if (⟨0x1a00000,0x9000⟩ : PhysRange).contains p then some 0 else peek m p := by
  have untouched : ∀ t ∈ BootPT.tables, Apart Hole t.base (8*t.count) := by
    intro t ht
    refine ⟨BootPT.bounded _ ht,?_⟩
    intro a ha
    have no : ¬ (t.base.toNat ≤ a.toNat ∧ a.toNat < t.base.toNat + 8*t.count) :=
      fun hit => ha ⟨t,ht,hit⟩
    omega
  rw [BootPT.real,Table.frame_all _ untouched p hole,peek_zero_range _ _ _ (by decide)]

variable [Kernel.Proofs.NetworkConfig]

theorem cleared_long (long : LongEntry pin l e cpu) (hole : Hole p)
    (clear : (⟨0x1a00000,0x9000⟩ : PhysRange).contains p) :
    peek cpu.external p = some 0 := by
  have area : BootPT.area p := by
    change 0x1a00000 ≤ p.toNat ∧ p.toNat < 0x1a09000 at clear
    unfold BootPT.area
    omega
  obtain ⟨_,_,_,_,_,_,eq⟩ := long
  have ext := congrArg (fun x : X86.State Ram => x.external) eq
  rw [ext]
  change peek (earlyIdt pin (installBootPageTables c6iMetalLayout _)) p = _
  rw [BootPT.early_frame _ p area,hole_byte hole,ite_eq_left clear]

theorem pages_agree (long : LongEntry pin l e cpu)
    (hb : Booted pin (entryWorld w cpu.external s) tail model)
    (backed : Backed cpu.external c6iMetalLayout.pageTables)
    (kept : Frame BootPT.area cpu.external s.cpu.external) :
    Frame BootPT.area s.cpu.external model.cpu.external := by
  intro p area
  rw [kept p area]
  by_cases hit : ∃ t ∈ BootPT.tables, t.region.contains p
  · obtain ⟨t,mem,which⟩ := hit
    exact table_byte (BootPT.bounded _ mem) (BootPT.boot hb t mem)
      (BootPT.for_long long t mem) which
  obtain ⟨d,hd,_,image⟩ := (entry hb).memory
  have bounds := area
  unfold BootPT.area at bounds
  rw [image,installed,hb.1.1.layoutIsC6iMetal,payload_frame hb.1 _ p (.inl (by omega)),
    hole_byte hit]
  split
  · rename_i clear
    exact (cleared_long long hit clear).symm
  · rename_i notClear
    change ¬ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x1a09000) at notClear
    have retain : retainedByte p = true := by
      simp only [retainedByte,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      omega
    have apart : ¬ MmioMemory (entryWorld w cpu.external s) p := by
      unfold MmioMemory
      rw [nic_addr hb.1]
      change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
                (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
      omega
    rw [install_frame hb.1 _ _ _ p (by unfold Kept; omega),
      loaded_frame d.ram p (by unfold inText inRO inData inBSS; omega),
      reset_value hb.1 hd (.inr (.inr (.inl area))) apart]
    have present : (peek s.cpu.external p).isSome := by
      rw [kept p area]
      exact backed p area
    exact (retained_value w cpu.external s p retain (fun _ => kept p area) present).trans (kept p area)

end Kernel.Proofs.Direct.PrepJoin
