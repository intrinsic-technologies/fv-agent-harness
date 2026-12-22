import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.FsRunPool
import Kernel.Proofs.ProcessRunRoles
import Kernel.Proofs.KernelObjects.Ramfs.Addresses
import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.FsRunRefs

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev Protected (w : InitialWorld) (m : Ram) :=
  SecretInv (keyPages w) (bump (bootSecretKeyLen w)) m

variable {m : Ram} {w : InitialWorld} {n i j off len : Nat}
  {s : TraceStates} {k : Nat} {caller : Fin 16} {req : BitVec 32}

theorem reserved_of_secret (key : Protected w m) : Reserved w m := by
  intro b hb
  rw [Allocation.bitmap_addr]
  exact key.key_used b hb

theorem live_uid (roles : ProcessRun.Roles s k) (alive : live lm (s k) caller) :
    memLoad (s k).cpu.external (proc lm caller + 700) 32 ≠ 0 := by
  have read := ProcessRun.field_load (s k) caller (off := 700) (by decide)
  intro zero
  apply roles.uid alive
  apply UInt32.toBitVec_inj.mp
  exact read.symm.trans zero

theorem data_span (fs : RamfsInv poolWords m) (key : Protected w m)
    (ino : i < 256) (ordinary : i ≠ 2) (index : j < 2048) (size : off+len ≤ 4096)
    (allocated : inoBlk m i j ≠ 0) :
    let pa := blockPa (inoBlk m i j)
    PoolSpan w (kva pa + bump off) (pa + bump off) len :=
  file_span ((key.excl i j ino ordinary index).resolve_left allocated)
    (fs.blk i j ino index) size

theorem descriptor_file (tables : FdTables m) (balance : Balanced m)
    (caller : Fin 16) (fd : Fin 32) (h : slotNumber m caller fd = n) (nz : n ≠ 0)
    (kind : ofKind m (n-1) = 1) (obj : (ofObj m (n-1)).toNat = i) :
    i < 256 ∧ i ≠ 2 ∧ i ≠ 3 := by
  have bound := tables.slots caller fd
  rw [h] at bound
  let idx : Fin 128 := ⟨n-1,by omega⟩
  rw [slot_read] at h
  have busy := balance.holds caller fd idx (by change _ = n-1+1; omega)
  let b : Uart.Bus := ⟨m,0,[],[]⟩
  have low : (openFileAddr lm idx.val).toNat + 4 ≤ 2^30 := by
    rw [file_nat idx.isLt]; omega
  have refread : memLoad m (openFileAddr lm idx.val) 32 =
      (ramReadU32 m (openFileAddr lm idx.val)).toBitVec :=
    (BusMemory.load_ram b _ 32 low).symm.trans (BusMemory.load_dword b _ low)
  have nonzero : (openFile m idx).refs ≠ 0 := by
    rw [file_read]
    change (memLoad m (openFileAddr lm idx.val) 32).toNat ≠ 0
    rw [refread]
    intro zero
    exact busy (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq zero))
  have valid := tables.objects idx nonzero
  rw [file_read] at valid
  change ValidObject (ofKind m (n-1)).toNat (ofObj m (n-1)).toNat at valid
  rw [kind,obj,show (1 : BitVec 32).toNat = 1 by decide] at valid
  rcases valid with ⟨_,small,excl⟩ | ⟨tags,_⟩
  · exact ⟨small,excl rfl 2 (.inl rfl),excl rfl 3 (.inr (.inl rfl))⟩
  · omega

end Kernel.Proofs.Direct.FsRun
