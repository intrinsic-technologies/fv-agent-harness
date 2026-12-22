import Kernel.Proofs.ProcessOutsideDispatch
import Kernel.Proofs.ProcessOutsideFileTick
import Kernel.Proofs.AssemblyVisitRoute

namespace Kernel.Proofs.Direct.ProcessOutside.Seek
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (Avoids)
open NetRun.DenialVisit (LeafCert Widen)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def Plus (P : Addr → Prop) (p : Addr) : Prop := P p ∨ FsRun.TableBytes p
abbrev Bytes := Plus ReleaseAll
abbrev ReleaseBytes (U : Fin 4 → Prop) := Plus (ReleaseP U)

theorem widen {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (Widen ReleaseAll) (Write.store a v).journal)
    (upper : a.toNat + n/8 ≤ 2^64)
    (apart : ∀ p, Window a.toNat (n/8) p → ¬ FsRun.TableBytes p) :
    Avoids (Widen Bytes) (Write.store a v).journal := by
  refine ⟨old.1,?_⟩
  rintro p b mem ((keep|metaBytes)|passive)
  · exact old.2 p b mem (.inl keep)
  · obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    refine apart _ ?_ metaBytes
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  exact old.2 p b mem (.inr passive)

theorem high {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x62a9e2 ≤ a.toNat ∧ a.toNat + n/8 ≤ 2^64) = true) :
    Avoids (Widen Bytes) (Write.store a v).journal := by
  have bound := of_decide_eq_true check
  refine widen (SlotModel.SysSeek.Replay.avoid_high mac flag check) (by omega) ?_
  intro p range table
  have := FsRun.TableBytes.records table
  unfold Window at range
  unfold FsRun.Records at this
  omega

theorem offset (k : Fin 128) (v : Addr) :
    Avoids (Widen Bytes) (Write.store (ofileAddr k.val + 16) v).journal := by
  have := ofileAddr_bounds k.isLt
  have off : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have num : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := by
    unfold ofileAddr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine widen (SlotModel.SysSeek.Replay.avoid_offset k v) (by omega) ?_
  intro p hp table
  unfold Window at hp
  rcases table with metaBytes | ⟨i,slot⟩ | ⟨j,file⟩ | ⟨q,pipe⟩
  · unfold FsRun.Metadata Window at metaBytes
    omega
  · unfold Window at slot
    omega
  · unfold Window at file
    by_cases eq : j.val = k.val <;> omega
  unfold Window at pipe
  omega

theorem framedRelease {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Save.Safe.Proof n x Q) : LeafCert (Plus (ReleaseP U)) n x Q := by
  apply SlotModel.FsRecovery.SysClose.avoid_sites (h.mono fun p hp => ?_)
    fun _ _ site => ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩
  rcases hp with (keep|metaBytes) | passive
  · left
    rcases ReleaseP.kept keep with role | files
    · exact .inl (.inl (.inl (.inl (.inr role))))
    · exact .inl (.inl (.inr files))
  · rcases tableSplit metaBytes with inode | files
    · exact .inr inode
    exact .inl (.inl (.inl (.inr files)))
  left
  rcases SlotModel.SysTransition.Driver.Framed.fromGuard passive with g | w
  · exact .inl (.inl (.inl (.inl g)))
  exact .inr w

copy_replay Kernel.Proofs.OutsideSeek [
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseP =>
    Kernel.Proofs.Direct.ProcessOutside.Seek.ReleaseBytes,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll =>
    Kernel.Proofs.Direct.ProcessOutside.Seek.Bytes,
  Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.avoid_high =>
    Kernel.Proofs.Direct.ProcessOutside.Seek.high,
  Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.avoid_offset =>
    Kernel.Proofs.Direct.ProcessOutside.Seek.offset,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Safe.Proof,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord =>
    Kernel.Proofs.Direct.ProcessOutside.Save.LoaderBoundary.protectedFrameWord,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.framedRelease =>
    Kernel.Proofs.Direct.ProcessOutside.Seek.framedRelease
] in Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.handlerAvoid

end Kernel.Proofs.Direct.ProcessOutside.Seek
