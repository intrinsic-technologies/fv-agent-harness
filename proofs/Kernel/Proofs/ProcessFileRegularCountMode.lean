import Kernel.Proofs.ProcessFileRegularCountBoot
import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFilesChmodTables
import Kernel.Proofs.RamfsMetadataBlocks

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.FamilyFiles (chmodUpdate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def vacant (m : Ram) : Prop := ∀ u : Inode, 4 ≤ u.val →
  inoId m u.val = 0 → inoMode m u.val &&& 0xf000 = 0

def both (m : Ram) : Prop := account m ∧ vacant m

private theorem beginVacant [Kernel.Proofs.NetworkConfig] {m : Ram} (boot : Initial m) : vacant m := by
  rintro ⟨i,hi⟩ lo _
  change 4 ≤ i at lo
  have initialMode : inoMode m i = 0 := by
    obtain ⟨_,r,installed,fr⟩ := boot.origin
    have cell : Inside (fun p => InitialBytes p ∧
        ∀ q : Nat, q < 256 → ¬ Window (q * 8296 + 0x222b00) 4 p)
        (inodeAddr i + 16) 4 := by
      have md : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
        fieldAddr_toNat hi (c := 16) (by decide)
      rw [inodeAddr_toNat hi] at md
      unfold Inside
      rw [md]
      refine ⟨by omega,by omega,?_⟩
      intro p low high
      constructor
      · unfold InitialBytes Window
        omega
      intro q _
      unfold Window
      by_cases hq : q < i <;> omega
    refine (fr.load (n := 32) cell).trans ?_
    change memLoad r (BitVec.ofNat 64 (0x222ae0 + 8296*i) + BitVec.ofNat 64 16) 32 = 0
    rw [← BitVec.ofNat_add]
    have base : 0x22ac80 ≤ 0x222ae0 + 8296*i + 16 := by omega
    have zero := (Allocation.zero_field (width := 32)
      (offset := 0x222ae0 + 8296*i + 16 - 0x22ac80) installed.rest
      (by omega)).ram (by decide)
    rw [Nat.add_sub_of_le base] at zero
    exact zero
  change inoMode m i &&& 0xf000 = 0
  rw [initialMode] <;> decide

theorem firstBoth [Kernel.Proofs.NetworkConfig] : AtStart both := by
  intro w e sig b j boot first
  exact ⟨start boot first,beginVacant (ProcessFiles.checkedFirst boot first)⟩

theorem clearType (m : Ram) {i : Nat} (hi : i < 256) :
    inoMode (clearSlot m i) i &&& 0xf000 = 0 := by
  have := inodeAddr_bounds hi
  have md : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have nm : (inodeAddr i + 40).toNat = (inodeAddr i).toNat + 40 :=
    fieldAddr_toNat hi (c := 40) (by decide)
  unfold inoMode clearSlot
  rw [read_past _ (inodeAddr i + 40) (0 : BitVec 8) (inodeAddr i + 16) 32
    (by unfold Separate; omega), read_back _ _ _ (by decide) (by decide)] <;> decide

theorem permissions {m : Ram} {i : Nat} (hi : i < 256) (arg : Addr)
    (old : vacant m) : vacant (chmodUpdate m i arg) := by
  intro u high free
  have data := ChmodData.update (m := m) (arg := arg) hi
  rw [chmodType m hi arg u]
  exact old u high ((data.id u).trans free)

def prefixBytes (u : Inode) := Window (inodeAddr u.val).toNat 20

theorem viaPrefix {m r : Ram} (u : Inode) (fr : Frame (prefixBytes u) m r)
    (old : vacant m) (lo : 4 ≤ u.val) (free : inoId r u.val = 0) :
    inoMode r u.val &&& 0xf000 = 0 := by
  have := inodeAddr_bounds u.isLt
  have area : Inside (prefixBytes u) (inodeAddr u.val) 20 :=
    ⟨by omega,by omega,fun _ l h => ⟨l,h⟩⟩
  have idEq : inoId r u.val = inoId m u.val := by
    unfold inoId
    apply fr.load
    exact ⟨by omega,by omega,fun _ l h => ⟨l,by omega⟩⟩
  have mdEq : inoMode r u.val = inoMode m u.val :=
    fr.load (n := 32) (area.sub 16 4 (by decide))
  rw [mdEq]
  exact old u lo (idEq.symm.trans free)

theorem stableBoth {m r : Ram} (fr : Frame support m r) (old : both m) : both r := by
  refine ⟨stable fr old.1,?_⟩
  intro u high free
  refine viaPrefix u (fr.mono ?_) old.2 high free
  intro p hit
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hit
  exact .inl (.inl (by omega))

theorem readBoth : Framed both := by
  intro m r fr
  exact stableBoth (fr.mono fun _ h => ⟨by have := inside h; omega,(inside h).2⟩)

theorem replyBoth : ReplyFrame both := by
  intro i m n fr old
  refine ⟨reply fr old.1,?_⟩
  intro u high free
  refine viaPrefix u (fr.mono ?_) old.2 high free
  intro p hit
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hit
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
  unfold SlotModel.SysTransition.OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  omega

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
