import Kernel.Proofs.ProcessFileBytesSamples
import Kernel.Proofs.ProcessFileBytesTransfers
import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.FsRunPreserve
import Kernel.Proofs.FamilyExecValidatorPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
open ProcessFiles ProcessFiles.WriteLeaf
open ProcessView.Files (Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def Inodes (p : Addr) : Prop := 0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e0

def FileData (p : Addr) : Prop := Inodes p ∨ c6iMetalLayout.ramfsPool.contains p

def Point (u : Inode) (p : Nat) (tag : Addr) (v : UInt8) (a : Ram) : Prop :=
  ∀ t, Frame FileData a t → ProcessView.Files.generation t u = tag ∧
    p < ProcessView.Files.size t u ∧ ProcessView.Files.byte t u p = v

variable {w : InitialWorld} {m a r t : Ram} {p n : Nat} {u : Inode} {v : UInt8}
    {tag d : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Inodes.metadata (q : Addr) (h : Inodes q) : Metadata q :=
  .inr ⟨h.1,Nat.lt_trans h.2 (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Inodes.outside (q : Addr) (h : Inodes q) : SlotModel.RamfsWrite.Outside d n q :=
  .inl (Inodes.metadata q h)

omit [Kernel.Proofs.NetworkConfig] in
theorem FileData.stack (q : Addr) (h : FileData q) : ¬ SlotModel.StackCopy.KStack q := by
  intro st
  unfold SlotModel.StackCopy.KStack at st
  rcases h with inode | pool
  · unfold Inodes at inode
    omega
  have : 0x100000000 ≤ q.toNat := pool.1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.frame (src : Point u p tag v a) (fr : Frame FileData a t) :
    Point u p tag v t :=
  fun _ endFr => src _ (fr.trans endFr)

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.stable (hw : valid w) (src : Point u p tag v a)
    (fr : Frame (Resume.StableByte w) a t) : Point u p tag v t := by
  apply src.frame
  apply fr.mono
  intro q h
  rcases h with inode | pool
  · exact Records.stable (TableBytes.records (.inl (Inodes.metadata q inode))) hw
  exact SlotModel.ProcessRun.ExecPre.pool_stable hw pool

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.ofSample (fs : RamfsInv poolWords m) (md : Frame Inodes m a)
    (live : p < (inoSize m u.val).toNat) :
    Point u p (inoId m u.val) (sample m a u.val p) a := by
  intro t fr
  have header := md.trans (fr.mono fun _ hp => .inl hp)
  have limit := fs.size u.val u.isLt
  have idx : p/4096 < 2048 := by omega
  have bounds := inodeAddr_bounds u.isLt
  have slot := blkAddr_bounds u.isLt idx
  have gen : inoId t u.val = inoId m u.val := by
    apply header.load
    exact ⟨by omega,by omega,fun _ _ _ => by unfold Inodes; omega⟩
  have len : inoSize t u.val = inoSize m u.val := by
    apply header.load
    apply Inside.plus (k := 8) (by omega) (by omega)
    exact fun _ _ _ => by unfold Inodes; omega
  have blk : inoBlk t u.val (p/4096) = inoBlk m u.val (p/4096) := by
    apply header.load
    exact ⟨by omega,by omega,fun _ _ _ => by unfold Inodes; omega⟩
  rw [generation_read,size_read,len,← ProcessFiles.WriteLeaf.sampleAt t u idx]
  refine ⟨gen,live,?_⟩
  have pool : PoolFrame a t := fr.mono fun _ hp => .inr hp
  rw [← sampleFrame fs u.isLt idx pool]
  simp only [sample,blk]

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.sampleEq (src : Point u p tag v a) :
    ProcessView.Files.generation a u = tag ∧ p < ProcessView.Files.size a u ∧
      ProcessView.Files.byte a u p = v :=
  src a (.refl _)

variable {x y : View} {C : Prop} {K : Addr → Prop} {s : Addr} {i j k b : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.zero (own : Owned m) (fs : RamfsInv poolWords m) (f : FreeAt m j b)
    (md : Frame Inodes m a) (live : p < (inoSize m u.val).toNat)
    (fr : Frame (SlotModel.RamfsWrite.Outside (page (probeIdx m j) b) 4096) a t) :
    Point u p (inoId m u.val) (sample m a u.val p) t := by
  have lim := fs.size u.val u.isLt
  rw [← sampleZeroPrefix own fs f fr u.isLt (show p/4096 < 2048 by omega)]
  exact Point.ofSample fs (md.trans (fr.mono Inodes.outside)) live

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.gap (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (old : SlotModel.ColdGuardWrite.State w x.ram) (fr : Frame Metadata m x.ram)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (h : Limited x s y)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m x.ram u.val p))
      (gapCost m x.regs[6] i) y (fun z => GapExit w x s i z ∧ Padded x i z.ram) := by
  have md := fr.mono Inodes.metadata
  refine ByteTrack.gap hw safe wr old fr arg h ?_ ?_
  · exact fun _ st => (Point.ofSample fs md live).frame (st.mono FileData.stack)
  intro gap t cut
  rw [← sampleFillPrefix own fs wr fr gap cut u.isLt live]
  exact Point.ofSample fs (md.trans (cut.mono Inodes.outside)) live

omit [Kernel.Proofs.NetworkConfig] in
theorem Point.copy (hw : valid w) (safe : Away w K) (wr : Writer x s i)
    (more : k < x.regs[1].toNat) (h : AtCopy w x s i k m y)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat)
    (done : k + part x k ≤ j)
    (miss : ¬ (u.val = i ∧ x.regs[6].toNat ≤ p ∧ p < x.regs[6].toNat+j)) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m y.ram u.val p))
      (copyCost (part x k)) y (fun z =>
        SlotModel.ColdGuardWrite.Loop x s i (k+part x k) z ∧ Current w x s i m z.ram ∧
        SlotModel.ColdGuardWrite.Copied w x s i k y.ram z.ram) := by
  refine ByteTrack.copy hw safe wr more h ?_
  intro t cut
  have lim := fs.size u.val u.isLt
  rw [← sampleCopyPrefix own fs wr more h.model h.nonzero cut u.isLt
    (show p/4096 < 2048 by omega) done miss]
  exact Point.ofSample fs ((h.model.mono Inodes.metadata).trans (cut.mono Inodes.outside)) live

end Kernel.Proofs.Direct.ProcessFileBytes
