import Kernel.Proofs.RoleLoaderExecInodeAStep
import Kernel.Proofs.RoleLoaderExecInodeLoop
import Kernel.Proofs.RoleLoaderExecInodeSource

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure IPreparedG (w : InitialWorld) (i : Fin 16) (s src : Addr) (n : Nat) (j : Nat)
    (m t : Ram) (x0 : View) : Prop where
  space : Space i t
  rs : ∀ y : View, y.ram = t → SlotModel.FsRun.Read.Source w y n
  ino : memLoad t (src+4) 32 = BitVec.ofNat 32 n
  kind : elfSrcKind t src ≠ 0
  size : 0 < (phFilesz m (phAt j)).toNat → elfSrcSize t src = inoSize t n
  valid : PhdrValid m (phAt j) (elfSrcSize t src)
  fields : Fields s j m t
  source : memLoad t (s-56) 64 = src
  mapped : ∀ done : Addr, done.toNat < (phMemsz m (phAt j)).toNat →
    Small (done+phVa m (phAt j)) ∧ Mapped t i (done+phVa m (phAt j))
  size0 : inoSize t n = inoSize x0.ram n
  blk0 : ∀ k, k < 2048 → inoBlk t n k = inoBlk x0.ram n k

variable {i : Fin 16} {s src info done len va filesz off : Addr} {n j : Nat}
  {x y z x0 : View} {w : InitialWorld} {D : Addr → Prop} {m t q : Ram}

theorem IPreparedG.after (h : Caller i s src info x) (p : IPreparedG w i s src n j m t x0)
    (a : ITransfer i s t q) : IPreparedG w i s src n j m q x0 := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  have nb : n < 256 := (p.rs {x with ram := t} rfl).bound
  have records : ∀ addr : Addr, addr.toNat < 0x629300 → offInode i s addr := by
    intro addr hp
    unfold offInode data Window
    omega
  have desc : Frame (Window src.toNat 24) t q := by
    refine a.frame.mono ?_
    intro addr hp
    unfold Window at hp
    unfold offInode data Window
    omega
  have region := h.srcRange
  have sizeQ : inoSize q n = inoSize t n := by
    have ia := inodeAddr_toNat nb
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply a.frame.load
    exact ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => records p (by omega)⟩
  have blkQ : ∀ k, k < 2048 → inoBlk q n k = inoBlk t n k := by
    intro k hk
    have ba := blkAddr_toNat nb hk
    unfold inoBlk
    apply a.frame.load
    exact ⟨by rw [ba]; omega,by rw [ba]; omega,fun p lo hi => records p (by omega)⟩
  refine ⟨a.space h p.space,?_,?_,?_,?_,?_,p.fields.frame h ?_,?_,?_,sizeQ.trans p.size0,
    fun k hk => (blkQ k hk).trans (p.blk0 k hk)⟩
  · intro y hy
    apply SlotModel.FsRun.Read.Source.frame (p.rs {y with ram := t} rfl)
    rw [hy]
    refine a.frame.mono ?_
    intro addr hp
    rcases hp with ⟨lo,hi⟩ | pool
    · exact records addr hi
    · have lo := Nat.le_trans
        (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
      have hi : addr.toNat < 47 * 2^30 := Nat.lt_of_lt_of_le pool.2 (by decide)
      unfold offInode data Window
      omega
  · have descIn : Inside (Window src.toNat 24) src 24 := ⟨region.1,region.2.1,fun _ l u => ⟨l,u⟩⟩
    exact (desc.load (n := 32) (descIn.sub 4 4 (by decide))).trans p.ino
  · have kd : elfSrcKind q src = elfSrcKind t src := by
      unfold elfSrcKind
      exact desc.load (n := 32) ⟨by have := region.1; omega,region.2.1,fun _ l u => ⟨l,by omega⟩⟩
    rw [kd]
    exact p.kind
  · intro pos
    rw [size_frame desc region.2.1 region.1,sizeQ]
    exact p.size pos
  · rw [size_frame desc region.2.1 region.1]
    exact p.valid
  · refine a.frame.mono ?_
    intro addr hp
    unfold spills Window at hp
    unfold offInode data Window
    omega
  · have area : Inside (offInode i s) (s-56) 8 := by
      have low : Inside (offLookup s) (s-56) 8 := h.offLookup 56 (by decide)
      refine ⟨low.1,low.2.1,?_⟩
      intro addr l u
      have bound := low.1
      have b56 : (s-56).toNat = s.toNat - 56 := h.below 56 (by decide)
      unfold offInode data Window
      omega
    exact (a.frame.load (n := 64) area).trans p.source
  · intro cur fit
    obtain ⟨sm,old⟩ := p.mapped cur fit
    exact ⟨sm,old.frame sm ((a.tables h).mono fun p hp => .inl (UserState.pages_area i p hp))⟩

theorem inodeRoundReadCost_reference {s : Addr} (p : IPreparedG w i s src n j m y.ram x0) (start count : Addr) :
    inodeRoundReadCost y n start count = inodeRoundReadCost x0 n start count := by
  have rs := p.rs y rfl
  have big : (inoSize x0.ram n).toNat ≤ 0x800000 := by
    rw [← p.size0]
    exact rs.fs.size n rs.bound
  have e := SlotModel.FsRun.Read.cost_congr' (x := refView x0 start count)
    (x' := refView y start count) (n := n) (by simp [refView,View.put]) (by simp [refView,View.put])
    p.size0 big p.blk0
  unfold inodeRoundReadCost
  rw [e]

structure IPreparedS (w : InitialWorld) (i : Fin 16) (s src : Addr) (n : Nat) (j : Nat)
    (m t : Ram) (x0 : View) : Prop where
  space : Space i t
  rs : ∀ y : View, y.ram = t → SlotModel.FsRun.Read.Source w y n
  ino : memLoad t (src+4) 32 = BitVec.ofNat 32 n
  kind : elfSrcKind t src ≠ 0
  zero : inoSize t n = 0
  valid : PhdrValid m (phAt j) (elfSrcSize t src)
  fields : Fields s j m t
  source : memLoad t (s-56) 64 = src
  mapped : ∀ done : Addr, done.toNat < (phMemsz m (phAt j)).toNat →
    Small (done+phVa m (phAt j)) ∧ Mapped t i (done+phVa m (phAt j))
  size0 : inoSize t n = inoSize x0.ram n
  blk0 : ∀ k, k < 2048 → inoBlk t n k = inoBlk x0.ram n k

theorem truncatedRoundReadCost_reference {s : Addr} (p : IPreparedS w i s src n j m y.ram x0) (start count : Addr) :
    truncatedRoundReadCost y n start count = truncatedRoundReadCost x0 n start count := by
  have rs := p.rs y rfl
  have big : (inoSize x0.ram n).toNat ≤ 0x800000 := by
    rw [← p.size0]
    exact rs.fs.size n rs.bound
  have e := SlotModel.FsRun.Read.cost_congr' (x := refView x0 start count)
    (x' := refView y start count) (n := n) (by simp [refView,View.put]) (by simp [refView,View.put])
    p.size0 big p.blk0
  unfold truncatedRoundReadCost
  rw [e]

def shortRoundCost (x0 : View) (n : Nat) (va len filesz off : Addr) : Nat :=
  54 + (10 + (10 + (11 + (2 + truncatedRoundReadCost x0 n (0+off) (copyCount va len filesz 0)))))

end Kernel.Proofs.Direct.ProcRecovery.Load
