import Kernel.Proofs.RoleLoaderExecInodeASeg

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s src info : Addr} {n j k nr : Nat} {zb : Bool}
  {x y z x0 : View} {w : InitialWorld} {D : Addr → Prop} {a m t : Ram}

theorem Caller.rowInputG (h : Caller i s src info x)
    (rs : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad x.ram (src+4) 32 = BitVec.ofNat 32 n) (kind : elfSrcKind x.ram src ≠ 0)
    (size : elfSrcSize x.ram src = inoSize x.ram n ∨ inoSize x.ram n = 0) :
    IRowInputG w i s src info n (decide (elfSrcSize x.ram src ≠ inoSize x.ram n)) x.ram
      (started s src info x) x := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have nb : n < 256 := (rs x rfl).bound
  have fr := h.initial
  have low : ∀ addr : Addr, addr.toNat < 0x629300 → ¬ Window (s.toNat-112) 120 addr := by
    intro addr hp bad
    unfold Window at bad
    omega
  have desc : Frame (Window src.toNat 24) x.ram (started s src info x) := by
    refine fr.mono ?_
    intro addr hp bad
    unfold Window at hp bad
    omega
  have region := h.srcRange
  have sizeQ : inoSize (started s src info x) n = inoSize x.ram n := by
    have ia := inodeAddr_toNat nb
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply fr.load
    exact ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => low p (by omega)⟩
  have blkQ : ∀ k, k < 2048 → inoBlk (started s src info x) n k = inoBlk x.ram n k := by
    intro k hk
    have ba := blkAddr_toNat nb hk
    unfold inoBlk
    apply fr.load
    exact ⟨by rw [ba]; omega,by rw [ba]; omega,fun p lo hi => low p (by omega)⟩
  have descIn : Inside (Window src.toNat 24) src 24 := ⟨region.1,region.2.1,fun _ l u => ⟨l,u⟩⟩
  refine ⟨h.space.localWrite h h.initial,h.localTables h.initial,?_,?_,?_,?_,?_,sizeQ,blkQ,
    (started_fields h).1,(started_fields h).2⟩
  · intro y hy
    apply SlotModel.FsRun.Read.Source.frameOutsideProcesses (rs x rfl)
    rw [hy]
    refine fr.mono ?_
    intro addr hp
    rcases hp with hp | ⟨lo,hi⟩ | ⟨lo,hi⟩ | pool
    · unfold Window at hp
      exact low addr (by omega)
    · exact low addr (by omega)
    · exact low addr hi
    · have lo := Nat.le_trans
        (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
      intro bad
      unfold Window at bad
      omega
  · exact (desc.load (n := 32) (descIn.sub 4 4 (by decide))).trans ino
  · have kd : elfSrcKind (started s src info x) src = elfSrcKind x.ram src := by
      unfold elfSrcKind
      exact desc.load (n := 32) ⟨by have := region.1; omega,region.2.1,fun _ l u => ⟨l,by omega⟩⟩
    rw [kd]
    exact kind
  · intro hz
    rw [size_frame desc region.2.1 region.1,sizeQ]
    simpa using hz
  · intro hz
    rw [sizeQ]
    have ne : elfSrcSize x.ram src ≠ inoSize x.ram n := by simpa using hz
    exact size.resolve_left ne

def rowShort (zb : Bool) (m : Ram) (j : Nat) : Bool :=
  zb && decide (phType m (phAt j) = 1) && decide (0 < (phFilesz m (phAt j)).toNat)

def hasShort (zb : Bool) (m : Ram) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, j => rowShort zb m j || hasShort zb m k (j+1)

def rowsCostG (i : Fin 16) (x0 : View) (n : Nat) (zb : Bool) (m : Ram) : Nat → Nat → Ram → Nat
  | 0, _, _ => 0
  | k+1, j, table =>
    if rowShort zb m j then oneShortCost i x0 n m j table
    else oneCostI i x0 n m j table + rowsCostG i x0 n zb m k (j+1) (nextTable i m j table)

theorem oneShort_frame (fr : Frame ProcRecovery.scratch m t) (hi : j < 16) (i : Fin 16) (a : Ram) :
    oneShortCost i x0 n t j a = oneShortCost i x0 n m j a := by
  obtain ⟨_,off,va,file,len⟩ := row_frame fr j hi
  unfold oneShortCost shortSegCost shortRoundCost pageCount firstPage Check.endVal
  rw [off,va,file,len]

def inodeLoadCostG (i : Fin 16) (x : View) (n : Nat) (zb : Bool) (info : Addr) :=
  15 + (rowsCostG i x n zb x.ram (headerCount x.ram info) 0 x.ram +
    cond (hasShort zb x.ram (headerCount x.ram info) 0) 0 10)

end Kernel.Proofs.Direct.ProcRecovery.Load
