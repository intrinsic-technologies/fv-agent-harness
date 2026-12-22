import Kernel.Proofs.ProcessFilesOpenEffectRecovery

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.SymbolRegions (blkBitmapRegion)
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen (frameOfWrites ofileNat openHeadRam openIdRam openClearOutside)
open SlotModel.FsRun.SysOpen.Effect (Creation)
open SlotModel.FsRun.Paths (nextInode nameOutside)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {m n : Ram} {i count k : Nat} {x y z : View} {c : PlatformState}
  {p : Fin 16} {d : Fin 32} {rs : Direct.ProcessRun.Regs}

theorem counterReads (fr : Frame ReadByte m n) : nextInode n = nextInode m := by
  refine fr.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,?_⟩
  intro q lo high
  simp only [BitVec.reduceToNat] at lo high
  exact .inl (.inl (.inr ⟨by omega,by omega⟩))

private theorem counterWrite {ws : List Prelude.MemoryRegion} (f : RamWriteFrame m n ws)
    (off : ∀ w ∈ ws, w.start + w.size ≤ 0x4292e0 ∨ 0x4292e8 ≤ w.start) :
    nextInode n = nextInode m := by
  have fr : Frame (Window 0x4292e0 8) m n := by
    refine frameOfWrites f ?_
    intro q hq r hr
    have := off r hr
    unfold Window at hq
    omega
  exact fr.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

private theorem increment (m : Ram) (hi : i < 256) :
    nextInode (openHeadRam m i) = nextInode m + 1 := by
  have bounds := inodeAddr_bounds hi
  have count : (0x4292e0#64 : Addr).toNat = 0x4292e0 := rfl
  have mode : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20#64).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24#64).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  change memLoad (openHeadRam m i) 0x4292e0#64 64 = _
  dsimp only [openHeadRam,openIdRam]
  rw [read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),
    read_back _ _ _ (by decide) (by decide)]
  rfl

private theorem incrementNe {v : Addr} (room : v ≠ 0xffffffffffffffff) : v + 1 ≠ 0 := by
  bv_kernel

theorem createdCounter (h : Creation p i x y) : nextInode y.ram ≠ 0 := by
  obtain ⟨_,m,u,n,_,_,_,_,_,low,cl,names,_,ram⟩ := h.allocation
  have := inodeAddr_bounds h.bound
  have first : nextInode m = nextInode x.ram := by
    refine low.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,?_⟩
    intro q lo high hit
    simp only [BitVec.reduceToNat] at lo high
    unfold Window at hit
    omega
  have cleared : nextInode u.ram = nextInode m := by
    refine cl.frame.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,?_⟩
    intro q lo high
    simp only [BitVec.reduceToNat] at lo high
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),
      by unfold Window; omega,by unfold Window; omega⟩
  have named : nextInode n = nextInode (openHeadRam u.ram i) := by
    refine names.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,?_⟩
    intro q lo high
    simp only [BitVec.reduceToNat] at lo high
    unfold nameOutside Window
    omega
  have last : nextInode y.ram = nextInode n := by
    rw [ram]
    exact read_past _ _ _ _ _ (by decide)
  rw [last,named,increment _ h.bound,cleared,first]
  exact incrementNe h.room

theorem successCounter (hi : i < 256) (h : Mode.Success rs x count i p d k z)
    (vm : Matches z (view c)) : nextInode c.cpu.external = nextInode x.ram := by
  obtain ⟨a,af,hk,b,rdy,done⟩ := h
  have := inodeAddr_bounds hi
  have first : nextInode a.ram = nextInode x.ram := by
    refine counterWrite (af.frame hi) ?_
    intro r hr
    simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    have := ofileNat hk
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have second : nextInode b.ram = nextInode a.ram := by
    refine counterWrite rdy.frame ?_
    intro r hr
    simp only [Route.writes,Truncate.changes,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only [blkBitmapRegion] <;> omega
  have third : nextInode z.ram = nextInode b.ram := by
    rw [done.ram]
    refine counterWrite (Publish.frame _ _ _ _ _) ?_
    intro r hr
    exact .inl (Nat.le_trans (Publish.low p d r hr) (by decide))
  exact (counterReads (vm.mem.mono fun _ hp => hp.input)).trans
    (third.trans (second.trans first))

theorem failedCounter (hi : i < 256) (h : Mode.Failed rs x count i z)
    (vm : Matches z (view c)) : nextInode c.cpu.external = nextInode x.ram := by
  obtain ⟨a,b,af,roll,ret⟩ := h
  have middle : nextInode b.ram = nextInode a.ram := by
    refine counterWrite (roll.frame hi) ?_
    intro r hr
    have := inodeAddr_bounds hi
    simp only [Rollback.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only [blkBitmapRegion] <;> omega
  have last : nextInode c.cpu.external = nextInode z.ram :=
    counterReads (vm.mem.mono fun _ hp => hp.input)
  rw [last,ret.ram,middle,counterReads (fullReads hi af)]

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
