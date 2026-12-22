import Kernel.Proofs.PrepMemoryArray
import Kernel.Proofs.PrepMemoryExit

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r : Ram} {i : Nat}
variable {a : Addr} {b : ByteArray}

theorem scan_pair (scan : Scanned w l l.sources.length r)
    (src : Module l w m i a b) (ne : b.size ≠ 0) :
    (memLoad r (spanAddr (4+i)) 32).setWidth 64 = source l i ∧
    memLoad r (spanAddr (4+i)+4) 32 = spanHi ⟨source l i,b.size⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp src.source).choose
  have pair := scan.spans (4+i) (by omega)
  rw [stack_module src,normal,ite_eq_right ne] at pair
  rw [source_eq src,pair.lo,pair.hi]
  exact ⟨spanLo_wide src.safe,rfl⟩

theorem scan_pair_at (scan : Scanned w l l.sources.length r)
    (src : Module l w m i a b) (ne : b.size ≠ 0) (lo hi : Addr)
    (ea : spanAddr (4+i) = lo) (endAddr : lo+4 = hi) :
    (memLoad r lo 32).setWidth 64 = source l i ∧
    memLoad r hi 32 = spanHi ⟨source l i,b.size⟩ := by
  have pair := scan_pair scan src ne
  rw [ea,endAddr] at pair
  exact pair

theorem widen_size (n : Nat) (bound : n < 2^32) :
    (BitVec.ofNat 32 n).setWidth 64 = bump n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (by omega),bump,addr_nat (by omega)]

theorem scan_size (scan : Scanned w l l.sources.length r)
    (src : Module l w m i a b) (hi : i < 4) (addr : Addr) (ea : sizeAddr i = addr) :
    (memLoad r addr 32).setWidth 64 = bump b.size := by
  have idx := (List.getElem?_eq_some_iff.mp src.source).choose
  have fit : a.toNat+b.size ≤ 0x40000000 := safe_bound src.safe
  rw [← ea,scan.lengths i hi,ite_eq_left idx,fileSize,src.file]
  exact widen_size b.size (by omega)

structure FileTable (w : InitialWorld) (l : Loader) (m : Ram) : Prop where
  service : (memLoad m 0x123ff50 32).setWidth 64 = source l 0
  tools : (memLoad m 0x123ff58 32).setWidth 64 = source l 1
  toolsStop : memLoad m 0x123ff5c 32 = spanHi ⟨source l 1,w.elfTools.size⟩
  host : (w.payload 3).size ≠ 0 → (memLoad m 0x123ff60 32).setWidth 64 = source l 2
  controller : (memLoad m 0x123ff68 32).setWidth 64 = source l 3
  controllerStop : memLoad m 0x123ff6c 32 = spanHi ⟨source l 3,w.elfController.size⟩
  serviceSize : (memLoad m 0x123ff80 32).setWidth 64 = bump w.elfService.size
  toolsSize : (memLoad m 0x123ff84 32).setWidth 64 = bump w.elfTools.size
  hostSize : (memLoad m 0x123ff88 32).setWidth 64 = bump (w.payload 3).size
  controllerSize : (memLoad m 0x123ff8c 32).setWidth 64 = bump w.elfController.size

theorem Scanned.files (scan : Scanned w l l.sources.length r) (hw : valid w)
    (h : l.Valid w e m) : FileTable w l r := by
  obtain ⟨_,s⟩ := LoaderSpan.service h
  obtain ⟨_,t⟩ := LoaderSpan.tools h
  obtain ⟨_,k⟩ := LoaderSpan.host h
  obtain ⟨_,c⟩ := LoaderSpan.controller h
  have sv := scan_pair_at scan s (by have := hw.1.serviceElfValid.1; omega) 0x123ff50 0x123ff54 rfl rfl
  have tl := scan_pair_at scan t (by have := hw.1.toolsElfValid.1; omega) 0x123ff58 0x123ff5c rfl rfl
  have ct := scan_pair_at scan c (by have := hw.1.controllerElfValid.1; omega) 0x123ff68 0x123ff6c rfl rfl
  exact ⟨sv.1,tl.1,tl.2,fun ne => (scan_pair_at scan k ne 0x123ff60 0x123ff64 rfl rfl).1,ct.1,ct.2,
    scan_size scan s (by decide) 0x123ff80 rfl,scan_size scan t (by decide) 0x123ff84 rfl,scan_size scan k (by decide) 0x123ff88 rfl,
    scan_size scan c (by decide) 0x123ff8c rfl⟩

end Kernel.Proofs.Direct.PrepMemory
