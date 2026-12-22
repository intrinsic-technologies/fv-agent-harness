import Kernel.Proofs.PrepMapSpan

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {m t : Ram} {a : Addr} {r : PhysRange} {l : Loader}
variable {w : InitialWorld} {env : PlatformEnv} {i : Nat} {e : Entry}

theorem load32 (m : Ram) (lo : a.toNat + 4 ≤ 2^30) :
    memLoad m a 32 = (ramReadU32 m a).toBitVec :=
  let bus : Uart.Bus := ⟨m,0,[],[]⟩
  (BusMemory.load_ram bus a 32 lo).symm.trans (BusMemory.load_dword bus a lo)

theorem load64 (m : Ram) (lo : a.toNat + 8 ≤ 2^30) : memLoad m a 64 = ramReadU64 m a :=
  let bus : Uart.Bus := ⟨m,0,[],[]⟩
  (BusMemory.load_ram bus a 64 lo).symm.trans (BusMemory.load_word bus a lo)

theorem load32_wide (m : Ram) (lo : a.toNat + 4 ≤ 2^30) :
    (memLoad m a 32).setWidth 64 = bump (ramReadU32 m a).toNat := by
  rw [load32 m lo]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,bump,BitVec.toNat_ofNat]
  rfl

structure Header (l : Loader) (m : Ram) : Prop where
  flags : memLoad m l.info 32 &&& 0x4c = 0x4c
  mapSize : (memLoad m (l.info + 44) 32).setWidth 64 = bump (24*l.entries.length)
  map : (memLoad m (l.info + 48) 32).setWidth 64 = l.map
  count : (memLoad m (l.info + 20) 32).setWidth 64 = bump l.sources.length
  mods : (memLoad m (l.info + 24) 32).setWidth 64 = l.mods
  cmd : (memLoad m (l.info + 16) 32).setWidth 64 = l.cmd

theorem header (h : l.Valid w env m) : Header l m := by
  obtain ⟨_,_,flags,cmd,modsCount,mods,mapSize,map⟩ := h.mbiHeader
  have lo : l.info.toNat + 52 ≤ 0x40000000 :=
    LoaderSpan.safe_bound (LoaderSpan.info_ok h).1
  have field (k : Addr) (bound : k.toNat ≤ 48) :
      (memLoad m (l.info + k) 32).setWidth 64 = bump (ramReadU32 m (l.info + k)).toNat := by
    apply load32_wide
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · rw [load32 (a := l.info) m (by omega)]
    have mask := congrArg UInt32.toBitVec flags
    exact mask
  · rw [field 44 (by decide),mapSize,Nat.mul_comm]
  · rw [field 48 (by decide),map,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [field 20 (by decide),modsCount,h.modules.1]
  · rw [field 24 (by decide),mods,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [field 16 (by decide),cmd,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def cursor (l : Loader) (i : Nat) := l.map + bump (24*i)

theorem cursor_nat (h : l.Valid w env m) (hi : i ≤ l.entries.length) :
    (cursor l i).toNat = l.map.toNat + 24*i := by
  have bound : l.map.toNat + 24*l.entries.length ≤ 0x40000000 :=
    LoaderSpan.safe_bound (LoaderSpan.map_ok h).1
  exact addr_sum _ _ (by omega)

theorem cursor_next (l : Loader) (i : Nat) : cursor l (i+1) = cursor l i + 24 := by
  rw [cursor,cursor,Nat.mul_succ,← bump_add,← BitVec.add_assoc]
  rfl

structure Record (m : Ram) (p : Addr) (e : Entry) : Prop where
  safe : SafeSpan ⟨p,24⟩
  backed : Backed m ⟨p,24⟩
  len : memLoad m p 32 = 20
  base : memLoad m (p+4) 64 = e.1.base
  size : memLoad m (p+12) 64 = bump e.1.size
  kind : memLoad m (p+20) 32 = e.2.toBitVec
  pos : 0 < e.1.size
  fits : e.1.base.toNat + e.1.size < 2^64

theorem record_at (h : l.Valid w env m) (atIndex : l.entries[i]? = some e) :
    Record m (cursor l i) e := by
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  have cur := cursor_nat h (Nat.le_of_lt hi)
  obtain ⟨safe,backed⟩ := LoaderSpan.map_ok h
  have bound : l.map.toNat + 24*l.entries.length ≤ 0x40000000 := LoaderSpan.safe_bound safe
  have endPos : (cursor l i).toNat + 24 ≤ 0x40000000 := by omega
  have addr (k : Addr) (hk : k.toNat ≤ 20) : (cursor l i + k).toNat =
      (cursor l i).toNat + k.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨len,base,size,kind,pos,fits,_⟩ := h.memoryMap.2.1 i e atIndex
  refine ⟨LoaderSpan.safe_sub safe ?_ ?_,?_,?_,?_,?_,?_,pos,fits⟩
  · change l.map.toNat ≤ (cursor l i).toNat
    omega
  · change (cursor l i).toNat + 24 ≤ l.map.toNat + 24*l.entries.length
    omega
  · intro p hp
    apply backed
    change (cursor l i).toNat ≤ p.toNat ∧ p.toNat < (cursor l i).toNat + 24 at hp
    change l.map.toNat ≤ p.toNat ∧ p.toNat < l.map.toNat + 24*l.entries.length
    omega
  · rw [load32 (a := cursor l i) m (by omega)]
    exact congrArg UInt32.toBitVec len
  · rw [load64 (a := cursor l i + 4) m (by rw [addr 4 (by decide)]; simp only [BitVec.reduceToNat]; omega)]
    exact base
  · rw [load64 (a := cursor l i + 12) m (by rw [addr 12 (by decide)]; simp only [BitVec.reduceToNat]; omega)]
    exact (show ramReadU64 m (cursor l i + 12) = bump e.1.size by
      rw [← size,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl)
  · rw [load32 (a := cursor l i + 20) m (by rw [addr 20 (by decide)]; simp only [BitVec.reduceToNat]; omega)]
    exact congrArg UInt32.toBitVec kind

structure Stored (m : Ram) (a : Addr) (r : PhysRange) : Prop where
  lo : memLoad m a 32 = spanLo r
  hi : memLoad m (a+4) 32 = spanHi r

def packed (r : PhysRange) : Addr :=
  (spanLo r).setWidth 64 ||| ((spanHi r).setWidth 64 <<< 32)

theorem Stored.word (s : Stored m a r) (bound : a.toNat + 8 ≤ 2^30) :
    memLoad m a 64 = packed r := by
  have lim : (a+4).toNat + 4 ≤ 2^30 := by
    simp only [BitVec.toNat_add,BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have ofNat (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by simp
  rw [load64 m bound,ramReadU64,ofNat,ofNat,← load32 (a := a) m (by omega),← load32 m lim,s.lo,s.hi]
  rfl

theorem packed_lo (r : PhysRange) : (packed r).setWidth 32 = spanLo r := by
  unfold packed
  generalize spanLo r = lo
  generalize spanHi r = hi
  bv_kernel

theorem packed_hi (r : PhysRange) : packed r >>> 32 = (spanHi r).setWidth 64 := by
  unfold packed
  generalize spanLo r = lo
  generalize spanHi r = hi
  bv_kernel

theorem stored (m : Ram) (a : Addr) (r : PhysRange) (bound : a.toNat + 8 ≤ 2^30) :
    Stored (memStore (memStore m a (spanLo r)) (a+4) (spanHi r)) a r := by
  have first : Separate (a+4) 4 a 4 := by
    unfold Separate
    simp only [BitVec.toNat_add,BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · rw [read_past _ _ _ _ _ first,read_back _ _ _ (by decide) (by decide)]
  · exact read_back _ _ _ (by decide) (by decide)

end Kernel.Proofs.Direct.PrepMap
