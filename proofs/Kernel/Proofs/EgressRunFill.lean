import Kernel.Proofs.EgressRunDescriptor
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.DmaRunInputs

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ctrl_value (p : Nat) (len : BitVec 32) (bound : len.toNat ≤ 1514) :
    ((((((BitVec.ofNat 16 p).setWidth 32 &&& 0x100) <<< 16) ||| len) ^^^ 0x1d000000#32).toNat) =
      0x1c000000 + (1 - (p / 256) % 2) * 2 ^ 24 + len.toNat := by
  have low (x : BitVec 32) : ((x.setWidth 16).setWidth 32 &&& 0x100) = x &&& 0x100 := by
    bv_kernel
  have eq := low (BitVec.ofNat 32 p)
  rw [BitVec.setWidth_ofNat_of_le (by decide)] at eq
  rw [eq,descriptor_ctrl p len bound]

def filled (m : Ram) (p : Nat) (ctrl : BitVec 32) : Ram :=
  let d := Tx.descriptorAtRank p
  memStore (memStore (memStore (memStore m (d+4) (0#32))
    (d+8) (0x1620000#32)) (d+12) (0#32)) d ctrl

structure Fields (m : Ram) (p : Nat) (v : BitVec 32) : Prop where
  ctrl : (ramReadU32 m (Tx.descriptorAtRank p)).toNat = v.toNat
  «meta» : (ramReadU32 m (Tx.descriptorAtRank p + 4)).toNat = 0
  addr : ramReadU64 m (Tx.descriptorAtRank p + 8) = Tx.bufferAddr 0

theorem descriptor_inside (p : Nat) : Inside DmaRun.InputByte (Tx.descriptorAtRank p) 16 := by
  refine ⟨?_,?_,fun a l h => DmaRun.descriptor_input (j := p) ⟨l,h⟩⟩
  all_goals
    unfold Tx.descriptorAtRank enaTxSqBase enaDmaBase
    rw [addr_nat (by omega)]
    omega

variable {m r : Ram} {a : Addr} {p : Nat} {v : BitVec 32}

private theorem nat32 (m : Ram) (h : a.toNat + 4 ≤ 2^30) :
    (ramReadU32 m a).toNat = (memLoad m a 32).toNat := by
  rw [PrepMap.load32 m h]
  rfl

theorem Fields.frame (h : Fields m p v) (fr : Frame DmaRun.InputByte m r) : Fields r p v := by
  have inside := descriptor_inside p
  have first : Inside DmaRun.InputByte (Tx.descriptorAtRank p) 4 :=
    ⟨by have := inside.1; omega,inside.2.1,fun b l u => inside.2.2 b l (by omega)⟩
  have second : Inside DmaRun.InputByte (Tx.descriptorAtRank p + 4) 4 := inside.sub 4 4 (by decide)
  have last : Inside DmaRun.InputByte (Tx.descriptorAtRank p + 8) 8 := inside.sub 8 8 (by decide)
  constructor
  · rw [nat32 r first.1,fr.load first,← nat32 m first.1,h.ctrl]
  · rw [nat32 r second.1,fr.load second,← nat32 m second.1,h.meta]
  · rw [← PrepMap.load64 r last.1,fr.load last,PrepMap.load64 m last.1,h.addr]

private theorem two_words (limit : a.toNat + 16 ≤ 2^30)
    (lo : memLoad m (a+8) 32 = 0x1620000) (hi : memLoad m (a+12) 32 = 0) :
    ramReadU64 m (a+8) = Tx.bufferAddr 0 := by
  have l : (a+8).toNat + 4 ≤ 2^30 := by simp only [BitVec.toNat_add,BitVec.reduceToNat]; omega
  have h : (a+12).toNat + 4 ≤ 2^30 := by simp only [BitVec.toNat_add,BitVec.reduceToNat]; omega
  have bv (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by simp
  rw [ramReadU64,BitVec.add_assoc,show (8 : Addr) + 4 = 12 from rfl,bv,bv,
    ← PrepMap.load32 m l,← PrepMap.load32 m h,lo,hi]
  rfl

private theorem store_words (m : Ram) (d : Addr) (v : BitVec 32) (lim : d.toNat + 16 ≤ 2^30) :
    let z := memStore (memStore (memStore (memStore m (d+4) (0#32))
      (d+8) (0x1620000#32)) (d+12) (0#32)) d v
    memLoad z d 32 = v ∧ memLoad z (d+4) 32 = 0 ∧
    memLoad z (d+8) 32 = 0x1620000 ∧ memLoad z (d+12) 32 = 0 := by
  have a4 : (d+4).toNat = d.toNat + 4 := addr_sum d 4 (by omega)
  have a8 : (d+8).toNat = d.toNat + 8 := addr_sum d 8 (by omega)
  have a12 : (d+12).toNat = d.toNat + 12 := addr_sum d 12 (by omega)
  dsimp only
  refine ⟨read_back _ _ _ (by decide) (by decide),?_,?_,?_⟩
  · rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,
      read_back _ _ _ (by decide) (by decide)]
    all_goals first | rfl | (unfold Separate; omega)
  · rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_back _ _ _ (by decide) (by decide)]
    all_goals first | rfl | (unfold Separate; omega)
  · rw [read_past _ _ _ _ _ ?_,read_back _ _ _ (by decide) (by decide)]
    all_goals first | rfl | (unfold Separate; omega)

theorem fill (m : Ram) (p : Nat) (ctrl : BitVec 32) : Fields (filled m p ctrl) p ctrl := by
  have lim := (descriptor_inside p).1
  have a : (Tx.descriptorAtRank p + 4).toNat + 4 ≤ 2^30 := by
    simp only [BitVec.toNat_add,BitVec.reduceToNat]
    omega
  obtain ⟨cmd,metadata,lo,hi⟩ := store_words m _ ctrl lim
  constructor
  · rw [nat32 _ (show (Tx.descriptorAtRank p).toNat + 4 ≤ 2^30 by omega),filled,cmd]
  · rw [nat32 _ a,filled,metadata]
    rfl
  · exact two_words lim lo hi

def command (p : Nat) (len : BitVec 32) : BitVec 32 :=
  ((((BitVec.ofNat 16 p).setWidth 32 &&& 0x100) <<< 16) ||| len) ^^^ 0x1d000000#32

variable [Kernel.Proofs.NetworkConfig]

theorem Fields.publication {s : TraceStates} {o : TraceEvents} {w : InitialWorld}
    {f : ByteArray} {j : Nat} {len : BitVec 32}
    (h : Fields (s j).cpu.external p (command p len))
    (size : len.toNat = f.size) (pc : (s j).cpu.RIP = 0x20959b)
    (online : ¬ Tx.nicOffline KernelLinkMap.pinned (s j))
    (rank : p = Tx.publishedCount o j)
    (bell : (o j).mmioWrites = [⟨Ena.Reg.txSqDb,
      ((((BitVec.ofNat 16 p).setWidth 32 + 1#32).setWidth 16).setWidth 32).toNat.toUInt32⟩])
    (valid : Tx.validated KernelLinkMap.pinned pin w s o j 0 f) :
    Tx.publication KernelLinkMap.pinned pin w s o j p 0 f := by
  have hi := (PacketFilter.allowedEgressFrame_spec valid.1).2.1
  have active : Tx.inServiceKernel pin (s j) := by
    obtain ⟨_,call,i,u,v,le,charge,_,_,_,_,_,_,_,_,held⟩ := valid
    obtain ⟨l₁,l₂,l₃,_⟩ := charge
    exact (held j (by omega) (Nat.le_refl _)).1
  refine ⟨active,pc,online,rank,?_,rfl,hi,?_,h.meta,h.addr,valid⟩
  · rw [Tx.txDoorbellWrites,bell,descriptor_tail]
    rfl
  · rw [h.ctrl,command,ctrl_value p len (size.symm ▸ hi),size]

end Kernel.Proofs.Direct.EgressRun
