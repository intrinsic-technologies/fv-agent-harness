import Kernel.Proofs.ProcessOutWriteKeep
import Kernel.Proofs.RunServiceRamfsWrite

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessOutside.Write (Keep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Scratch (w : InitialWorld) (K : Addr → Prop) : Prop where
  stack : ∀ p, K p → ¬ KStack p
  bitmap : ∀ p : Addr, 0x4292e0 ≤ p.toNat → p.toNat < 0x629300 → ¬ K p
  pool : ∀ p, HighCopy.PoolLog w p 0 → ¬ K p

theorem scratchSafe (w : InitialWorld) : Scratch w Keep := by
  refine ⟨Keep.stack,?_,?_⟩
  · intro p lo hi
    exact Keep.metadata (by omega) hi fun hp => by have := hp.bounds; omega
  intro p area hp
  have := hp.bounds
  unfold HighCopy.PoolLog at area
  omega

variable {x : View} {a : Addr} {j b n : Nat} {w : InitialWorld} {C : Prop} {K : Addr → Prop}

theorem store64 {pc next v : Addr} {rex : UInt8} {reg : BitVec 3} {am : AddrMode}
    {Q : View → Prop} (site : SlotModel.Site pc (Form.store64 rex reg am))
    (htm : Tame pc (Form.store64 rex reg am)) (ip : x.pc = pc)
    (step : pc + BitVec.ofNat 64 (3+am.tail.length) = next)
    (ea : x.ea am (3+am.tail.length) = a)
    (val : x.reg (Direct.Form.operandReg rex reg) = v)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat+8 ≤ 0x629300)
    (miss : ∀ p : Addr, a.toNat ≤ p.toNat → p.toNat < a.toNat+8 → ¬ K p)
    (cont : Track w C K n ⟨next,x.regs,x.flags,memStore x.ram a v⟩ Q) :
    Track w C K (n+1) x Q := by
  refine HighCert.ATrackTP.issue site ip ?_ ?_ htm (fun _ => ?_)
  · change Inside Workspace (x.ea am (3+am.tail.length)) 8
    rw [ea]
    exact metaArea lo hi
  · intro q
    change ∀ p b, (p,b) ∈ (Write.store (x.ea am (3+am.tail.length))
      (x.reg (Direct.Form.operandReg rex reg))).journal → ¬ K p
    rw [ea]
    apply SysTransition.storeOK
    intro k hk
    have := addr_sum a k (by omega)
    exact miss _ (by omega) (by omega)
  · change Track w C K n ⟨x.pc+BitVec.ofNat 64 (3+am.tail.length),x.regs,x.flags,
      memStore x.ram (x.ea am (3+am.tail.length)) (x.reg (Direct.Form.operandReg rex reg))⟩ Q
    rw [ea,ip,step,val]
    exact cont

theorem bitmapPair (safe : Scratch w K) (ip : x.pc = 0x2036c3) (idx : x.regs[6] = bump j)
    (val : x.regs[9] = (1#64 <<< b) ||| bitmapWord x.ram j) (hj : j < poolWords) :
    Track w C K 2 x (fun t => t.pc = 0x2036d2 ∧ t.regs = x.regs ∧ t.ram = mark x.ram j b) := by
  have bounds := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  refine store64 (a := bitmapAddr j) (next := 0x2036cb) ip2036c3
    (tame_auto ip2036c3 rfl mxField_rfl) ip (by decide +kernel) ?_ val (by omega) bounds.2
    (fun p _ _ => safe.bitmap p (by omega) (by omega)) ?_
  · change x.regs[6] <<< 3 + 0x429300#64 = _
    rw [idx,word_ea]
  refine store64 (a := 0x4292e8) (next := 0x2036d2) ip2036cb
    (tame_auto ip2036cb rfl mxField_rfl) rfl (by decide +kernel) ?_ idx
    (by decide) (by decide) ?_ ?_
  · change (0x2036cb : Addr) + 7 + (0x225c16#32).signExtend 64 = 0x4292e8
    decide +kernel
  · intro p lo hi
    change 0x4292e8 ≤ p.toNat at lo
    change p.toNat < 0x4292e8+8 at hi
    exact safe.bitmap p (by omega) (by omega)
  · exact .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.OutsidePool [
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.Away => Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside.Scratch,
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.Away.stack => Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside.Scratch.stack,
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.Away.pool => Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside.Scratch.pool,
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.markPair => Kernel.Proofs.Direct.SlotModel.RamfsWrite.Outside.bitmapPair
] in
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.fromStack
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.prepareZero
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.writeZero
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.gapTrack
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.startRounds
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.nextChunk
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.endLoop
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.endFull
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.copyChunk
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.returnCount
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.returnValue
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.Start.check
