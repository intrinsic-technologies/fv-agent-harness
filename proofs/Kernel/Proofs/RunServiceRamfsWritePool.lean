import Kernel.Proofs.RunServiceRamfsWriteStack
import Kernel.Proofs.RunServiceRamfsWriteZero
import Kernel.Proofs.SysTransitionReadStores

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy (KStack SCert)
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Away (w : InitialWorld) (K : Addr → Prop) : Prop where
  stack : ∀ p, K p → ¬ KStack p
  «meta» : ∀ p : Addr, 0x222ae0 ≤ p.toNat → p.toNat < 0x629300 → ¬ K p
  pool : ∀ p, HighCopy.PoolLog w p 0 → ¬ K p

abbrev Track (w : InitialWorld) (C : Prop) (K : Addr → Prop) :=
  HighCert.ATrackTP w C K (fun _ => False) (HighCopy.PoolLog w)

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {n : Nat}
  {x y : View} {s a d dst target ret pc : Addr} {Q : View → Prop}

theorem Away.range (keep : Away w K) (span : PoolSpan w dst d n) :
    ∀ k, k < n → ¬ K (d + bump k) :=
  fun k hk => keep.pool _ (HighCopy.PoolLog.byte span k hk _)

theorem fromStack (keep : Away w K) (h : SCert n x Q) : Track w C K n x Q :=
  HighCert.ATrackTP.ofStack h keep.stack

theorem stack16 (st : ColdGuardWrite.Stack s) : Inside Workspace s 16 := by
  simpa using st.area.sub 0 16 (by decide)

theorem poolCall {delta : BitVec 32} (site : Site pc (Form.call delta))
    (jump : pc+5+delta.signExtend 64 = target) (next : pc+5 = ret)
    (low : target.toNat < 2^30) (ip : x.pc = pc) (sp : x.regs[4] = s+16)
    (st : Stack s) :
    SCert 1 x (fun y => HighCopy.PoolEntry s target ret x y ∧ y.flags = x.flags) := by
  have off : x.sp-8 = s+8 := by
    change x.regs[4]-8 = _
    rw [sp,show s+16 = s+8+8 by rw [BitVec.add_assoc]; rfl, BitVec.add_sub_cancel]
  have lo := st.lo
  have hi := st.hi
  have plus : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  refine StackCopy.Rules.callAt site target ret jump next low ip ?_ ?_ ?_ ?_
  · rw [off]; exact st.area.sub 8 8 (by decide)
  · rw [off]; omega
  · rw [off]; omega
  rw [off]
  refine .done ⟨⟨rfl,by simp [View.put],?_,rfl⟩,rfl⟩
  intro j hj free
  simp at free
  simp [View.put,Ne.symm free]

theorem zeroCalled (c : HighCopy.PoolEntry s 0x206f40 0x2036ee x y)
    (flags : y.flags = x.flags) (st : Stack s) (arg : x.regs[7] = d)
    (span : PoolSpan w dst d 4096) (pool : Direct.HighCopy.PoolBacked x.ram) :
    HighCopy.ZeroCalled s 0x2036ee dst d x y := by
  refine ⟨⟨c.pc,c.sp,(c.regs 7 (by decide) (by decide)).trans arg,span.high,
    ((pool.keep c.keep).span (P := HighCert.Writable) span).present,stack16 st,
    by decide,?_⟩,c.regs,flags,c.ram⟩
  rw [c.ram,word64_at]

theorem writeZero (hw : valid w) (keep : Away w K)
    (ip : x.pc = 0x2036e9) (sp : x.regs[4] = s+16) (st : Stack s) (arg : x.regs[7] = d)
    (span : PoolSpan w dst d 4096) (pool : Direct.HighCopy.PoolBacked x.ram) :
    Track w C K 2061 x (Direct.HighCopy.Zeroed s 0x2036ee dst d x) := by
  have hi := st.hi
  refine (fromStack keep (poolCall HighCopy.ip2036e9 (target := 0x206f40)
    (ret := 0x2036ee) (by decide +kernel) rfl (by decide) ip sp st)).bind (k := 2060) ?_
  rintro y ⟨entry,flags⟩
  have c := zeroCalled entry flags st arg span pool
  exact (StackCopy.HighCopy.kzero_page_tameP c.entry
    (fun _ => FsRun.Read.pool_private span) (keep.range span) keep.stack
    (Direct.HighCert.safePool hw span).offKey (fun k hk => HighCopy.PoolLog.byte span k hk _)
    st.lo (by omega)).weaken fun _ post => c.finish sp post

theorem writeFill (hw : valid w) (keep : Away w K)
    (ip : x.pc = 0x20353a) (sp : x.regs[4] = s+16) (st : Stack s) (arg : x.regs[7] = dst)
    (len : x.regs[2] = bump n) (zero : x.regs[6] = 0) (span : PoolSpan w dst d n)
    (pool : Direct.HighCopy.PoolBacked x.ram) :
    Track w C K (1 + Direct.Fill.cost n) x (HighCopy.WriteFill s dst d n x) := by
  have hi := st.hi
  refine (fromStack keep (poolCall HighCopy.ip20353a (target := 0x206ef0)
    (ret := 0x20353f) (by decide +kernel) rfl (by decide) ip sp st)).bind ?_
  rintro y ⟨entry,_⟩
  exact (StackCopy.HighCopy.memset_tameP (entry.fillCaller (stack16 st) arg len span pool)
    (fun _ => FsRun.Read.pool_private span) (keep.range span) keep.stack
    (Direct.HighCert.safePool hw span).offKey (fun k hk => HighCopy.PoolLog.byte span k hk _)
    st.lo (by omega)).weaken fun _ post => entry.filled sp (stack16 st) zero post

theorem writeCopy (hw : valid w) (keep : Away w K)
    (ip : x.pc = 0x2035b9) (sp : x.regs[4] = s+16) (st : Stack s)
    (arg : x.regs[7] = dst) (len : x.regs[2] = bump n) (src : x.regs[6] = a)
    (span : PoolSpan w dst d n) (pool : Direct.HighCopy.PoolBacked x.ram)
    (inp : Inside Inputs a n) (pres : Direct.Present x.ram) (sep : Separate s 16 a n) :
    Track w C K (1 + Direct.HighCopy.cost n) x (HighCopy.WriteCopy s dst d a n x) := by
  have hi := st.hi
  have low := inp.1
  have off (k : Nat) (hk : k < n) : ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k) := by
    apply SysTransition.low_private
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  refine (fromStack keep (poolCall HighCopy.ip2035b9 (target := 0x206e60)
    (ret := 0x2035be) (by decide +kernel) rfl (by decide) ip sp st)).bind ?_
  rintro y ⟨entry,_⟩
  have call := entry.copyCaller (stack16 st) arg len src span pool inp pres sep
  exact (StackCopy.HighCopy.memcpy_tameP call (Direct.HighCopy.input_stable inp)
    (Direct.HighCopy.high_stable span.high) (fun i hi v _ => HighCopy.PoolLog.byte span i hi v)
    (fun _ => off) (fun _ => FsRun.Read.pool_private span) (keep.range span) keep.stack
    (Direct.HighCert.OffKey.low hw (by omega)) (Direct.HighCert.safePool hw span).offKey
    st.lo (by omega)).weaken fun _ post => entry.copied sp (stack16 st) sep post

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
