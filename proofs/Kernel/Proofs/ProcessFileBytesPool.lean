import Kernel.Proofs.RunServiceRamfsWritePool
import Kernel.Proofs.FsRunHandoff

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy (KStack SCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Outside (d : Addr) (n : Nat) (p : Addr) : Prop :=
  Metadata p ∨ c6iMetalLayout.ramfsPool.contains p ∧ ¬ Window d.toNat n p

def Retain (K : Addr → Prop) (d : Addr) (n : Nat) (p : Addr) : Prop :=
  K p ∨ Outside d n p

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {n : Nat}
    {x : View} {s a d dst : Addr}

theorem Outside.stack (p : Addr) (hp : Outside d n p) : ¬ KStack p := by
  intro stack
  unfold KStack at stack
  rcases hp with (hint | tab) | ⟨pool,_⟩
  · unfold Window at hint
    omega
  · omega
  have : 0x100000000 ≤ p.toNat := pool.1
  omega

theorem Retain.stack (keep : Away w K) (p : Addr) (hp : Retain K d n p) : ¬ KStack p :=
  hp.elim (keep.stack p) (Outside.stack p)

theorem Retain.range (keep : Away w K) (span : PoolSpan w dst d n) :
    ∀ k, k < n → ¬ Retain K d n (d + bump k) := by
  intro k hk miss
  have := span.start
  have := span.stop
  have eq : (d + bump k).toNat = d.toNat + k := addr_sum _ _ (by omega)
  rcases miss with prior | (hint | tab) | ⟨_,off⟩
  · exact keep.range span k hk prior
  · unfold Window at hint
    omega
  · omega
  exact off ⟨by omega,by omega⟩

theorem Retain.zero (hw : valid w) (keep : Away w K)
    (ip : x.pc = 0x2036e9) (sp : x.regs[4] = s+16) (st : Stack s) (arg : x.regs[7] = d)
    (span : PoolSpan w dst d 4096) (pool : Direct.HighCopy.PoolBacked x.ram) :
    Track w C (Retain K d 4096) 2061 x (Direct.HighCopy.Zeroed s 0x2036ee dst d x) := by
  have hi := st.hi
  have start := poolCall HighCopy.ip2036e9 (target := 0x206f40)
    (ret := 0x2036ee) (by decide +kernel) rfl (by decide) ip sp st
  refine (HighCert.ATrackTP.ofStack start (Retain.stack (d := d) (n := 4096) keep)).bind (k := 2060) ?_
  rintro y ⟨entry,flags⟩
  have c := zeroCalled entry flags st arg span pool
  exact (StackCopy.HighCopy.kzero_page_tameP c.entry
    (fun _ => FsRun.Read.pool_private span) (Retain.range keep span) (Retain.stack keep)
    (Direct.HighCert.safePool hw span).offKey (fun k hk => HighCopy.PoolLog.byte span k hk _)
    st.lo (by omega)).weaken fun _ post => c.finish sp post

theorem Retain.fill (hw : valid w) (keep : Away w K)
    (ip : x.pc = 0x20353a) (sp : x.regs[4] = s+16) (st : Stack s) (arg : x.regs[7] = dst)
    (len : x.regs[2] = bump n) (zero : x.regs[6] = 0) (span : PoolSpan w dst d n)
    (pool : Direct.HighCopy.PoolBacked x.ram) :
    Track w C (Retain K d n) (1 + Direct.Fill.cost n) x (HighCopy.WriteFill s dst d n x) := by
  have hi := st.hi
  have start := poolCall HighCopy.ip20353a (target := 0x206ef0)
    (ret := 0x20353f) (by decide +kernel) rfl (by decide) ip sp st
  refine (HighCert.ATrackTP.ofStack start (Retain.stack (d := d) (n := n) keep)).bind ?_
  rintro y ⟨entry,_⟩
  exact (StackCopy.HighCopy.memset_tameP (entry.fillCaller (stack16 st) arg len span pool)
    (fun _ => FsRun.Read.pool_private span) (Retain.range keep span) (Retain.stack keep)
    (Direct.HighCert.safePool hw span).offKey (fun k hk => HighCopy.PoolLog.byte span k hk _)
    st.lo (by omega)).weaken fun _ post => entry.filled sp (stack16 st) zero post

theorem Retain.copy (hw : valid w) (keep : Away w K)
    (ip : x.pc = 0x2035b9) (sp : x.regs[4] = s+16) (st : Stack s)
    (arg : x.regs[7] = dst) (len : x.regs[2] = bump n) (src : x.regs[6] = a)
    (span : PoolSpan w dst d n) (pool : Direct.HighCopy.PoolBacked x.ram)
    (inp : Inside Inputs a n) (pres : Direct.Present x.ram) (sep : Separate s 16 a n) :
    Track w C (Retain K d n) (1 + Direct.HighCopy.cost n) x (HighCopy.WriteCopy s dst d a n x) := by
  have hi := st.hi
  have low := inp.1
  have off (k : Nat) (hk : k < n) : ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k) := by
    apply SysTransition.low_private
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  have start := poolCall HighCopy.ip2035b9 (target := 0x206e60)
    (ret := 0x2035be) (by decide +kernel) rfl (by decide) ip sp st
  refine (HighCert.ATrackTP.ofStack start (Retain.stack (d := d) (n := n) keep)).bind ?_
  rintro y ⟨entry,_⟩
  have call := entry.copyCaller (stack16 st) arg len src span pool inp pres sep
  exact (StackCopy.HighCopy.memcpy_tameP call (Direct.HighCopy.input_stable inp)
    (Direct.HighCopy.high_stable span.high) (fun i hi v _ => HighCopy.PoolLog.byte span i hi v)
    (fun _ => off) (fun _ => FsRun.Read.pool_private span) (Retain.range keep span) (Retain.stack keep)
    (Direct.HighCert.OffKey.low hw (by omega)) (Direct.HighCert.safePool hw span).offKey
    st.lo (by omega)).weaken fun _ post => entry.copied sp (stack16 st) sep post

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
