import Kernel.Proofs.HighCopyLoop
import Kernel.Proofs.HighCopyZeroLoop
import Kernel.Proofs.HighCopyFillLoop
import Kernel.Proofs.HighCert
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.SlotMap
import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.LoaderSpanMemory

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Args (s ret dst src : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206e60
  sp : x.regs[4] = s+8
  arg : x.regs[7] = dst
  srcReg : x.regs[6] = src
  len : x.regs[2] = bump n
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure Caller (s ret dst d src a : Addr) (n : Nat) (x : View) : Prop
    extends Args s ret dst src n x where
  input : n ≠ 0 → HighCert.Read x.ram src a n
  area : n ≠ 0 → HighCert.Store x.ram dst d n
  spill : n ≠ 0 → Separate s 8 a n
  disjoint : n ≠ 0 → Separate s 16 d n
  buffers : n ≠ 0 → Separate d n a n

abbrev Stable (D : Addr → Prop) (p : Addr) (n : Nat) :=
  ∀ i, i < n → HighCert.Dma (p + bump i) → D (p + bump i)

abbrev Log (J : Addr → UInt8 → Prop) (m : Ram) (d a : Addr) (n : Nat) :=
  ∀ i, i < n → ∀ v, peek m (a + bump i) = some v → J (d + bump i) v

variable {s ret dst d src a : Addr} {n : Nat} {x : View} {m : Ram}
variable {D P : Addr → Prop} {u : Fin 16}

theorem Caller.bound (h : Caller s ret dst d src a n x) : n < 2^64 := by
  by_cases ne : n = 0
  · omega
  · have := (h.area ne).hi
    omega

theorem copy_start_high (h : Caller s ret dst d src a n x) :
    Cert (5 + PrepCopy.Bus.setup n) x (Loop x s dst d a n 0) := by
  have low : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  exact PrepCopy.Bus.entry h.pc h.sp h.arg h.len low h.spill h.bound

theorem high_stable (high : BusMemory.High dst d n) : Stable D d n := by
  intro i hi hd
  have := (high.byte hi).1
  unfold HighCert.Dma bump at hd
  omega

theorem input_stable (inp : Inside Inputs a n) : Stable D a n := by
  intro i hi hd
  have hp : Inputs (a+bump i) := inp.byte i hi
  unfold HighCert.Dma at hd
  unfold Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at hp
  omega

theorem slot_region (lo : (c6iMetalLayout.slotBase u).toNat ≤ d.toNat)
    (hi : d.toNat + n ≤ (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u)
    (back : UserRun.SlotBacked m u) : HighCert.Region P m (kva d) d n := by
  have high := slot u lo hi
  have := high.hi
  refine ⟨.inl high,fun i h => back _ ?_⟩
  change (c6iMetalLayout.slotBase u).toNat ≤ (d + bump i).toNat ∧
    (d + bump i).toNat < (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem small_region (back : UserRun.SlotBacked m u) {k : Nat} (hk : k < 32) (l : Fin 512) :
    HighCert.Region P m (kva (SlotMap.base4K u k l)) (SlotMap.base4K u k l) 4096 := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base4K_geometry u hk l
  exact slot_region lo hi back

theorem huge_region (back : UserRun.SlotBacked m u) {j : Nat} {k : Fin 512}
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u) {i : Nat} (hi : i < 512) :
    let p := SlotMap.base2M u j k + bump (4096*i)
    HighCert.Region P m (kva p) p 4096 := by
  obtain ⟨_,⟨_,lo,stop⟩,limit⟩ := SlotMap.base2M_geometry u fit
  change (c6iMetalLayout.slotBase u).toNat + userWindowSize ≤ _ at lo
  change (SlotMap.base2M u j k).toNat + 0x200000 ≤ (c6iMetalLayout.slotBase u).toNat +
    c6iMetalLayout.slotSize u at stop
  apply slot_region _ _ back
  all_goals
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega

theorem pool_region (lo : c6iMetalLayout.ramfsPool.base.toNat ≤ d.toNat)
    (hi : d.toNat + n ≤ c6iMetalLayout.ramfsPool.base.toNat + c6iMetalLayout.ramfsPool.size)
    (back : GrubBoot.Backed m c6iMetalLayout.ramfsPool) :
    HighCert.Region P m (kva d) d n := by
  have high := pool lo hi
  have := high.hi
  refine ⟨.inl high,fun i h => back _ ?_⟩
  unfold PhysRange.contains bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem low_read (inp : Inside Inputs a n) (back : Present m) : HighCert.Read m a a n :=
  ⟨.inr ⟨rfl,inp.mono fun _ => .inl⟩,fun i hi => back _ (inp.byte i hi)⟩

theorem module_read {bytes : ByteArray} (image : LoaderSpan.Contents m a bytes)
    (lo : 0x900000 ≤ a.toNat) (hi : a.toNat + bytes.size ≤ 0xe80000) :
    HighCert.Read m a a bytes.size := by
  refine ⟨.inr ⟨rfl,by omega,by omega,?_⟩,fun i h =>
    image.backed _ (LoaderSpan.member image.fits h)⟩
  intro p start stop
  exact .inr (.inr (.inr ⟨by omega,by omega⟩))

theorem tx_store (back : FlowCert.DmaBacked m) (lo : enaTxBufBase ≤ d.toNat)
    (hi : d.toNat+n ≤ enaTxBufBase + enaTxBufPoolSize) :
    HighCert.Store m d d n := by
  change 0x1620000 ≤ d.toNat at lo
  change d.toNat+n ≤ 0x1630000 at hi
  have inside : Inside HighCert.Dma d n :=
    ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  exact ⟨.inr ⟨rfl,inside.mono fun _ => .inr⟩,fun i h => back _ (inside.byte i h)⟩

end Kernel.Proofs.Direct.HighCopy
