import Kernel.Proofs.UserStateTree
import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.HighCopyStaged
import Kernel.Proofs.RunServiceCopy
import Kernel.Proofs.RunServiceRunning

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Kernel.Proofs.Direct.RunService (Packet History Reading Origin Ends source)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m r : Ram} {slot : Fin 16} {va a p d : Addr} {n i j : Nat}
variable {x y : View} {v u : UInt8} {c : RxCompletion} {P : History} {f : ByteArray}
variable {D : Addr → Prop} {e : PlatformEnv} {sig : SignalSchedule}
variable {b base : PlatformState} {k h : Nat} {live : List RxCompletion}

theorem Staged.from_user (back : UserRun.SlotBacked m slot)
    (copied : ∀ j, j < n → ∃ p, userByteAddress m slot (va.toNat+j) true p ∧
      peek r (d+bump j) = peek m p) : Staged m r slot va d n := by
  intro j hj
  obtain ⟨p,access,get⟩ := copied j hj
  obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (back p (userByteAddress_in_slot access))
  exact ⟨v,get.trans read,true,p,access,read⟩

theorem packet_at (active : Reading e sig base h c live k b) :
    Packet (Origin e sig base k) b.cpu.external c := by
  obtain ⟨tail,run⟩ := active
  change RunService.Running e sig base k h (c :: (live ++ tail)) b at run
  exact run.ring.current.2

theorem packet_data (pkt : Packet P m c) (whole : Ends c) :
    ∃ f : ByteArray, f.size = c.len ∧ P c.producer f ∧
      ∀ i, i < c.len → peek m (source c + bump i) = some f[i]! := by
  obtain ⟨f,size,data,origin⟩ := pkt.data
  refine ⟨f,size,origin whole,?_⟩
  intro i hi
  rw [source,bump_add]
  exact data i (by omega)

theorem received (active : Reading e sig base h c live k b) (whole : Ends c)
    (fit : n ≤ c.len)
    (copied : ∀ j, j < n → ∃ p, userByteAddress b.cpu.external slot (va.toNat+j) true p ∧
      peek x.ram p = peek b.cpu.external (source c+bump j))
    (same : HighCert.Matches D x y) :
    ∃ f : ByteArray, f.size = c.len ∧ Origin e sig base k c.producer f ∧
      ∀ j, j < n → ∃ p, userByteAddress b.cpu.external slot (va.toNat+j) true p ∧
        peek y.ram p = some f[j]! := by
  obtain ⟨f,size,src,data⟩ := packet_data (packet_at active) whole
  refine ⟨f,size,src,?_⟩
  intro j hj
  obtain ⟨p,access,get⟩ := copied j hj
  obtain ⟨low,high⟩ := userByteAddress_in_slot access
  have start := Nat.le_trans (c6iMetalLayout_slotBounds slot).1 low
  have stop := Nat.lt_of_lt_of_le high (c6iMetalLayout_slotBounds slot).2.1
  have span : HighCert.Support D p := .inr ⟨by omega,stop⟩
  exact ⟨p,access,(same.mem p span).trans (get.trans (data j (by omega)))⟩

theorem dma_buffers (slot : Fin 16) {s : Addr}
    (low : 0x1220010 ≤ s.toNat) (high : s.toNat+80 ≤ 0x123fff8)
    (lo : 0x1610000 ≤ d.toNat) (hi : d.toNat+n ≤ 0x1630000) :
    Separate (s-16) 96 d n ∧
    Separate (c6iMetalLayout.slotBase slot) (c6iMetalLayout.slotSize slot) d n ∧
    ∀ q, Window d.toNat n q → ¬ UserMap.layoutArea q ∧ ¬ SlotInit.pages slot q := by
  have left : 47 * 2^30 ≤ (c6iMetalLayout.slotBase slot).toNat :=
    (c6iMetalLayout_slotBounds slot).1
  have right : (c6iMetalLayout.slotBase slot).toNat + c6iMetalLayout.slotSize slot ≤ 2^38 :=
    (c6iMetalLayout_slotBounds slot).2.1
  have sub : (s-16).toNat = s.toNat - 16 := by
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 16 ≤ s.toNat; omega))
  unfold Separate
  refine ⟨⟨by omega,by omega,.inl (by omega)⟩,⟨by omega,by omega,.inr (by omega)⟩,?_⟩
  intro q hq
  unfold Window at hq
  constructor
  · unfold UserMap.layoutArea Window
    omega
  · intro page
    have := UserState.pages_area slot q page
    unfold BootPT.area at this
    omega

end Kernel.Proofs.Direct.HighCopy
