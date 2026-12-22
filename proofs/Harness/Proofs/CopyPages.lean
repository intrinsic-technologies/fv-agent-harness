import Harness.Proofs.ProbePages
import Harness.Proofs.MemcpyCall
import Harness.Proofs.Window.Split

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

theorem topBits (h : IsMapped live buf.toNat) : buf >>> 26 = 64 := by
  have lo := h.1
  have hi := h.2.1
  unfold startVA extent at *
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change _ = 64
  omega

theorem pageNat (a : Home) (h : IsMapped live pos) :
    (atPage a pos).toNat = (a.data + page pos)*4096 := by
  have := a.small
  have := pageBound h
  unfold pages at *
  exact wordNat (by omega)

theorem userNat (a : Home) (h : IsMapped live buf.toNat) :
    (userAt a buf).toNat = a.data*4096 + (buf.toNat-startVA) := by
  have := a.small
  have := h.2.1
  unfold extent pages at *
  exact wordNat (by omega)

theorem offsetBits (buf : Word) :
    (buf.setWidth 32 &&& 4095).setWidth 64 = num (buf.toNat % 4096) := by
  have h := mask buf.toNat
  rw [show num buf.toNat = buf by simp [num]] at h
  exact h

theorem insertOffset (a : Home) (h : IsMapped live buf.toNat) :
    atPage a buf.toNat ||| num (buf.toNat % 4096) = userAt a buf := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,pageNat a h,wordNat (by omega),userNat a h]
  have hi := Nat.or_div_two_pow (a := (a.data + page buf.toNat)*4096)
    (b := buf.toNat % 4096) (n := 12)
  have lo := Nat.or_mod_two_pow (a := (a.data + page buf.toNat)*4096)
    (b := buf.toNat % 4096) (n := 12)
  rw [show buf.toNat % 4096 / 2^12 = 0 by omega,Nat.or_zero] at hi
  rw [show (a.data + page buf.toNat)*4096 % 2^12 = 0 by omega,Nat.zero_or] at lo
  have := h.1
  unfold page startVA at *
  omega

theorem bounds (who : Fin 16) (h : IsMapped live pos) :
    (c6iMetalLayout.slotBase who).toNat ≤ (atPage (homeOf who) pos).toNat ∧
    (atPage (homeOf who) pos).toNat <
      (c6iMetalLayout.slotBase who + num (c6iMetalLayout.slotSize who)).toNat := by
  have p := pageBound h
  have cap := (layouts who).2.2.2.2.2.1
  have base : (homeOf who).data*4096 = (c6iMetalLayout.slotBase who).toNat := (layouts who).2.2.2.1
  have top := (by decide : ∀ j : Fin 16, (c6iMetalLayout.slotBase j + num (c6iMetalLayout.slotSize j)).toNat =
    (c6iMetalLayout.slotBase j).toNat + c6iMetalLayout.slotSize j) who
  rw [top,pageNat _ h]
  unfold pages extent at *
  omega

theorem slotsHigh (who : Fin 16) :
    2^32 ≤ (homeOf who).data*4096 ∧ (homeOf who).data*4096 + extent ≤ 2^38 := by
  revert who
  decide

theorem placeUser (who : Fin 16) (h : IsMapped live buf.toNat) :
    2^32 ≤ (userAt (homeOf who) buf).toNat ∧ (userAt (homeOf who) buf).toNat < 2^38 := by
  have bound := slotsHigh who
  have low := h.1
  have high := h.2.1
  rw [userNat _ h]
  refine ⟨Nat.le_trans bound.1 (Nat.le_add_right ..),Nat.lt_of_lt_of_le (Nat.add_lt_add_left ?_ _) bound.2⟩
  exact Nat.sub_lt_left_of_lt_add low high

theorem advancedVA (sp : Span live buf.toNat n) (lt : i < n) :
    (buf + num i).toNat = buf.toNat + i := by
  have := no_wrap sp (by omega)
  rw [BitVec.toNat_add,wordNat (by omega)]; omega

theorem mappedAfter (sp : Span live buf.toNat n) (lt : i < n) :
    IsMapped live (buf + num i).toNat := by
  rw [advancedVA sp lt]; exact sp i lt

open Pipes (HoldsBytes)

def userByte (who : Fin 16) (buf : Word) (i : Nat) : Word :=
  userAt (homeOf who) buf + num i

def Resident (mem : Ram) (who : Fin 16) (buf : Word) (n : Nat) : Prop :=
  ∀ i < n, (mem[userByte who buf i]?).isSome

theorem userByte_zero (who : Fin 16) (buf : Word) :
    userByte who buf 0 = userAt (homeOf who) buf :=
  BitVec.add_zero _

theorem userByte_shift (who : Fin 16) (sp : Span live buf.toNat n) (lt : i < n) :
    userByte who buf i = userAt (homeOf who) (buf + num i) := by
  have first : IsMapped live buf.toNat := by simpa using sp 0 (by omega)
  rw [userByte, userAt, userAt, advancedVA sp lt, offset _ first.1]
  rfl

theorem userByte_bounds (who : Fin 16) (sp : Span live buf.toNat n) (lt : i < n) :
    2^32 ≤ (userByte who buf i).toNat ∧ (userByte who buf i).toNat < 2^38 := by
  rw [userByte_shift who sp lt]
  exact placeUser who (mappedAfter sp lt)

theorem userByte_place (who : Fin 16) (sp : Span live buf.toNat n) (lt : i < n) :
    Place (userByte who buf i) :=
  .inr (userByte_bounds who sp lt)

theorem userByte_inj (who : Fin 16) (sp : Span live buf.toNat n)
    (hi : i < n) (hj : j < n) (eq : userByte who buf i = userByte who buf j) : i = j := by
  rw [userByte_shift who sp hi, userByte_shift who sp hj] at eq
  have natEq := congrArg BitVec.toNat eq
  rw [userNat _ (mappedAfter sp hi), userNat _ (mappedAfter sp hj),
    advancedVA sp hi, advancedVA sp hj] at natEq
  have f0 : IsMapped live buf.toNat := by simpa using sp 0 (by omega)
  have lo := f0.1
  omega

theorem Resident.move (h : Resident mem who buf n) (sp : Span live buf.toNat n)
    (eq : High mem' mem) : Resident mem' who buf n := by
  intro i lt
  rw [eq _ (.inr (userByte_bounds who sp lt).1)]
  exact h i lt

theorem Resident.ofHoldsBytes {data : List UInt8}
    (h : HoldsBytes mem (userAt (homeOf who) buf) data) (eq : data.length = n) :
    Resident mem who buf n := by
  intro i lt
  have hb := (h i (eq ▸ lt)).2
  simp [userByte, hb]

end Transfer
end JobChannel.HTTPS.Agent.Low
