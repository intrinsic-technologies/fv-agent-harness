import Harness.Proofs.ProcessTransportPollProtectedMove
import Harness.Proofs.ServiceSecureCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Move.Sender
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (libSpill writePrefix LibLayout WriteLayout CopyInput Returned)
open Launch.Machine (textEnd)
local notation "Fr" => Launch.Machine.Frame
open Secure.Setup (prefixChange prefixData)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ} {xs : Bytes}
    {n ret : Nat} {vs : List Word}

private theorem layout (p : Fr s 0x3f (n+1) (pcAt ret :: vs))
    (limit : (pcAt ret).toNat < memoryLimit σ)
    (room : WritableRange s (gpr s 7) xs.length)
    (cut : textEnd ≤ (gpr s 7).toNat)
    (low : (gpr s 7).toNat + xs.length ≤ floor) :
    WriteLayout moveCode s xs := by
  have w := p.bank.room
  have lib : LibLayout moveCode s := by
    refine ⟨⟨?_,?_,by rw [p.bank.top]; exact limit⟩,w⟩
    · intro a e
      exact ServiceElf.slice_code (p.next (saved_change p.bank e) (by decide)) moveFound
    · intro a e
      have ch := saved_change p.bank e
      refine ⟨ch.read p.bank.free.2.2.1,?_,ch.read p.bank.used.1,
        ch.above (Nat.le_refl _) p.bank.used.1⟩
      rw [e,libSpill]
      exact memLoad_memStore_of_accessible _ _ rfl (by decide) _ w.mem w.low
  let a : X86.State σ := { s with external := libSpill s }
  have m : a.external = libSpill s := rfl
  have ch := saved_change p.bank m
  have high : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have code : ∀ i, i ≤ xs.length → ∀ t : X86.State σ, t.external = writePrefix s xs i →
      CodeIn moveCode.code t := by
    intro i le t e
    have d := prefixChange room m e le
    have both := (ch.expand (show (gpr s 7).toNat ≤ floor by omega) (Nat.le_refl _)).then
      (d.expand (Nat.le_refl _) (by omega))
    exact ServiceElf.slice_code (p.next both cut) moveFound
  refine ⟨lib,code,?_,code _ (Nat.le_refl _),?_,lib.target⟩
  · intro i lt t e
    exact (prefixChange room m e (Nat.le_of_lt lt)).write (ch.write (room.bytes i lt))
  · intro t e
    have d := prefixChange room m e (Nat.le_refl _)
    obtain ⟨w,v,r,q⟩ := lib.slot a m
    have push : (pushAddr s).toNat = (stackPtr s).toNat-8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)
    exact ⟨d.read w,(d.above (by omega) w).trans v,d.read r,(d.above (by omega) r).trans q⟩

private theorem overlap (p : Fr s 0x3f (n+1) (pcAt ret :: vs))
    (room : WritableRange s (gpr s 7) xs.length) (src : ByteSource s (gpr s 6) xs)
    (low : (gpr s 6).toNat + xs.length ≤ floor)
    (order : (gpr s 7).toNat < (gpr s 6).toNat) :
    CopyInput s xs := by
  let a : X86.State σ := { s with external := libSpill s }
  have m : a.external = libSpill s := rfl
  have input := src.move (saved_change p.bank m) low (by decide)
  intro i lt t e
  have d := prefixChange room m e (Nat.le_of_lt lt)
  have bound : floor ≤ 2^64 := by decide
  have addr : (bump (gpr s 6) i).toNat = (gpr s 6).toNat + i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  refine ⟨d.read (input.read i lt),memLoad_eq_of_memByte (by decide) ?_⟩
  intro j hj
  have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  rw [zero,show bump (gpr s 6) i + BitVec.ofNat 64 0 = bump (gpr s 6) i by simp,
    memByte,d.other _ (.inr (by omega)),input.data i lt]
  exact (show ∀ b : UInt8, b = storedByte b.toBitVec 0 by decide) _

theorem slide [StackModel σ] (p : Fr s 0x3f (n+1) (pcAt ret :: vs))
    (limit : (pcAt ret).toNat < memoryLimit σ)
    (room : WritableRange s (gpr s 7) xs.length)
    (cut : textEnd ≤ (gpr s 7).toNat)
    (src : ByteSource s (gpr s 6) xs)
    (low : (gpr s 6).toNat + xs.length ≤ floor)
    (order : (gpr s 7).toNat < (gpr s 6).toNat)
    (count : gpr s 2 = BitVec.ofNat 64 xs.length)
    (depth : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat)
    (dest : ∀ j, j < xs.length → CopyArea (bump (gpr s 7) j))
    (away : History.Machine.PrivatePC (pcAt ret) := by decide)
    (safe : SafeReturn (pcAt ret) := by decide) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr s).toNat s t ∧
      Returned moveCode s t (writePrefix s xs xs.length) (gpr s 7) ∧
      Resident t.external (gpr s 7) xs ∧
      ∃ a, Binary.Change s a ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
        Binary.Change a t (gpr s 7).toNat ((gpr s 7).toNat + xs.length) := by
  have bound : floor < 2^64 := by decide
  have above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat := by
    rw [pushAddr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change Launch.Machine.srcEnd ≤ (stackPtr s).toNat - 8
    omega
  have bottom : floor + 8 ≤ (stackPtr s).toNat := p.bank.free.1
  obtain ⟨t,path,stable,h⟩ := forward (top := (stackPtr s).toNat) above (by omega)
    (Nat.le_refl _) (by rw [p.bank.top]; exact away) dest (by omega)
    (p.site moveFound) (layout p limit room cut (by omega))
    order (overlap p room src low order) count (by omega) (by rw [p.bank.top]; exact safe)
  let a : X86.State σ := { s with external := libSpill s }
  have m : a.external = libSpill s := rfl
  have d := saved_change p.bank m
  have loc : (pushAddr s).toNat = (stackPtr s).toNat - 8 :=
    BitVec.toNat_sub_of_le (by
      have lower : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
      change 8 ≤ (stackPtr s).toNat
      omega)
  have exactSpill := Binary.store m (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  have one : Binary.Change s a ((stackPtr s).toNat-8) (stackPtr s).toNat := by
    apply exactSpill.expand
    · exact Nat.le_of_eq loc.symm
    · change (pushAddr s).toNat + 8 ≤ _
      have lower : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
      omega
  refine ⟨t,path,stable,h,?_,a,one,prefixChange room m h.mem (Nat.le_refl _)⟩
  intro i lt
  exact prefixData room m d (Nat.le_refl _) h.mem i lt lt

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Move.Sender
