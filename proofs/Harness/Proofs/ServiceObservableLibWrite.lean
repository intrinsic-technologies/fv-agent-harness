import Harness.Proofs.ProcessTransportCopy
import Harness.Proofs.ProcessTransportCursorMemcpy
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ProcessTransportRecvFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
open ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (mbedCode transportOwned transportStateStart transportDataEnd)
open ToolsArgs (libSpill LibLayout WriteLayout CopyInput writePrefix)
open ServiceElf.Secure.Setup (prefixChange prefixData)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ}
    {i j n : Nat} {ra : Word} {vs : List Word} {bs : Bytes}

variable {c : Region}

theorem spillLayout (region : c.found ServiceElf.image) (p : Fr s i (n+1) (ra :: vs)) (limit : ra.toNat < memoryLimit σ) :
    LibLayout c s := by
  have room := p.bank.room
  have high : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  refine ⟨⟨?_,?_,by rw [p.bank.top]; exact limit⟩,room⟩
  · intro t e
    have low : Binary.floor ≤ (stackPtr s).toNat-8 := by omega
    exact ServiceElf.slice_code (p.next (copySpill p e) (Nat.le_trans (by decide) low))
      region
  · intro t e
    have ch := copySpill p e
    refine ⟨ch.read p.bank.free.2.2.1,?_,ch.read p.bank.used.1,ch.above (Nat.le_refl _) p.bank.used.1⟩
    rw [e,libSpill]
    exact memLoad_memStore_of_accessible _ _ rfl (by decide) _ room.mem room.low

omit [Separate σ] in
theorem outsideWord {x : Word} {lo hi : Nat}
    (ch : Binary.Change s t lo hi) (r : DataReadable s x 8)
    (apart : hi ≤ x.toNat ∨ x.toNat + 8 ≤ lo) :
    memLoad t.external x 64 = memLoad s.external x 64 := by
  rcases apart with before | after
  · exact ch.above before r
  have lim : x.toNat + 8 ≤ 2^64 := Nat.le_trans r.low MemoryLayout.limit_le
  apply memLoad_congr
  intro i hi
  have bound : i < 8 := hi
  unfold memByte
  rw [ch.other]
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

structure WriteRange (s : X86.State σ) (bs : Bytes) : Prop where
  writable : WritableRange s (gpr s 7) bs.length
  text : Launch.Machine.textEnd ≤ (gpr s 7).toNat
  apart : (gpr s 7).toNat + bs.length ≤ (stackPtr s).toNat-8 ∨
    (stackPtr s).toNat + 8 ≤ (gpr s 7).toNat

theorem writeLayout (region : c.found ServiceElf.image) (p : Fr s i (n+1) (ra :: vs))
    (limit : ra.toNat < memoryLimit σ) (range : WriteRange s bs) : WriteLayout c s bs := by
  obtain ⟨room,text,apart⟩ := range
  have l := spillLayout region p limit
  let a : X86.State σ := {s with external := libSpill s}
  have m : a.external = libSpill s := rfl
  have high : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have ch := copySpill p m
  have bound : Launch.Machine.textEnd ≤ (stackPtr s).toNat-8 :=
    Nat.le_trans (by decide : Launch.Machine.textEnd ≤ Binary.floor) (by omega)
  have code : ∀ k, k ≤ bs.length → ∀ t : X86.State σ, t.external = writePrefix s bs k →
      CodeIn c.code t := by
    intro k le t e
    have d := prefixChange room m e le
    have joined := (ch.expand (a := Launch.Machine.textEnd) (b := max (stackPtr s).toNat ((gpr s 7).toNat + k))
      bound (Nat.le_max_left _ _)).then (d.expand text (Nat.le_max_right _ _))
    exact ServiceElf.slice_code (p.next joined (Nat.le_refl _)) region
  refine ⟨l,code,?_,code _ (Nat.le_refl _),?_,l.target⟩
  · intro k lt t e
    exact (prefixChange room m e (Nat.le_of_lt lt)).write (ch.write (room.bytes k lt))
  · intro t e
    have d := prefixChange room m e (Nat.le_refl _)
    obtain ⟨w,v,r,q⟩ := l.slot a m
    have push : (pushAddr s).toNat = (stackPtr s).toNat-8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)
    exact ⟨d.read w,(outsideWord d w (by omega)).trans v,d.read r,(outsideWord d r (by omega)).trans q⟩

theorem copySource (p : Fr s i (n+1) (ra :: vs))
    (room : WritableRange s (gpr s 7) bs.length)
    (data : ByteSource s (gpr s 6) bs)
    (apart : ((gpr s 6).toNat + bs.length ≤ (stackPtr s).toNat-8 ∨
        (stackPtr s).toNat ≤ (gpr s 6).toNat) ∧
      ((gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bs.length ≤ (gpr s 6).toNat) ∧
      (gpr s 6).toNat + bs.length ≤ 2^64) :
    CopyInput s bs := by
  let a : X86.State σ := {s with external := libSpill s}
  have m : a.external = libSpill s := rfl
  have ch := copySpill p m
  have small := (stackPtr s).isLt
  · intro k lt t e
    have d := prefixChange room m e (Nat.le_of_lt lt)
    have x : ByteSource a (gpr s 6) bs := by
      rcases apart.1 with low | up
      · exact data.move ch low (by omega)
      · exact data.higher ch up apart.2.2
    have y : ByteSource t (gpr s 6) bs := by
      rcases apart.2.1 with low | up
      · exact x.move d low (Nat.le_of_lt (gpr s 7).isLt)
      · exact x.higher d (by omega) apart.2.2
    rw [List.getElem?_eq_getElem lt,Option.getD_some]
    refine ⟨y.read k lt,memLoad_eq_of_memByte (by decide) ?_⟩
    intro l hl
    have zero : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    rw [zero,show bump (gpr s 6) k + BitVec.ofNat 64 0 = bump (gpr s 6) k by simp,
      memByte,y.data k lt]
    exact (show ∀ b : UInt8, b = storedByte b.toBitVec 0 by decide) _

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
