import Harness.Proofs.Broker.InitRoom
import Harness.Proofs.ServiceSecureCopy
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open ToolsArgs (libSpill LibLayout WriteLayout CopyInput writePrefix)
open Secure.Setup (prefixChange prefixData)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t u : X86.State σ}
    {i j n : Nat} {ra : Word} {vs : List Word} {bs : Bytes}

theorem copySpill (p : Fr s i (n+1) vs) (m : t.external = libSpill s) :
    Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat := by
  have high : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have off : (8 : Word) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  have a : (pushAddr s).toNat = (stackPtr s).toNat-8 := BitVec.toNat_sub_of_le off
  unfold libSpill at m
  have ch := Binary.store m (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  exact ch.expand (by omega) (by change (pushAddr s).toNat+8 ≤ _; omega)

theorem copyLib (p : Fr s 0x1f (n+1) (ra :: vs)) (limit : ra.toNat < memoryLimit σ) :
    LibLayout Ulib.memcpyCode s := by
  have room := p.bank.room
  have high : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  refine ⟨⟨?_,?_,by rw [p.bank.top]; exact limit⟩,room⟩
  · intro t e
    have low : Binary.floor ≤ (stackPtr s).toNat-8 := by omega
    exact ServiceElf.slice_code (p.next (copySpill p e) (Nat.le_trans (by decide) low))
      Ulib.memcpyFound
  · intro t e
    have ch := copySpill p e
    refine ⟨ch.read p.bank.free.2.2.1,?_,ch.read p.bank.used.1,ch.above (Nat.le_refl _) p.bank.used.1⟩
    rw [e,libSpill]
    exact memLoad_memStore_of_accessible _ _ rfl (by decide) _ room.mem room.low

theorem copyLayout (p : Fr s 0x1f (n+1) (ra :: vs)) (limit : ra.toNat < memoryLimit σ)
    (room : WritableRange s (gpr s 7) bs.length)
    (data : ByteSource s (gpr s 6) bs)
    (text : Launch.Machine.textEnd ≤ (gpr s 7).toNat)
    (apart : ((gpr s 6).toNat + bs.length ≤ (stackPtr s).toNat-8 ∨
        (stackPtr s).toNat ≤ (gpr s 6).toNat) ∧
      ((gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bs.length ≤ (gpr s 6).toNat) ∧
      (gpr s 6).toNat + bs.length ≤ 2^64)
    (bound : (gpr s 7).toNat + bs.length ≤ Binary.floor) :
    WriteLayout Ulib.memcpyCode s bs ∧ CopyInput s bs := by
  have l := copyLib p limit
  let a : X86.State σ := {s with external := libSpill s}
  have m : a.external = libSpill s := rfl
  have high : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have ch := copySpill p m
  have small := (stackPtr s).isLt
  have code : ∀ k, k ≤ bs.length → ∀ t : X86.State σ, t.external = writePrefix s bs k →
      CodeIn Ulib.memcpyCode.code t := by
    intro k le t e
    have d := prefixChange room m e le
    have joined := (ch.expand (a := (gpr s 7).toNat) (by omega) (Nat.le_refl _)).then
      (d.expand (Nat.le_refl _) (by omega))
    exact ServiceElf.slice_code (p.next joined text) Ulib.memcpyFound
  refine ⟨⟨l,code,?_,code _ (Nat.le_refl _),?_,l.target⟩,?_⟩
  · intro k lt t e
    exact (prefixChange room m e (Nat.le_of_lt lt)).write (ch.write (room.bytes k lt))
  · intro t e
    have d := prefixChange room m e (Nat.le_refl _)
    obtain ⟨w,v,r,q⟩ := l.slot a m
    have push : (pushAddr s).toNat = (stackPtr s).toNat-8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)
    exact ⟨d.read w,(d.above (by omega) w).trans v,d.read r,(d.above (by omega) r).trans q⟩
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

structure Copied (s t : X86.State σ) (j n : Nat) (vs : List Word) (bs : Bytes) : Prop where
  frame : Fr t j n vs
  path : Walk s t
  sp : stackPtr t = stackPtr s
  kept : ∀ r ∈ preserved, gpr t r = gpr s r
  value : gpr t 0 = gpr s 7
  bytes : Resident t.external (gpr s 7) bs
  delta : ∃ u : X86.State σ,
    Binary.Change s u ((stackPtr s).toNat-16) (stackPtr s).toNat ∧
    Binary.Change u t (gpr s 7).toNat ((gpr s 7).toNat+bs.length)

variable [StackModel σ]

theorem copyCallApart (p : Fr s i (n+2) vs) (call : Pushed s t 0x1f (pcAt j))
    (limit : (pcAt j).toNat < 0x100100000)
    (room : WritableRange s (gpr s 7) bs.length)
    (data : ByteSource s (gpr s 6) bs)
    (text : Launch.Machine.textEnd ≤ (gpr s 7).toNat)
    (apart : ((gpr s 6).toNat + bs.length ≤ (stackPtr s).toNat-16 ∨
        (stackPtr s).toNat ≤ (gpr s 6).toNat) ∧
      ((gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bs.length ≤ (gpr s 6).toNat) ∧
      (gpr s 6).toNat + bs.length ≤ 2^64)
    (bound : (gpr s 7).toNat+bs.length ≤ Binary.floor)
    (count : gpr s 2 = BitVec.ofNat 64 bs.length) :
    ∃ u, Copied s u j (n+2) vs bs := by
  obtain ⟨pt,dt,ct⟩ := Clock.pushedFrame p call
  have high : Binary.floor+8 ≤ (stackPtr t).toNat := pt.bank.free.1
  have dist : (stackPtr t).toNat+8 = (stackPtr s).toNat := dt.rsp
  have small := (stackPtr s).isLt
  have dst := call.keep 7 (by decide)
  have src := call.keep 6 (by decide)
  have w : WritableRange t (gpr t 7) bs.length := by rw [dst]; exact room.move ct
  have source : ByteSource t (gpr t 6) bs := by
    rw [src]
    rcases apart.1 with low | up
    · exact data.move ct (by omega) (by omega)
    · exact data.higher ct up apart.2.2
  obtain ⟨layout,input⟩ := copyLayout pt (Nat.lt_of_lt_of_le limit p.wide) w source
    (by rw [dst]; exact text) (by
      rw [dst,src]
      exact ⟨by have := apart.1; omega,apart.2⟩) (by rw [dst]; exact bound)
  obtain ⟨u,r⟩ := Ulib.memcpy_ret (pt.site Ulib.memcpyFound) layout input
    ((call.keep 2 (by decide)).trans count) (by unfold Binary.floor at bound; omega)
  let a : X86.State σ := {t with external := libSpill t}
  have m : a.external = libSpill t := rfl
  have spill := copySpill pt m
  have after := prefixChange w m r.mem (Nat.le_refl _)
  have written : Resident u.external (gpr t 7) bs :=
    fun k lt => prefixData w m spill (Nat.le_refl _) r.mem k lt lt
  rw [dst] at after written
  have pre := (ct.expand (a := (stackPtr s).toNat-16) (by omega) (Nat.le_refl _)).then
    (spill.expand (by omega) (by omega))
  have together := (pre.expand (a := (gpr s 7).toNat) (by omega) (Nat.le_refl _)).then
    (after.expand (Nat.le_refl _) (by omega))
  have sp := r.sp.trans dt.one
  refine ⟨u,⟨p.next together text,p.wide,r.ready,r.rip.trans pt.bank.top,
    p.bank.next sp together (Nat.le_refl _)⟩,dt.path.join r.path.path,
    sp,?_,r.value.trans dst,written,⟨a,pre,after⟩⟩
  intro reg ok
  have prop : ∀ j ∈ preserved, j ∉ ([4] : List Reg) := by decide
  exact (r.saved reg ok).trans (call.keep reg (prop reg ok))

theorem copyCall (p : Fr s i (n+2) vs) (call : Pushed s t 0x1f (pcAt j))
    (limit : (pcAt j).toNat < 0x100100000)
    (room : WritableRange s (gpr s 7) bs.length)
    (data : ByteSource s (gpr s 6) bs)
    (text : Launch.Machine.textEnd ≤ (gpr s 7).toNat)
    (before : (gpr s 6).toNat+bs.length ≤ (gpr s 7).toNat)
    (bound : (gpr s 7).toNat+bs.length ≤ Binary.floor)
    (count : gpr s 2 = BitVec.ofNat 64 bs.length) :
    ∃ u, Copied s u j (n+2) vs bs := by
  have hi : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have next : Binary.floor+8 ≤ (stackPtr s - 8).toNat := p.bank.free.2.2.2.1
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)] at next
  have := (gpr s 7).isLt
  exact copyCallApart p call limit room data text
    ⟨.inl (by change Binary.floor+8 ≤ (stackPtr s).toNat-8 at next; omega),.inl before,
     by omega⟩ bound count

end JobChannel.HTTPS.Agent.ServiceElf.Transport
