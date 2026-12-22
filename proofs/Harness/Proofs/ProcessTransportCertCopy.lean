import Harness.Proofs.ProcessTransportCopy
import Harness.Proofs.ProcessTransportCursorMemcpy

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

structure CertCopied (s t : X86.State σ) (j n : Nat) (vs : List Word) (bs : Bytes) :
    Prop extends Copied s t j n vs bs where
  cert : CertWalk s t

variable [StackModel σ]

theorem certCopyCallApart (p : Fr s i (n+2) vs) (call : Pushed s t 0x1f (pcAt j))
    (cert : CertStep s t) (safe : SafeReturn (pcAt j))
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
    ∃ u, CertCopied s u j (n+2) vs bs := by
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
  obtain ⟨u,r,path⟩ := certMemcpyRet (pt.site Ulib.memcpyFound) layout input
    ((call.keep 2 (by decide)).trans count) (by unfold Binary.floor at bound; omega)
    (by rw [pt.bank.top]; exact safe)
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
  refine ⟨u,?_,.cons cert path⟩
  refine ⟨⟨p.next together text,p.wide,r.ready,r.rip.trans pt.bank.top,
    p.bank.next sp together (Nat.le_refl _)⟩,(CertWalk.cons cert path).forget,
    sp,?_,r.value.trans dst,written,⟨a,pre,after⟩⟩
  intro reg ok
  have prop : ∀ j ∈ preserved, j ∉ ([4] : List Reg) := by decide
  exact (r.saved reg ok).trans (call.keep reg (prop reg ok))

theorem certCopyCall (p : Fr s i (n+2) vs) (call : Pushed s t 0x1f (pcAt j))
    (cert : CertStep s t) (safe : SafeReturn (pcAt j))
    (limit : (pcAt j).toNat < 0x100100000)
    (room : WritableRange s (gpr s 7) bs.length)
    (data : ByteSource s (gpr s 6) bs)
    (text : Launch.Machine.textEnd ≤ (gpr s 7).toNat)
    (before : (gpr s 6).toNat+bs.length ≤ (gpr s 7).toNat)
    (bound : (gpr s 7).toNat+bs.length ≤ Binary.floor)
    (count : gpr s 2 = BitVec.ofNat 64 bs.length) :
    ∃ u, CertCopied s u j (n+2) vs bs := by
  have hi : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  have next : Binary.floor+8 ≤ (stackPtr s - 8).toNat := p.bank.free.2.2.2.1
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)] at next
  have := (gpr s 7).isLt
  exact certCopyCallApart p call cert safe limit room data text
    ⟨.inl (by change Binary.floor+8 ≤ (stackPtr s).toNat-8 at next; omega),.inl before,
     by omega⟩ bound count

end JobChannel.HTTPS.Agent.ServiceElf.Transport
