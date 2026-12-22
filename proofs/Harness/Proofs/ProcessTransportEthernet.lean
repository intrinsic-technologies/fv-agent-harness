import Harness.Proofs.ProcessTransportCertCopy
import Harness.Proofs.ProcessTransportMac
import Harness.Proofs.ProcessTransportPacketChange

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u : X86.State σ} {n : Nat} {vs : List Word} {hop mac : Bytes}

structure Ethernet (s t : X86.State σ) (n : Nat) (vs : List Word) (d : Bytes) : Prop where
  path : CertWalk s t
  frame : Fr t 0x494 n vs
  sp : stackPtr t = stackPtr s
  length : gpr t 14 = gpr s 1 + (gpr s 3 <<< 1) + 54
  buffer : gpr t 15 = txf
  kept : ∀ r ∈ ([3,5,12,13] : List Reg), gpr t r = gpr s r
  data : Resident t.external txf d
  delta : PacketChange s t txf.toNat (txf.toNat+12) ((stackPtr s).toNat-16) (stackPtr s).toNat

theorem ethernet (p : Fr s 0x45c (n+2) vs) (room : WritableRange s txf 12)
    (next : ByteSource s (config+6) hop) (hn : hop.length = 6)
    (nic : ByteSource s config mac) (mn : mac.length = 6) :
    ∃ t, Ethernet s t (n+2) vs (hop ++ mac) := by
  have low := p.bank.free.low
  have fits : txf.toNat + 12 ≤ (stackPtr s).toNat - 16 := by
    have : txf.toNat + 12 + 16 ≤ Binary.floor := by decide
    omega
  obtain ⟨a,pa,len,buf,da,xa,na,ka⟩ := nextHopArgs ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x477 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨_,ca⟩ := pa.toAt.call qa.bank.room 0x1f 0x47c 0xfffffba3
    (pinned477 p.wide) rfl rfl (by decide)
  have ma : Binary.Change s a txf.toNat (stackPtr s).toNat := .still pa.mem
  have wa : WritableRange a (gpr a 7) hop.length := by
    rw [da,hn]
    exact (room.slice (i := 0) (j := 6) (by decide) (by decide)).move ma
  have ra : ByteSource a (gpr a 6) hop := by
    rw [xa]
    exact next.move ma (by rw [hn]; decide) (by decide)
  have stepa := CertStep.ofStep pa.toAt (op477 p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned477 p.wide) (by decide) (by rw [ca.rip]; decide) ca.step
  obtain ⟨b,cb⟩ := certCopyCall qa ca stepa (by decide) (by decide) wa ra (by rw [da]; decide)
    (by rw [xa,da,hn]; decide) (by rw [da,hn]; decide) (by rw [na,hn]; rfl)
  have eb := cb.change da (by rw [sa,hn]; omega)
  rw [sa,hn] at eb
  have db := cb.bytes
  rw [da] at db
  have sb := cb.sp.trans sa
  obtain ⟨c,pc,dc,xc,nc,kc⟩ := nicMacArgs
    ⟨cb.frame.mapped,cb.frame.ready,cb.frame.wide,cb.frame.rip⟩
  have sc : stackPtr c = stackPtr b := kc 4 (by decide)
  have qc : Fr c 0x48f (n+2) vs :=
    ⟨pc.mapped,p.wide,pc.ready,pc.ip,cb.frame.bank.same sc pc.mem⟩
  obtain ⟨_,cc⟩ := pc.toAt.call qc.bank.room 0x1f 0x494 0xfffffb8b
    (pinned48f p.wide) rfl rfl (by decide)
  have mc := (ma.then eb.toChange).then (Binary.Change.still pc.mem)
  have wc : WritableRange c (gpr c 7) mac.length := by
    rw [dc,mn]
    exact (room.slice (i := 6) (j := 6) (by decide) (by decide)).move mc
  have rc : ByteSource c (gpr c 6) mac := by
    rw [xc]
    exact nic.move mc (by rw [mn]; decide) (by decide)
  have stepc := CertStep.ofStep pc.toAt (op48f p.wide) ⟨pc.ip,qc.bank.room⟩
    (pinned48f p.wide) (by decide) (by rw [cc.rip]; decide) cc.step
  obtain ⟨t,ct⟩ := certCopyCall qc cc stepc (by decide) (by decide) wc rc (by rw [dc]; decide)
    (by rw [xc,dc,mn]; decide) (by rw [dc,mn]; decide) (by rw [nc,mn]; rfl)
  have dt := ct.bytes
  rw [dc] at dt
  have plus : (txf+6).toNat = txf.toNat+6 := by decide
  have et := ct.change dc (by rw [sc,sb,mn,plus]; omega)
  rw [sc,sb,mn,plus] at et
  have rest (r : Reg) (hr : r ∈ preserved) : gpr t r = gpr a r := by
    have h : ∀ x ∈ preserved, x ∉ ([2,6,7] : List Reg) := by decide
    rw [ct.kept r hr,kc r (h r hr),cb.kept r hr]
  refine ⟨t,pa.walk.join (cb.cert.join (pc.walk.join ct.cert)),ct.frame,
    ct.sp.trans (sc.trans sb),(rest 14 (by decide)).trans len,(rest 15 (by decide)).trans buf,
    ?_,?_,?_⟩
  · intro r hr
    have h : ∀ x ∈ ([3,5,12,13] : List Reg), x ∈ preserved ∧ x ∉ ([2,6,7,14,15] : List Reg) :=
      by decide
    exact (rest r (h r hr).1).trans (ka r (h r hr).2)
  · have saved : Resident c.external txf hop := by rw [pc.mem]; exact db
    apply (et.toChange.resident saved (by rw [hn]; exact Nat.le_refl _) (by decide)).append
    rw [hn]
    exact dt
  · exact (PacketChange.still pa.mem).join ((eb.expand (Nat.le_refl _) (by omega)).join
      ((PacketChange.still pc.mem).join (et.expand (by omega) (by omega))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
