import Harness.Proofs.ProcessTransportArguments
import Harness.Proofs.ProcessTransportLength
import Harness.Proofs.ProcessTransportCertSave
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.Broker.ScratchSpace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}
    {h : Stamp} {bs : Bytes}

def sendSlots (s : X86.State σ) (vs : List Word) : List Word :=
  gpr s 3 :: gpr s 12 :: gpr s 13 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs

structure Prepared (s t : X86.State σ) (n : Nat) (vs : List Word) (h : Stamp) (bs : Bytes) :
    Prop where
  frame : Fr t 0x45c n []
  upper : Upper t (stackPtr s - 48) (sendSlots s vs)
  path : CertWalk s t
  sp : (stackPtr t).toNat + 88 = (stackPtr s).toNat
  bp : gpr t 5 = stackPtr s - 8
  len : gpr t 1 = BitVec.ofNat 64 bs.length
  option : gpr t 3 = (h.flags.toBitVec.setWidth 32 &&& 2#32).setWidth 64
  size : gpr t 12 = BitVec.ofNat 64 (h.size bs)
  flags : gpr t 13 = (h.flags.toBitVec.setWidth 32).setWidth 64
  seq : memLoad t.external (localAt (stackPtr s - 8) 52) 32 = BitVec.ofNat 32 h.seq
  payload : memLoad t.external (localAt (stackPtr s - 8) 72) 64 = gpr s 2
  opt : memLoad t.external (localAt (stackPtr s - 8) 64) 64 = twice (gpr t 3)
  header : memLoad t.external (localAt (stackPtr s - 8) 80) 64 = twice (gpr t 3) + 20
  count : memLoad t.external (localAt (stackPtr s - 8) 48) 64 = BitVec.ofNat 64 bs.length
  delta : Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat

theorem prepare [Separate σ] [StackModel σ] (p : Fr s 0x3f4 (n+11) vs)
    (args : SendArgs s h bs) (room : Locals s (stackPtr s - 8)) :
    ∃ t, Prepared s t n vs h bs := by
  obtain ⟨a,pa⟩ := certSendSaves (n := n+5) p
  have fa : dword a 6 = h.flags.toBitVec.setWidth 32 := by
    unfold dword
    rw [pa.keep 6 (by decide)]
    exact args.flags
  have la := (pa.keep 1 (by decide)).trans args.len
  obtain ⟨b,pb,opt,size,sp,kb⟩ := sendLength pa.here h bs fa la args.fits
  have ptr := (kb 5 (by decide)).trans pa.bp
  have db := pa.delta.then (.still pb.mem)
  obtain ⟨t,r⟩ := saveArguments pb.toAt ptr (room.move db)
  have sa := pa.sp
  have addr : (stackPtr s - 8).toNat + 8 = (stackPtr s).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 8 + 8 = _
    omega
  obtain ⟨x,free,dist⟩ := Lower.reserve (n := n) (i := 5) pa.frame.bank.free
  have xt : stackPtr t = x := by
    apply BitVec.eq_of_toNat_eq
    have eq : stackPtr t = stackPtr b := r.kept 4 (by decide)
    rw [eq,sp,BitVec.toNat_sub_of_le (by change 40 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 40 = _
    omega
  have saved : stackPtr s - 48 = stackPtr a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 48 = _
    omega
  have last := (Binary.Change.still pb.mem).then r.delta
  have ft : Fr t 0x45c n [] := ⟨r.next.mapped,p.wide,r.next.ready,r.next.ip,
    ⟨by rw [xt]; exact free.move last, trivial⟩⟩
  have len := (kb 1 (by decide)).trans la
  refine ⟨t,ft,?_,pa.cert.join (pb.walk.join r.path),by rw [xt]; omega,
    (r.kept 5 (by decide)).trans ptr,(r.kept 1 (by decide)).trans len,
    (r.kept 3 (by decide)).trans opt,(r.kept 12 (by decide)).trans size,?_,?_,?_,?_,?_,
    r.len.trans len,?_⟩
  · rw [saved]
    exact pa.frame.bank.used.move last (by omega)
  · rw [r.flags,dword,kb 6 (by decide)]
    exact congrArg (BitVec.setWidth 64) fa
  · rw [r.seq,dword,kb 7 (by decide),pa.keep 7 (by decide)]
    exact args.seq
  · rw [r.payload,kb 2 (by decide),pa.keep 2 (by decide)]
  · rw [r.opt,r.kept 3 (by decide)]
  · rw [r.header,r.kept 3 (by decide)]
  · rw [xt]
    exact (db.expand (by omega) (Nat.le_refl _)).then (r.delta.expand (by omega) (by omega))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
