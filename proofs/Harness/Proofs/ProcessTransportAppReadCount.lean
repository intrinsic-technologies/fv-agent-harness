import Harness.Proofs.ProcessTransportAppReadFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s d e f : Slot.CPU} {env : Environment Slot.Mem}

structure Positive (root d e : Slot.CPU) (raw : Bytes) : Prop extends Inside root e 0x17e7 where
  good : countOK (dword d 0)
  count : gpr e 15 = (dword d 0).setWidth 64
  block : Resident e.external Secure.inBuf raw
  size : raw.length = (dword d 0).toNat
  verified : memLoad root.external verifiedAddr 8 = 1

theorem Request.count (h : Request root s 0x17c7) (back : Resumed s d (bank root)) :
    (∃ t, AppSend.Path d t 0x1812 ∧ Exit root t [] ∧ ¬ 0 < (dword d 0).toInt) ∨
    (∃ e raw, AppSend.Path d e 0x17e7 ∧ Positive root d e raw) := by
  have resumed := h.toInside.next back.point back.sp (back.kept 12 (by decide))
    (back.kept 13 (by decide)) back.delta back.flags
  rcases checkCount back.point.here ((back.kept 14 (by decide)).trans h.len) with
    ⟨t,ht,kt,bad⟩ | ⟨e,he,ke,good,count⟩
  · have stopped := resumed.moved ht (kt 4 (by decide)) (kt 12 (by decide)) (kt 13 (by decide))
    exact .inl ⟨t,ht,stopped.failed ((kt 3 (by decide)).trans
      ((back.kept 3 (by decide)).trans h.err)),fun pos => bad (back.valid pos)⟩
  obtain ⟨raw,block,size⟩ := back.block good
  have next := resumed.moved he (ke 4 (by decide)) (ke 12 (by decide)) (ke 13 (by decide))
  exact .inr ⟨e,raw,he,next,good,count,by rw [he.mem]; exact block,size,h.verified⟩

variable {raw : Bytes}

theorem Positive.length (h : Positive root d e raw) :
    0 < raw.length ∧ raw.length ≤ 16384 := by
  have pos := h.good.1
  have eq := h.size.trans (signedLength pos).symm
  exact ⟨by omega,h.size ▸ h.good.2⟩

theorem Positive.masked (h : Positive root d e raw)
    (pf : Point f 0x17ec 6 (bank root)) (timer : Stable env e f) :
    ∃ t, AppSend.Path f t 0x1812 ∧
      (∃ b, AppSend.Path f b 0x180f ∧ ServiceStep b t) ∧
      Exit root t (if timely f then raw else []) ∧
      dword t 3 = if timely f then dword d 0 else 0xffffffff := by
  obtain ⟨t,ht,edge,kt,answer⟩ := maskCount pf
  have last := (h.toInside.timer pf timer).moved ht
    (kt 4 (by decide)) (kt 12 (by decide)) (kt 13 (by decide))
  have result : dword t 3 = if timely f then dword d 0 else 0xffffffff := by
    rw [answer,dword,timer.kept 15 (by decide),h.count,lowDword]
  obtain ⟨pos,bound⟩ := h.length
  refine ⟨t,ht,edge,⟨last,?_,?_,?_,fun _ => h.verified⟩,result⟩
  · rw [result]
    split
    · have ne : raw ≠ [] := by intro eq; rw [eq] at pos; contradiction
      rw [ite_eq_right ne,h.size,← BitVec.toNat_inj,BitVec.toNat_setWidth_of_le (by decide),
        BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.good.2 (by decide))).symm
    · rfl
  · split <;> first | exact bound | decide
  · split
    · rw [ht.mem]
      exact timer.delta.resident h.block (by decide) (by change 0x10016067c + _ ≤ _; omega)
    · exact emptyBlock _

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
