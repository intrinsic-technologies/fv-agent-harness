import Harness.Proofs.ProcessTransportBufferGuestStr
import Harness.Proofs.ProcessTransportBufferGuestFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

open Decimal (Keeps num)

variable [DataModel σ] [StackModel σ] [Separate σ]

structure Nested (s t : X86.State σ) (ra d base used : Word) (xs : Bytes) : Prop where
  pos : At t 0x262
  walk : CertWalk s t
  safe : srcEnd + 56 ≤ (stackPtr s).toNat → ProtectedWalk s t
  kept : Keeps s t
  sp : (stackPtr t).toNat + 40 = (stackPtr s).toNat
  upper : Upper t (stackPtr s - 8) [gpr s 5,ra]
  patch : ∃ a b, Binary.Change s a ((stackPtr s).toNat-56) (stackPtr s).toNat ∧
    Binary.Change a b (used+base).toNat ((used+base).toNat+xs.length) ∧
    Binary.Change b t (d+8).toNat ((d+8).toNat+8)
  bytes : Resident t.external (used+base) xs
  len : memLoad t.external (d+8) 64 = used + BitVec.ofNat 64 xs.length

theorem nested (h : Saved s 0x204 7 [ra]) (a : Space s d base used cap (Http.decimal n))
    (p : Prepared s t ra n) (bound : n ≤ 4194304) :
    ∃ u, Nested s u ra d base used (Http.decimal n) := by
  obtain ⟨b,call⟩ := (savedAt p.frame).call p.frame.bank.room 0x190 0x262 0xffffff2e
    (pinned25d h.wide) rfl rfl (by decide)
  have callCert := CertStep.ofStep (savedAt p.frame) (op25d h.wide)
    ⟨p.frame.rip,p.frame.bank.room⟩ (pinned25d h.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨qb,db⟩ := pushFrameStep p.frame call.step call.ready call.rip
    call.keep call.sp call.slot call.mem
  have off : (stackPtr b).toNat + 8 = (stackPtr t).toNat := db.rsp
  have dist := p.sp
  have ch := Binary.store call.mem (Nat.le_trans p.frame.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at ch
  have cb : Binary.Change s b ((stackPtr s).toNat-56) (stackPtr s).toNat :=
    (p.delta.expand (by omega) (Nat.le_refl _)).then
      (ch.expand (by omega) (by change (stackPtr b).toNat + 8 ≤ _; omega))
  have width := (Decimal.width n bound).2
  have start := p.start
  have lo := a.lower
  obtain ⟨_,slot,below,_,_⟩ := a.ranges
  have args : Args b d base used cap (Http.decimal n) := by
    have ptr : gpr b 7 = d := (call.keep 7 (by decide)).trans (p.ptr.trans a.ptr)
    refine ⟨a.move cb ptr (by omega) (by omega),⟨?_,?_,?_⟩,?_⟩
    · rw [call.keep 6 (by decide)]
      exact p.data.higher ch (by change (stackPtr b).toNat + 8 ≤ _; omega)
        (by have := (stackPtr s).isLt; omega)
    · rw [call.keep 6 (by decide)]; omega
    · rw [call.keep 6 (by decide)]; omega
    · rw [call.keep 2 (by decide),p.count,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u,r,walk,protect⟩ := buf_put qb (Nat.lt_of_lt_of_le (by decide) h.wide) args (by decide)
  obtain ⟨c,e,spill,payload,len⟩ := r.patch
  have first : Binary.Change s c ((stackPtr s).toNat-56) (stackPtr s).toNat :=
    cb.then (spill.expand (by omega) (by omega))
  have low : 0x100300000 ≤ (stackPtr s).toNat := h.bank.free.low
  have small : (stackPtr s - 8).toNat + 8 = (stackPtr s).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat-8 + 8 = _; omega
  have slotB := p.slots.move ch (by change (stackPtr b).toNat + 8 ≤ _; omega)
  have slotC := slotB.move spill (by omega)
  have slotE := Mover.upperBelow payload slotC
    (by change (stackPtr s-8).toNat + 16 ≤ _; omega)
  have slotU := Mover.upperBelow len slotE
    (by change (stackPtr s-8).toNat + 16 ≤ _; omega)
  have low' : textEnd ≤ (stackPtr s).toNat - 56 := by change 0x100026d6b ≤ _; omega
  have map : Mapped image u := by
    have after := h.next first low'
    have m := (payload.expand (a := textEnd) (b := (used+base).toNat+(Http.decimal n).length)
      (by omega) (Nat.le_refl _)).mapped after
      (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
    exact (len.expand (a := textEnd) (b := (d+8).toNat+8) (by omega) (Nat.le_refl _)).mapped
      m (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
  refine ⟨u,⟨map,r.ready,h.wide,r.rip⟩,p.walk.join (.cons callCert walk),?_,?_,
    by rw [r.rsp,db.one]; exact dist,slotU,⟨c,e,first,payload,len⟩,r.bytes,r.len⟩
  · intro high
    have save := arrive callCert (ProtectedWrite.stack ch (by omega)) call.rip
    exact (p.safe high).join (save.join (protect (by omega) (by decide)))
  intro j hj ne
  rw [r.saved j hj,call.keep j (by simpa using untouchedSP hj),p.saved j hj ne]

omit [Separate σ] in
theorem leaveDecimal (h : Saved s 0x204 7 [ra]) (target : ra.toNat < memoryLimit σ)
    (r : Nested s t ra d base used xs) (safe : SafeReturn ra) :
    ∃ u, Appended s u ra d base used xs 56 ∧ CertWalk s u ∧
      (srcEnd + 56 ≤ (stackPtr s).toNat → Ordinary ra → ProtectedWalk s u) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start r.pos).edit (op := op262 h.wide) 0x266 4
    (gpr t 4 + 32) (pinned262 h.wide) r.pos.ip rfl rfl
  have sp : stackPtr a = stackPtr s - 8 := by
    have dist := r.sp
    have small := (stackPtr s).isLt
    change gpr a 4 = _
    rw [ga]
    change stackPtr t + 32 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega),
      BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : Word).toNat = 8 by rfl,show (32 : Word).toNat = 32 by rfl] <;> omega
  have qa : Saved a 0x266 0 [gpr s 5,ra] := by
    refine ⟨pa.mapped,h.wide,pa.ready,pa.ip,?_,?_⟩
    · rw [sp]
      exact h.bank.free.2.2.2.low
    · rw [sp]
      exact r.upper.move (.still (lo := 0) pa.mem) (Nat.zero_le _)
  obtain ⟨b,qb,pop⟩ := restore qa 0x267 5 1 (pinned266 h.wide)
    (op266 h.wide).step (op266 h.wide).writes rfl
  have popCert := CertStep.ofStep (savedAt qa) (op266 h.wide)
    ⟨qa.rip,qa.bank.used.1⟩ (pinned266 h.wide) (by decide) (by rw [qb.rip]; decide) pop.step
  obtain ⟨u,last⟩ := done qb target (pinned267 h.wide)
  have lastCert := CertStep.ofStep (savedAt qb) (op267 h.wide)
    ⟨⟨qb.rip,qb.bank.used.1⟩,by rw [qb.bank.top]; exact target⟩ (pinned267 h.wide)
    (by decide) (by rw [last.rip,qb.bank.top]; exact safe.edge _) last.step
  have mem := last.mem.trans (pop.mem.trans pa.mem)
  obtain ⟨c,e,ch,ce,len⟩ := r.patch
  have walk := r.walk.join (pa.walk.join (.cons popCert (.one lastCert)))
  refine ⟨u,?_,walk,fun high ordinary =>
    (r.safe high).join (pa.safe.join ((readOnly popCert pop.mem qb.rip).join
      (readOnly lastCert last.mem (last.rip.trans qb.bank.top) ordinary)))⟩
  refine ⟨walk.forget,
    last.ready,last.rip.trans qb.bank.top,?_,?_,⟨c,e,ch,ce,len.then (.still mem)⟩,
    by rw [mem]; exact r.bytes,by rw [mem]; exact r.len⟩
  · rw [last.rsp,pop.rsp,sp]
    change stackPtr s - 8 + 8 + 8 = _
    rw [BitVec.sub_add_cancel]
  · intro j hj
    have ne := untouchedSP hj
    rw [last.keep j (by simpa using ne)]
    by_cases bp : j = 5
    · subst j; exact pop.set
    rw [pop.keep j (by simpa using And.intro ne bp),ga,setReg,ite_eq_right ne,r.kept j hj bp]

theorem buf_udec (h : Saved s 0x204 7 [ra]) (target : ra.toNat < memoryLimit σ)
    (a : Space s d base used cap (Http.decimal n)) (value : gpr s 6 = BitVec.ofNat 64 n)
    (bound : n ≤ 4194304) (room : Decimal.Slots s) (safe : SafeReturn ra) :
    ∃ t, Appended s t ra d base used (Http.decimal n) 56 ∧ CertWalk s t ∧
      (srcEnd + 56 ≤ (stackPtr s).toNat → Ordinary ra → ProtectedWalk s t) := by
  obtain ⟨t,p⟩ := prepare h value bound room
  obtain ⟨u,r⟩ := nested h a p bound
  exact leaveDecimal h target r safe

omit [Bindings] in
theorem bufferGuest : BufferGuest := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h target args safe
    obtain ⟨t,a,w,_⟩ := buf_put h target args safe
    exact ⟨t,a,CleanProtectedWalk.forgetWalk w⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h target space str low safe
    obtain ⟨t,a,w,_⟩ := buf_str h target space str low safe
    exact ⟨t,a,CleanProtectedWalk.forgetWalk w⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h target space value bound room safe
    obtain ⟨t,a,w,_⟩ := buf_udec h target space value bound room safe
    exact ⟨t,a,CleanProtectedWalk.forgetWalk w⟩

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
