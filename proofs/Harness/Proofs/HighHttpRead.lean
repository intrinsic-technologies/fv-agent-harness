import Harness.Proofs.HighHttpLocal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open Secure (globalEnd Point dataStart)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {env : Origin} {i j n k : Nat}
    {xs ys : Bytes} {bs : List Bytes} {ans : Option Bytes} {b : Option UInt8}

private theorem readRoom {strict : Bool} (h : HighLines.Room strict s 5288)
    (dist : (stackPtr t).toNat + 8 = (stackPtr s).toNat) (d : Nat) (le : d ≤ 5280) :
    HighLines.Room strict t d := by
  cases strict with
  | false => trivial
  | true =>
    change globalEnd + 5288 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ 0x103ff0000 at h
    change globalEnd + d ≤ (stackPtr t).toNat ∧ (stackPtr t).toNat ≤ 0x103ff0000
    omega

structure LineRead (env : Origin) (s t : Slot.CPU) (j : Nat) (xs : Bytes)
    (k : Nat) (ans : Option Bytes) (rest : Bytes) (count : Nat) (bs : List Bytes) : Prop where
  step : Fragment env s t j bs
  delta : InputDelta s t afterLine (stackPtr s).toNat
  kept : Kept s t
  model : Matches getLine xs k bs ans rest count
  result : gpr t 0 = if ans.isSome then 1 else 0
  data : ∀ line, ans = some line → LineData t line rest count
  clean : ans.isSome → [] ∉ bs

theorem readLine (p : FrameAt s i)
    (push : Pushed s t 0x21ee (pcAt j)) (cert : CertStep s t)
    (r : ReadAhead s xs) (ct : metaCount s = k) (bound : k ≤ 65536) (reader : Ready env s)
    (limit : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (localPC : 0x1bda ≤ j ∧ j < 0x239d := by decide) :
    ∃ u ans rest count bs, LineRead env s u j xs k ans rest count bs := by
  obtain ⟨q,d,flags,dist⟩ := p.point.push push
  have before := inputDeltaTLS d flags
  have count : metaCount t = k := by
    rw [metaCount,before.load (by decide) (by decide)]; exact ct
  have ch := Binary.store push.mem (Nat.le_trans p.point.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at ch
  have same := SameTransport.above ch (Nat.le_trans (by decide) q.top)
  have path := HighLines.stackStep cert push.rip ch q.top
  have active := env.driver.ordinary (.fixed path) same reader.atSite
  obtain ⟨u,v,rest,last,bs,h,model,ok,visit⟩ :=
    env.driver.line active reader.clean q (readRoom reader.room dist 5280 (by decide))
      (Nat.lt_of_lt_of_le limit p.point.wide)
      safe ⟨j,rfl,localPC⟩ (p.space.move d.change) (before.ahead r) count bound
  have delta := (before.widen (by decide : inBuf.toNat ≤ afterLine) (Nat.le_refl _)).join
    (h.delta.widen (Nat.le_refl _) (by omega))
  have kept := thenKept (singleKept push.keep) h.kept
  have sp : stackPtr u = stackPtr s := by rw [h.sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  have here : At u j :=
    ⟨p.point.toFrame.next delta.change (by decide),h.ready,p.point.wide,h.rip⟩
  exact ⟨u,v,rest,last,bs,
    ⟨fun _ => visit,p.next here delta.change (Nat.le_refl _) sp (kept 5 (by decide)),sp,
      (delta.response (Nat.le_refl _)).widen (by omega),delta.rawWrites (by decide)⟩,
    delta,kept,model,h.result,h.data,ok⟩

structure ByteRead (env : Origin) (s t : Slot.CPU) (j : Nat)
    (xs : Bytes) (bs : List Bytes) (b : Option UInt8) (ys : Bytes) : Prop where
  step : Fragment env s t j bs
  slots : BodySlots s t
  kept : Kept s t
  model : OneByte xs bs b ys
  result : gpr t 0 = readWord b
  ahead : ∀ x, b = some x → ReadAhead t ys
  raw : ∀ {pre : Bytes}, Resident s.external rawPtr pre → pre.length ≤ bodyMax →
    Resident t.external rawPtr pre
  clean : b.isSome → [] ∉ bs

theorem readByte (p : FrameAt s i) (push : Pushed s t 0x2345 (pcAt j)) (cert : CertStep s t)
    (ahead : ReadAhead s xs) (reader : Ready env s)
    (limit : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (localPC : 0x1bda ≤ j ∧ j < 0x239d := by decide) :
    ∃ u bs b ys, ByteRead env s u j xs bs b ys := by
  obtain ⟨q,_,_,dist⟩ := p.point.push push
  have entry : Point t 0x2345 13 [pcAt j] :=
    ⟨⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free.fewer (by decide),q.bank.used.1,q.bank.top,trivial⟩,
      by have := q.high; omega,q.acc⟩
  have ch := Binary.store push.mem (Nat.le_trans p.point.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at ch
  have above := q.top
  have data := keepAhead ahead ch (Nat.le_trans (by decide) above) (Nat.le_of_lt (stackPtr t).isLt)
  have path := HighLines.stackStep cert push.rip ch above
  have active := env.driver.ordinary (.fixed path) (.above ch (Nat.le_trans (by decide) above))
    reader.atSite
  obtain ⟨u,c,rest,bs,z,model,ok,visit⟩ :=
    env.driver.byte active reader.clean entry (readRoom reader.room dist 5232 (by decide))
      (Nat.lt_of_lt_of_le limit p.point.wide)
      safe ⟨j,rfl,localPC⟩ (p.space.block.move ch) data
  have d := (InputDelta.stack (lo := metaPtr.toNat) ch above
    (show _ ≤ (stackPtr s).toNat by change (stackPtr t).toNat+8 ≤ _; omega)).join
    (z.delta.widen (Nat.le_refl _) (by omega))
  have here : At u j := ⟨p.point.toFrame.next d.change (by decide),z.ready,p.point.wide,z.rip⟩
  have kept := thenKept (singleKept push.keep) z.kept
  have bp := kept 5 (by decide)
  have sp : stackPtr u = stackPtr s := by rw [z.sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  have count : metaCount u = metaCount s := by
    unfold metaCount
    rw [d.load (Nat.le_refl _) (by decide)]
  exact ⟨u,bs,c,rest,⟨fun _ => visit,p.next here d.change (Nat.le_refl _) sp bp,sp,
    (d.response (by decide)).widen (by omega),d.rawWrites (by decide)⟩,
    ⟨(p.slot d.change (Nat.le_refl _) bp 88).2,(p.slot d.change (Nat.le_refl _) bp 64).1,
      (p.slot d.change (Nat.le_refl _) bp 68).1,count⟩,kept,model,z.result,z.ahead,
    fun old bound => d.resident old (by decide) (rawBound bound),ok⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
