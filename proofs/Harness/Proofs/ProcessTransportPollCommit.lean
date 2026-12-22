import Harness.Proofs.ProcessTransportPollCopy
import Harness.Proofs.ProcessTransportPollRetire
import Harness.Proofs.ProcessTransportPollWrites
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
open Global
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word} {q : Queue}

theorem ackStack (atQ : QueueAt s q) (cap : q.buf.length ≤ capacity)
    {hi : Nat} (ch : Binary.Change s t floor hi) : QueueAt t q :=
  atQ.keep cap ch (.inl (by decide)) (.inl (by decide))
    (.inl (Nat.le_trans (Nat.add_le_add_left cap _) (by decide)))

private theorem suffixSpace (a : GlobalAccess s) (atQ : QueueAt s q)
    (cap : q.buf.length ≤ capacity) (k : Nat) (fit : k ≤ q.buf.length) :
    WritableRange s sndbuf (q.buf.drop k).length ∧
      ByteSource s (bump sndbuf k) (q.buf.drop k) := by
  have len : (q.buf.drop k).length = q.buf.length - k := List.length_drop
  have bound : sndbuf.toNat + capacity ≤ 2^64 := by decide
  refine ⟨⟨by decide,by omega,?_⟩,⟨?_,atQ.drop k fit⟩⟩
  · intro i lt
    exact (a.sndbuf (i := i) (n := 1) (by omega)).2
  · intro i lt
    rw [← bump_add]
    exact (a.sndbuf (i := k+i) (n := 1) (by omega)).1

variable [zone : SiteScope]

structure AckCommitted (s t : X86.State σ) (n : Nat) (vs : List Word)
    (q : Queue) (ack : UInt32) : Prop where
  path : CertWalk s t
  frame : Fr t 0xf42 n vs
  sp : stackPtr t = stackPtr s
  live : ∀ j ∈ ([12,13,15] : List Reg), gpr t j = gpr s j
  value : dword t 3 = ack.toBitVec
  writes : AckWrites s t (stackPtr s).toNat ((stackPtr s).toNat-16)
  queue : QueueAt t (q.ack ack)

theorem ackCommit [StackModel σ] [Separate σ] (ack : UInt32)
    (p : Fr s 0xf16 (n+2) vs) (a : GlobalAccess s) (atQ : QueueAt s q)
    (cap : q.buf.length ≤ capacity) (live : q.flight ≤ q.buf.length)
    (arg : dword s 7 = ack.toBitVec) (count : (dword s 0).toNat = distance q.una ack)
    (accept : ¬ (distance q.una ack = 0 ∨ q.flight < distance q.una ack)) :
    ∃ t, AckCommitted s t (n+2) vs q ack := by
  let k := distance q.una ack
  have fits : k ≤ q.buf.length := Nat.le_trans (Nat.le_of_not_lt (not_or.mp accept).2) live
  have pos : 0 < k := Nat.pos_of_ne_zero (not_or.mp accept).1
  have high := p.bank.free.low
  have entry : At s 0xf16 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨b,pb,v,idx,dst,src,len,keep⟩ := ackArgs q k entry count fits (a.read (by decide)) atQ.len
  have spb : stackPtr b = stackPtr s := keep 4 (by decide)
  have fb : Fr b 0xf30 (n+2) vs := ⟨pb.mapped,p.wide,pb.ready,pb.ip,p.bank.same spb pb.mem⟩
  obtain ⟨room,input⟩ := suffixSpace a atQ cap k fits
  have same : Binary.Change s b 0 0 := .still pb.mem
  obtain ⟨c,hc⟩ := ackCopy fb dst src len pos
    (by rw [List.length_drop]; unfold capacity at cap; omega)
    (room.move same) (by exact ⟨fun i lt => same.read (input.read i lt),by rw [pb.mem]; exact input.data⟩)
  obtain ⟨m,stack,copy⟩ := hc.writes
  rw [spb] at stack
  have tight : Binary.Change s m ((stackPtr s).toNat-16) (stackPtr s).toNat :=
    (Binary.Change.still pb.mem).then stack
  have low : floor ≤ (stackPtr s).toNat-16 := by
    have next : floor+8 ≤ (stackPtr s - 8).toNat := p.bank.free.2.2.2.1
    rw [BitVec.toNat_sub_of_le (by
      change 8 ≤ (stackPtr s).toNat
      unfold floor at high
      omega)] at next
    change floor + 8 ≤ (stackPtr s).toNat - 8 at next
    omega
  have spill := tight.expand low (Nat.le_refl _)
  have q₀ := ackStack atQ cap spill
  have old := (loadAcross (x := snd_len) (bits := 64) copy (by decide) (.inl (by decide))).trans q₀.len
  have ac := (a.keep spill).keep copy
  have value : dword c 3 = ack.toBitVec := by
    unfold dword
    rw [hc.kept 3 (by decide)]
    exact v.trans arg
  have here : At c 0xf35 := ⟨hc.frame.mapped,hc.frame.ready,p.wide,hc.frame.rip⟩
  obtain ⟨d,t,pt,shrink,setUna⟩ := ackRetire q ack here old value
    ((hc.kept 14 (by decide)).trans idx) fits (ac.write (by decide)) (ac.rmw (by decide))
    (ac.write (by decide))
  have queue := q₀.ack cap ack accept copy hc.moved shrink.change
    (readBack shrink.toPutBlock (by decide) (by decide)) setUna.change (readBack setUna.toPutBlock (by decide) (by decide))
  have size : (q.buf.drop k).length ≤ 131072 := by
    rw [List.length_drop]; unfold capacity at cap; omega
  have writes : AckWrites s t (stackPtr s).toNat ((stackPtr s).toNat-16) :=
    (((AckWrites.stack tight low (Nat.le_refl _) high (Nat.le_refl _)).join
      (.ofChange copy high (by unfold AckRange; intros; omega))).join
      (.ofChange shrink.change high (by
        change ∀ x, 0x10002f2a0 ≤ x → x < 0x10002f2a8 → _
        unfold AckRange; intros; omega))).join
      (.ofChange setUna.change high (by
        change ∀ x, 0x10002f2c0 ≤ x → x < 0x10002f2c4 → _
        unfold AckRange; intros; omega))
  have regs := setUna.regs.trans shrink.regs
  have sp : stackPtr t = stackPtr s := (congrFun regs 4).trans (hc.sp.trans spb)
  refine ⟨t,pb.walk.join (hc.path.join ((CertWalk.one shrink.cert).join (CertWalk.one setUna.cert))),
    ⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.next sp writes.change (Nat.le_refl _)⟩,sp,?_,
    by unfold dword; rw [regs]; exact value,writes,queue⟩
  intro j ok
  have free : ∀ r ∈ ([12,13,15] : List Reg), r ∈ preserved ∧ r ∉ ([2,3,6,7,14] : List Reg) := by decide
  rw [regs,hc.kept j (free j ok).1,keep j (free j ok).2]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
