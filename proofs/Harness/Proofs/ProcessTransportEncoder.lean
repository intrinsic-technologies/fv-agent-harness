import Harness.Proofs.ProcessTransportHead
import Harness.Proofs.ProcessTransportBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a : X86.State σ} {cfg : FilterConfig}
    {i n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes} {f : ByteArray}

structure TxFrame (s t : X86.State σ) (i n : Nat) (vs : List Word) (f : ByteArray) : Prop where
  frame : Fr t i (n+8) []
  upper : Upper t (stackPtr s-48) (sendSlots s vs)
  sp : (stackPtr t).toNat + 88 = (stackPtr s).toNat
  access : GlobalAccess t
  room : Locals t (gpr t 5)
  wire : WireReady t f

theorem TxFrame.here (q : TxFrame s t i n vs f) : At t i :=
  ⟨q.frame.mapped,q.frame.ready,q.frame.wide,q.frame.rip⟩

theorem TxFrame.depth (q : TxFrame s t i n vs f) :
    Binary.floor + 64 ≤ (stackPtr t).toNat := by
  obtain ⟨x,room,d⟩ := Lower.reserve (n := n) (i := 8) q.frame.bank.free
  have := room.low
  omega

theorem encode [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) :
    ∃ t, TxFrame s t 0x6d6 n vs (JobChannel.Network.TCP.packet cfg h bs) ∧
      CertWalk s t ∧ gpr t 3 = 0 ∧ SendWrites s t (stackPtr s).toNat 152 ∧
      Binary.Change s t txf.toNat (stackPtr s).toNat ∧
      memLoad t.external rcvNext 32 = memLoad s.external rcvNext 32 := by
  obtain ⟨a,v⟩ := beforeCopy p access route stamp args
  have input : bs ≠ [] → let x := memLoad a.external (localAt (gpr a 5) 72) 64
      ByteSource a x bs ∧ x.toNat + bs.length ≤ txf.toNat := by
    intro ne
    obtain ⟨data,before⟩ := args.payload ne
    rw [v.source]
    exact ⟨data.move v.packet before (by decide),before⟩
  obtain ⟨b,u⟩ := buildPayload (n := n+6) v.frame v.access v.room v.route v.addr v.buf
    v.opts v.len v.base args.fits input
  have first : Resident b.external txf (link cfg h (h.size bs)) := by
    apply u.delta.toChange.resident v.first _ (Nat.le_of_lt (bodyPtr h).isLt)
    rw [link_len,bodyPtr_eq]
    omega
  have gb := v.access.keep u.delta.toChange
  obtain ⟨t,pt,wt,zero,ready,kt,dt⟩ := tcpFinal u.atSum gb u.addr args.fits
    ((u.kept 15 (by decide)).trans v.buf) ((u.kept 12 (by decide)).trans v.size)
    u.length ((u.kept 14 (by decide)).trans v.full) first (u.segment v.tcp)
  have spa : stackPtr t = stackPtr a := (kt 4 (by decide)).trans u.sp
  have bp : gpr t 5 = gpr a 5 := (kt 5 (by decide)).trans (u.kept 5 (by decide))
  have height := v.frame.bank.free.low
  have sp := v.sp
  have upper : 0x100060128 ≤ (stackPtr a).toNat - 16 := by
    have : 0x100060128+16 ≤ Binary.floor := by decide
    omega
  have off := bodyPtr_eq h
  have maxBody := bodyBound args.fits
  have low : 0x10002e078 ≤ txf.toNat := by decide
  have high : txf.toNat + 1514 ≤ 0x100060118 := by decide
  have db : SendWrites a b (stackPtr s).toNat 152 :=
    .packet u.delta (by omega) (by omega) (by omega) (by omega) upper
  have last : SendWrites b t (stackPtr s).toNat 152 :=
    .region dt (by omega) (.inr ⟨by decide,by decide⟩)
  have delta : Binary.Change a t txf.toNat (stackPtr a).toNat := by
    have : (txf+50).toNat + 2 ≤ Binary.floor := by decide
    exact (u.delta.toChange.expand (by omega) (Nat.le_refl _)).then
      (dt.expand (by decide) (by omega))
  have frame : Fr t 0x6d6 (n+8) [] :=
    ⟨pt.mapped,p.wide,pt.ready,pt.ip,v.frame.bank.next spa delta (Nat.le_refl _)⟩
  refine ⟨t,⟨frame,?_,by rw [spa]; exact sp,v.access.keep delta,?_,ready⟩,
    v.path.join (u.path.join wt),zero,(v.writes.join db).join last,
    v.packet.then (delta.expand (Nat.le_refl _) (by omega)),?_⟩
  · apply v.upper.move delta
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
    change _ ≤ (stackPtr s).toNat - 48
    omega
  · rw [bp]
    exact v.room.move delta
  · have left : txf.toNat + 1514 ≤ rcvNext.toNat := by decide
    have right : rcvNext.toNat + 4 + 16 ≤ Binary.floor := by decide
    have small := (stackPtr a).isLt
    rw [Http.Cpu.loadAbove dt rcvNext 32 (by decide) (by decide),
      u.delta.loadGap rcvNext 32 (by omega) (by omega) (by omega)]
    exact v.receive

end JobChannel.HTTPS.Agent.ServiceElf.Transport
