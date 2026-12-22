import Harness.Proofs.ProcessTransportProtectedHeaders
import Harness.Proofs.ProcessTransportProtectedBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

theorem beforeCopy [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) (room : Launch.Machine.srcEnd + 104 ≤ (stackPtr s).toNat) :
    ∃ t, BeforeCopy s t (n+8) vs cfg h bs ∧ Track (stackPtr s).toNat s t := by
  obtain ⟨a,b,v,e,g,r,stampB,len,w,ab⟩ := startLink p access route stamp args room
  have high := v.frame.bank.free.low
  have base := v.base
  have space := frameLocals p access
  have la := space.move v.delta
  have bp := (e.kept 5 (by decide)).trans v.bp
  have lb : Locals b (gpr b 5) := by rw [bp]; exact la.move e.delta.toChange
  have size := (e.kept 12 (by decide)).trans v.size
  have seq := (la.stable e.delta.toChange (Nat.le_of_eq base) 52 32).trans v.seq
  have header := (la.stable e.delta.toChange (Nat.le_of_eq base) 80 64).trans v.header
  have option : gpr b 3 = synMask h.flags := (e.kept 3 (by decide)).trans v.option
  obtain ⟨t,u,bt⟩ := buildHeaders e.frame g lb r stampB e.data size args.fits e.buffer
    (by rw [bp]; exact seq) (by rw [bp,header,v.option]; rfl)
    ((e.kept 13 (by decide)).trans v.flags) option
  have fit := bodyBound args.fits
  have low : txf.toNat + 1514 ≤ Binary.floor := by decide
  have bound : (bodyPtr h).toNat ≤ (stackPtr a).toNat := by omega
  have change : Binary.Change a t txf.toNat (stackPtr a).toNat :=
    e.delta.toChange.then (u.delta.expand (by decide) bound)
  have full : Binary.Change s t txf.toNat (stackPtr s).toNat := by
    have := v.sp
    exact (v.delta.expand (by omega) (Nat.le_refl _)).then (change.expand (Nat.le_refl _) (by omega))
  have ptr := (u.kept 5 (by decide)).trans bp
  have sp := u.sp.trans e.sp
  have depth := v.sp
  have d : SendWrites b t (stackPtr s).toNat 152 := by
    have : txf.toNat + 1514 ≤ 0x100060118 := by decide
    have : 0x100060128 ≤ Binary.floor := by decide
    exact .region u.delta (by omega) (.inr ⟨by decide,by omega⟩)
  have path := ab.join (bt.bound (Nat.le_trans (by decide : 0x100060130 ≤ Binary.floor)
    (by omega)) (by rw [e.sp]; omega))
  refine ⟨t,?_,path⟩
  refine ⟨u.frame,CleanProtectedWalk.forgetWalk path.walk,?_,g.keep u.delta,
    r.keep u.delta (by decide),?_,by rw [sp]; exact depth,by rw [sp,ptr]; exact base,
    (u.kept 15 (by decide)).trans e.buffer,(u.kept 12 (by decide)).trans size,
    (u.kept 14 (by decide)).trans len,?_,?_,?_,u.addr,u.first,u.tcp,w.join d,full,?_⟩
  · apply v.upper.move change
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ (stackPtr s).toNat; omega)]
    change _ ≤ (stackPtr s).toNat - 48
    omega
  · rw [ptr]
    exact la.move change
  · rw [ptr,la.stable change (Nat.le_of_eq base) 48 64,v.count]
  · rw [ptr,la.stable change (Nat.le_of_eq base) 64 64,v.opt,v.option]
    exact (synFields h).2.2
  · rw [ptr,la.stable change (Nat.le_of_eq base) 72 64,v.payload]
  · have left : txf.toNat + 1514 ≤ rcvNext.toNat := by decide
    have right : rcvNext.toNat + 4 + 16 ≤ Binary.floor := by decide
    have small := (stackPtr a).isLt
    rw [Http.Cpu.loadAbove u.delta rcvNext 32 (by omega) (by decide),
      e.delta.loadGap rcvNext 32 (by decide) (by omega) (by omega)]
    exact Http.Cpu.loadBefore v.delta rcvNext 32 (by omega) (by omega)

theorem encode [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) (room : Launch.Machine.srcEnd + 104 ≤ (stackPtr s).toNat) :
    ∃ t, TxFrame s t 0x6d6 n vs (JobChannel.Network.TCP.packet cfg h bs) ∧
      Track (stackPtr s).toNat s t ∧ gpr t 3 = 0 ∧ SendWrites s t (stackPtr s).toNat 152 ∧
      Binary.Change s t txf.toNat (stackPtr s).toNat ∧
      memLoad t.external rcvNext 32 = memLoad s.external rcvNext 32 := by
  obtain ⟨a,v,wa⟩ := beforeCopy p access route stamp args room
  have input : bs ≠ [] → let x := memLoad a.external (localAt (gpr a 5) 72) 64
      ByteSource a x bs ∧ x.toNat + bs.length ≤ txf.toNat := by
    intro ne
    obtain ⟨data,before⟩ := args.payload ne
    rw [v.source]
    exact ⟨data.move v.packet before (by decide),before⟩
  obtain ⟨b,u,wb⟩ := buildPayload (n := n+6) v.frame v.access v.room v.route v.addr v.buf
    v.opts v.len v.base args.fits input (by have := v.sp; omega)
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
    wa.join ((wb.mono (by omega)).join
      (wt.bound (Nat.le_trans (by decide : 0x100060130 ≤ Binary.floor) (by omega))
        (by rw [u.sp]; omega))),zero,(v.writes.join db).join last,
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
