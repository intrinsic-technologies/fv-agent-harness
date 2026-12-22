import Harness.Proofs.ProcessTransportHeaders
import Harness.Proofs.ProcessTransportLink

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP JobChannel.Network.Fixture Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a b : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

structure BeforeCopy (s t : X86.State σ) (n : Nat) (vs : List Word)
    (cfg : FilterConfig) (h : Stamp) (bs : Bytes) : Prop where
  frame : Fr t 0x61e n []
  path : CertWalk s t
  upper : Upper t (stackPtr s-48) (sendSlots s vs)
  access : GlobalAccess t
  route : SendRoute t cfg
  room : Locals t (gpr t 5)
  sp : (stackPtr t).toNat + 88 = (stackPtr s).toNat
  base : (stackPtr t).toNat + 80 = (gpr t 5).toNat
  buf : gpr t 15 = txf
  size : gpr t 12 = BitVec.ofNat 64 (h.size bs)
  full : gpr t 14 = BitVec.ofNat 64 (34+h.size bs)
  len : memLoad t.external (localAt (gpr t 5) 48) 64 = BitVec.ofNat 64 bs.length
  opts : memLoad t.external (localAt (gpr t 5) 64) 64 = BitVec.ofNat 64 h.options.length
  source : memLoad t.external (localAt (gpr t 5) 72) 64 = gpr s 2
  addr : AddressRegs t cfg
  first : Resident t.external txf (link cfg h (h.size bs))
  tcp : Resident t.external (txf+34) (emptyHeader cfg h)
  writes : SendWrites s t (stackPtr s).toNat 152
  packet : Binary.Change s t txf.toNat (stackPtr s).toNat
  receive : memLoad t.external rcvNext 32 = memLoad s.external rcvNext 32

theorem Prepared.base (v : Prepared s a n vs h bs) :
    (stackPtr a).toNat + 80 = (stackPtr s-8).toNat := by
  have := v.sp
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
  change _ = (stackPtr s).toNat - 8
  omega

theorem beforeCopy [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) :
    ∃ t, BeforeCopy s t (n+8) vs cfg h bs := by
  obtain ⟨a,b,v,e,g,r,stampB,len,w⟩ := startLink p access route stamp args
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
  obtain ⟨t,u⟩ := buildHeaders e.frame g lb r stampB e.data size args.fits e.buffer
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
  refine ⟨t,u.frame,v.path.join (e.path.join u.path),?_,g.keep u.delta,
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport
