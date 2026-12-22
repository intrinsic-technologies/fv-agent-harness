import Harness.Proofs.ProcessTransportRecvSafeRing

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame
variable {s t root : Slot.CPU} {n : Nat} {vs : List Word} {z : Socket} {p : Peer} {cfg : FilterConfig}

abbrev receiveTop (root : Slot.CPU) : Nat :=
  max (stackPtr root).toNat ((gpr root 7).toNat + (gpr root 6).toNat)

theorem safeDrain (p : At s 0xe8b) (head : DataWritable s 0x10002f2b0 8)
    (len : DataWritable s 0x10002f2a8 8) : ∃ t, Drained s t ∧ KeptWalk 0x100060130 (stackPtr s).toNat s t := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope8b p.wide) 0xe8d 1
    ((dword s 1 + dword s 3).setWidth 64) (pinnede8b p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := ope8d p.wide) 0xe90 1
    (((gpr a 1).setWidth 16).setWidth 64) (pinnede8d p.wide) pa.ip rfl rfl
  have low : gpr b 1 = ((dword s 1 + dword s 3).setWidth 16).setWidth 64 := by
    rw [gb,ga]
    simp [setReg]
  have first : Binary.Change s b 0x10002f2a8 0x10002f2b8 := .still pb.mem
  have wh := first.write head
  obtain ⟨c,pc,wc⟩ := packetStore pb.toAt (op := ope90 p.wide) 0xe97 0x10002f2b0 (gpr b 1)
    wh (by decide) (pinnede90 p.wide) ⟨pb.ip,wh⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := (DepthPath.start (top := 0) pc).edit (op := ope97 p.wide) 0xe9a 1 (gpr c 0)
    (pinnede97 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := ope9a p.wide) 0xe9d 1 (gpr d 1 - gpr d 3)
    (pinnede9a p.wide) pd.ip rfl rfl
  have next : gpr e 1 = gpr s 0 - gpr s 3 := by rw [ge,gd,wc.regs,gb,ga]; rfl
  have changed := (first.then (wc.change.expand (by decide) (by decide))).then
    (Binary.Change.still pe.mem)
  have wl := changed.write len
  obtain ⟨t,pt,wt⟩ := packetStore pe.toAt (op := ope9d p.wide) 0xea4 0x10002f2a8 (gpr e 1)
    wl (by decide) (pinnede9d p.wide) ⟨pe.ip,wl⟩ rfl rfl
  have firstStore : KeptWalk 0x100060130 (stackPtr b).toNat b c :=
    .store wc.cert (protectedNet wc.change) (protectedAddress pc.ip) wc.change (by decide)
  have lastStore : KeptWalk 0x100060130 (stackPtr e).toNat e t :=
    .store wt.cert (protectedNet wt.change) (protectedAddress pt.ip) wt.change (by decide)
  have safe := (KeptWalk.reads pb).follow
    (firstStore.follow ((KeptWalk.reads pe).follow lastStore pe.sp) (congrFun wc.regs 4)) pb.sp
  refine ⟨t,⟨safe.walk,pt,changed.then (wt.change.expand (by decide) (by decide)),?_,?_,?_,?_⟩,safe⟩
  · rw [loadAbove wt.change _ _ (by decide) (by decide),pe.mem,
      readBack wc.toPutBlock (by decide) (by decide),low]
  · exact (readBack wt.toPutBlock (by decide) (by decide)).trans next
  · rw [wt.regs,next]
  intro j free
  simp only [List.mem_singleton] at free
  rw [wt.regs,ge,gd,wc.regs,gb,ga]
  simp only [setReg,free,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
