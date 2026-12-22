import Harness.Proofs.ProcessTransportAppEntryConfig

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

open Secure.Setup (Iteration anchorOp anchorAt anchorPtr anchorSize)

variable {s : Slot.CPU} {first : Bool}

theorem anchorEnter (p : Setup.State s 0x1421) :
    ∃ t, Setup.State t 0x1434 ∧ Segment s t ∧ Iteration true t := by
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start p.here).edit (op := op1421 p.wide) 0x1424 12
    (mergeGPR 8 1 (gpr s 12)) (pinned1421 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1424 p.wide) 0x1426 0
    ((dword a 0 ^^^ dword a 0).setWidth 64) (pinned1424 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1426 p.wide) 0x142d 13 anchors
    (pinned1426 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op142d p.wide) 0x1434 15 rootsAddr
    (pinned142d p.wide) pc.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,gc,gb,ga]; rfl
  have q := p.advance (path pt) sp (by rw [gt,gc,gb,ga]; exact p.bx)
    (by rw [gt,gc,gb,ga]; rfl) (by rw [gt,gc,gb,ga]; rfl)
  refine ⟨t,q,.read pt sp,by rw [gt,gc,gb,BitVec.xor_self]; rfl,?_,
    by rw [gt,gc]; rfl,by rw [gt]; rfl⟩
  rw [octet,gt,gc,gb,ga]
  exact Refine.setWidth_mergeGPR (k := 8) (n := 8) 1 (gpr s 12) (by decide) (by decide)

theorem anchorArgs (p : Setup.State s 0x1434) (r : Iteration first s) :
    ∃ t, Setup.State t 0x1444 ∧ Segment s t ∧
      gpr t 7 = rootsAddr ∧ gpr t 6 = anchorPtr first ∧ gpr t 2 = anchorSize first ∧
      octet t 12 = octet s 12 ∧ gpr t 13 = anchors ∧ gpr t 15 = rootsAddr := by
  have data : TableWord s (anchorAt first) (anchorPtr first) := by
    cases first
    · exact p.access.second
    · exact p.access.first
  have size : TableWord s (anchorAt first + 8) (anchorSize first) := by
    cases first
    · exact p.access.secondSize
    · exact p.access.firstSize
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start p.here).edit (op := op1434 p.wide) 0x1438 0
    (gpr s 0 <<< 4) (pinned1434 p.wide) p.rip rfl rfl
  have ptr : gpr a 0 + (gpr a 13 <<< 0) + 0#64 = anchorAt first := by
    rw [ga,r.index]
    change ((if first then 0 else 1 : Word) <<< 4) + (gpr s 13 <<< 0) + 0#64 = _
    rw [r.tab]; cases first <;> rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1438 p.wide) 0x143c 6
    (memLoad a.external (gpr a 0 + (gpr a 13 <<< 0) + 0#64) 64) (pinned1438 p.wide)
    ⟨pa.ip,by change DataReadable a (gpr a 0 + (gpr a 13 <<< 0) + 0#64) 8
              rw [ptr]; exact data.1.of_external_eq pa.mem⟩ rfl rfl
  have addr : gpr b 0 + (gpr b 13 <<< 0) + 8 = anchorAt first + 8 := by
    rw [BitVec.add_zero] at ptr
    rw [gb]; exact congrArg (· + 8) ptr
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op143c p.wide) 0x1441 2
    (memLoad b.external (gpr b 0 + (gpr b 13 <<< 0) + 8) 64) (pinned143c p.wide)
    ⟨pb.ip,by change DataReadable b (gpr b 0 + (gpr b 13 <<< 0) + 8) 8
              rw [addr]; exact size.1.of_external_eq pb.mem⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op1441 p.wide) 0x1444 7
    (gpr c 15) (pinned1441 p.wide) pc.ip rfl rfl
  rw [pa.mem,ptr,data.2] at gb
  rw [pb.mem,addr,size.2] at gc
  have sp : gpr t 4 = gpr s 4 := by rw [gt,gc,gb,ga]; rfl
  have q := p.advance (path pt) sp (by rw [gt,gc,gb,ga]; exact p.bx)
    (by rw [gt,gc,gb,ga]; rfl) (by rw [gt,gc,gb,ga]; rfl)
  exact ⟨t,q,.read pt sp,by rw [gt,gc,gb,ga]; exact r.obj,
    by rw [gt,gc,gb]; rfl,by rw [gt,gc]; rfl,by rw [octet,gt,gc,gb,ga]; rfl,
    by rw [gt,gc,gb,ga]; exact r.tab,by rw [gt,gc,gb,ga]; exact r.obj⟩

theorem continueLoop (p : Setup.State s 0x1451) (flag : octet s 12 = if first then 1 else 0)
    (tab : gpr s 13 = anchors) (obj : gpr s 15 = rootsAddr) :
    ∃ t, Setup.State t (if first then 0x1434 else 0x1464) ∧ Segment s t ∧ Iteration false t := by
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start p.here).edit (op := op1451 p.wide) 0x1456 0 1
    (pinned1451 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1456 p.wide) 0x1458 3
    ((dword a 3 ^^^ dword a 3).setWidth 64) (pinned1456 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op1458 p.wide) 0x145c
    (pinned1458 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.editEffect (op := op145c p.wide) 0x1462 12 0
    (pinned145c p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1462 p.wide) 0x1434 0x1464 5
    (pinned1462 p.wide) pd.ip rfl rfl
  have f : cond d 5 = first := by
    have sd : CoreTransfer.status d = CoreTransfer.status c :=
      ed.agrees.agree .flags (by change _ ∉ [Component.reg 12,.rip]; decide) rfl
    have z : (CoreTransfer.status c).ZF = ((octet b 12 &&& 1) == 0) := ec.flags.2.2.2.1
    have low : octet b 12 = octet s 12 := by rw [octet,gb,ga]; rfl
    rw [CoreTransfer.cond,condHolds_5,sd,z,low,flag]
    cases first <;> rfl
  rw [f] at pt
  have sp : gpr t 4 = gpr s 4 := by rw [gt,gd,gc,gb,ga]; rfl
  have q := p.advance (path pt) sp (by rw [gt,gd,gc,gb,BitVec.xor_self]; rfl)
    (by rw [gt,gd,gc,gb,ga]; rfl) (by rw [gt,gd,gc,gb,ga]; rfl)
  exact ⟨t,q,.read pt sp (by cases first <;> decide),by rw [gt,gd,gc,gb,ga]; rfl,by rw [octet,gt,gd]; rfl,
    by rw [gt,gd,gc,gb,ga]; exact tab,by rw [gt,gd,gc,gb,ga]; exact obj⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
