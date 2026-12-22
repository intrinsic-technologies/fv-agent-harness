import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollSave
import Harness.Proofs.ProcessTransportProtectedLibSpec
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ}
    {i j k n depth : Nat} {vs : List Word}

variable [Separate σ] [StackModel σ]

theorem protectedAckSaves (protect : StablePush) (p : Fr s 0xf0f (n+3) vs)
    (low : Launch.Machine.srcEnd + 24 ≤ (stackPtr s).toNat) :
    ∃ t, PollWalk (stackPtr s).toNat s t ∧ Saves s t 0xf16 n 24 (gpr s 3 :: gpr s 14 :: gpr s 5 :: vs) := by
  have entry : At s 0xf0f := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinnedf0f p.wide)).pushReg p.bank.room 0xf10 5 1
    (opf0f p.wide).step (opf0f p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0xf10 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (StablePath.start (top := 0) atA).edit (op := opf10 p.wide) 0xf13 5 (gpr a 4)
    (pinnedf10 p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinnedf13 p.wide)).pushReg hb.frame.bank.room 0xf15 14 2
    (opf13 p.wide).step (opf13 p.wide).writes rfl rfl rfl
  have hc := hb.more 14 (by decide) ec
  obtain ⟨t,et⟩ := (hc.here.site (pinnedf15 p.wide)).pushReg hc.frame.bank.room 0xf16 3 1
    (opf15 p.wide).step (opf15 p.wide).writes rfl rfl rfl
  have wa := CertStep.ofStep entry (opf0f p.wide) ⟨entry.ip,p.bank.room⟩ (pinnedf0f p.wide)
    (by decide) (by rw [ea.rip]; decide) ea.step
  have wc := CertStep.ofStep hb.here (opf13 p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩ (pinnedf13 p.wide)
    (by decide) (by rw [ec.rip]; decide) ec.step
  have wt := CertStep.ofStep hc.here (opf15 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩ (pinnedf15 p.wide)
    (by decide) (by rw [et.rip]; decide) et.step
  have wb := (PollWalk.push protect wa ea (by omega)).join (pb.pollAt _)
  have wc' := wb.join ((PollWalk.push protect wc ec (by have := hb.sp; omega)).mono (by have := hb.sp; omega))
  have wt' := wc'.join ((PollWalk.push protect wt et (by have := hc.sp; omega)).mono (by have := hc.sp; omega))
  exact ⟨t,wt',hc.more 3 (by decide) et⟩

theorem protectedPollSaves (protect : StablePush) (p : Fr s 0x75d (n+6) vs)
    (low : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t, PollWalk (stackPtr s).toNat s t ∧ Saves s t 0x76a n 48
      (gpr s 3 :: gpr s 12 :: gpr s 13 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0x75d := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinned75d p.wide)).pushReg p.bank.room 0x75e 5 1
    (op75d p.wide).step (op75d p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0x75e := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (StablePath.start (top := 0) atA).edit (op := op75e p.wide) 0x761 5 (gpr a 4)
    (pinned75e p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinned761 p.wide)).pushReg hb.frame.bank.room 0x763 15 2
    (op761 p.wide).step (op761 p.wide).writes rfl rfl rfl
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinned763 p.wide)).pushReg hc.frame.bank.room 0x765 14 2
    (op763 p.wide).step (op763 p.wide).writes rfl rfl rfl
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinned765 p.wide)).pushReg hd.frame.bank.room 0x767 13 2
    (op765 p.wide).step (op765 p.wide).writes rfl rfl rfl
  have he := hd.more 13 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinned767 p.wide)).pushReg he.frame.bank.room 0x769 12 2
    (op767 p.wide).step (op767 p.wide).writes rfl rfl rfl
  have hf := he.more 12 (by decide) ef
  obtain ⟨g,eg⟩ := (hf.here.site (pinned769 p.wide)).pushReg hf.frame.bank.room 0x76a 3 1
    (op769 p.wide).step (op769 p.wide).writes rfl rfl rfl
  have hg := hf.more 3 (by decide) eg
  have wa := CertStep.ofStep entry (op75d p.wide) ⟨entry.ip,p.bank.room⟩ (pinned75d p.wide)
    (by decide) (by rw [ea.rip]; decide) ea.step
  have wc := CertStep.ofStep hb.here (op761 p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩ (pinned761 p.wide)
    (by decide) (by rw [ec.rip]; decide) ec.step
  have wd := CertStep.ofStep hc.here (op763 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩ (pinned763 p.wide)
    (by decide) (by rw [ed.rip]; decide) ed.step
  have we := CertStep.ofStep hd.here (op765 p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩ (pinned765 p.wide)
    (by decide) (by rw [ee.rip]; decide) ee.step
  have wf := CertStep.ofStep he.here (op767 p.wide) ⟨he.here.ip,he.frame.bank.room⟩ (pinned767 p.wide)
    (by decide) (by rw [ef.rip]; decide) ef.step
  have wg := CertStep.ofStep hf.here (op769 p.wide) ⟨hf.here.ip,hf.frame.bank.room⟩ (pinned769 p.wide)
    (by decide) (by rw [eg.rip]; decide) eg.step
  have wb := (PollWalk.push protect wa ea (by omega)).join (pb.pollAt _)
  have wc' := wb.join ((PollWalk.push protect wc ec (by have := hb.sp; omega)).mono (by have := hb.sp; omega))
  have wd' := wc'.join ((PollWalk.push protect wd ed (by have := hc.sp; omega)).mono (by have := hc.sp; omega))
  have we' := wd'.join ((PollWalk.push protect we ee (by have := hd.sp; omega)).mono (by have := hd.sp; omega))
  have wf' := we'.join ((PollWalk.push protect wf ef (by have := he.sp; omega)).mono (by have := he.sp; omega))
  have wg' := wf'.join ((PollWalk.push protect wg eg (by have := hf.sp; omega)).mono (by have := hf.sp; omega))
  exact ⟨g,wg',hg⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
