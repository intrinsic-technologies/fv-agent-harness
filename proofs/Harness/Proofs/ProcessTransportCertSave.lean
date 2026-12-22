import Harness.Proofs.ProcessTransportSave
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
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

structure CertSaves (root t : X86.State σ) (i n depth : Nat) (vs : List Word) :
    Prop extends Saves root t i n depth vs where
  cert : CertWalk root t

variable [Separate σ] [StackModel σ]

theorem certSendSaves (p : Fr s 0x3f4 (n+6) vs) :
    ∃ t, CertSaves s t 0x401 n 48
      (gpr s 3 :: gpr s 12 :: gpr s 13 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0x3f4 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinned3f4 p.wide)).pushReg p.bank.room 0x3f5 5 1
    (op3f4 p.wide).step (op3f4 p.wide).writes rfl rfl rfl
  have ca := CertStep.ofStep entry (op3f4 p.wide) ⟨entry.ip,p.bank.room⟩
    (pinned3f4 p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0x3f5 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (CertPath.start atA).edit (op := op3f5 p.wide) 0x3f8 5 (gpr a 4)
    (pinned3f5 p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinned3f8 p.wide)).pushReg hb.frame.bank.room 0x3fa 15 2
    (op3f8 p.wide).step (op3f8 p.wide).writes rfl rfl rfl
  have cc := CertStep.ofStep hb.here (op3f8 p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinned3f8 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinned3fa p.wide)).pushReg hc.frame.bank.room 0x3fc 14 2
    (op3fa p.wide).step (op3fa p.wide).writes rfl rfl rfl
  have cd := CertStep.ofStep hc.here (op3fa p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinned3fa p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinned3fc p.wide)).pushReg hd.frame.bank.room 0x3fe 13 2
    (op3fc p.wide).step (op3fc p.wide).writes rfl rfl rfl
  have ce := CertStep.ofStep hd.here (op3fc p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩
    (pinned3fc p.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  have he := hd.more 13 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinned3fe p.wide)).pushReg he.frame.bank.room 0x400 12 2
    (op3fe p.wide).step (op3fe p.wide).writes rfl rfl rfl
  have cf := CertStep.ofStep he.here (op3fe p.wide) ⟨he.here.ip,he.frame.bank.room⟩
    (pinned3fe p.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  have hf := he.more 12 (by decide) ef
  obtain ⟨g,eg⟩ := (hf.here.site (pinned400 p.wide)).pushReg hf.frame.bank.room 0x401 3 1
    (op400 p.wide).step (op400 p.wide).writes rfl rfl rfl
  have cg := CertStep.ofStep hf.here (op400 p.wide) ⟨hf.here.ip,hf.frame.bank.room⟩
    (pinned400 p.wide) (by decide) (by rw [eg.rip]; decide) eg.step
  have hg := hf.more 3 (by decide) eg
  exact ⟨g,hg,
    (CertWalk.one ca).join (pb.walk.join ((CertWalk.one cc).join ((CertWalk.one cd).join ((CertWalk.one ce).join ((CertWalk.one cf).join ((CertWalk.one cg)))))))⟩

theorem certPushSaves (p : Fr s 0xceb (n+5) vs) :
    ∃ t, CertSaves s t 0xcf6 n 40
      (gpr s 3 :: gpr s 12 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0xceb := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinnedceb p.wide)).pushReg p.bank.room 0xcec 5 1
    (opceb p.wide).step (opceb p.wide).writes rfl rfl rfl
  have ca := CertStep.ofStep entry (opceb p.wide) ⟨entry.ip,p.bank.room⟩
    (pinnedceb p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0xcec := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (CertPath.start atA).edit (op := opcec p.wide) 0xcef 5 (gpr a 4)
    (pinnedcec p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinnedcef p.wide)).pushReg hb.frame.bank.room 0xcf1 15 2
    (opcef p.wide).step (opcef p.wide).writes rfl rfl rfl
  have cc := CertStep.ofStep hb.here (opcef p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinnedcef p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinnedcf1 p.wide)).pushReg hc.frame.bank.room 0xcf3 14 2
    (opcf1 p.wide).step (opcf1 p.wide).writes rfl rfl rfl
  have cd := CertStep.ofStep hc.here (opcf1 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinnedcf1 p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinnedcf3 p.wide)).pushReg hd.frame.bank.room 0xcf5 12 2
    (opcf3 p.wide).step (opcf3 p.wide).writes rfl rfl rfl
  have ce := CertStep.ofStep hd.here (opcf3 p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩
    (pinnedcf3 p.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  have he := hd.more 12 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinnedcf5 p.wide)).pushReg he.frame.bank.room 0xcf6 3 1
    (opcf5 p.wide).step (opcf5 p.wide).writes rfl rfl rfl
  have cf := CertStep.ofStep he.here (opcf5 p.wide) ⟨he.here.ip,he.frame.bank.room⟩
    (pinnedcf5 p.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  have hf := he.more 3 (by decide) ef
  exact ⟨f,hf,
    (CertWalk.one ca).join (pb.walk.join ((CertWalk.one cc).join ((CertWalk.one cd).join ((CertWalk.one ce).join ((CertWalk.one cf))))))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
