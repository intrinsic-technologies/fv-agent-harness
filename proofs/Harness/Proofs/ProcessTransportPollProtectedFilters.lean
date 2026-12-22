import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollFilters
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem filters (p : At s 0x7b7) (access : GlobalAccess s) :
    ∃ t, (StablePath 0 s t 0x9aa ∨ StablePath 0 s t 0x825) ∧ Keep s t [1,2] := by
  have p0 := StablePath.start (top := 0) p
  obtain ⟨s1,p1,g1,_⟩ := p0.plain (op := op7b7 p.wide) 0x7bb
    (pinned7b7 p.wide) p0.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.branch (op := op7bb p.wide) 0x9aa 0x7c1 2
    (pinned7bb p.wide) p1.ip rfl rfl
  have k2 : Keep s s2 [1,2] := by
    intro r free
    rw [g2,g1]
  split at p2
  · exact ⟨s2,.inl p2,k2⟩
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op7c1 p.wide) 0x7c8 1 _
    (pinned7c1 p.wide) ⟨p2.ip,(access.same p2.mem).read (x := 0x10005f91c) (by decide)⟩ rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op7c8 p.wide) 0x7cc 1 _
    (pinned7c8 p.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op7cc p.wide) 0x7cf 1 _
    (pinned7cc p.wide) p4.ip rfl rfl
  obtain ⟨s6,p6,g6,_⟩ := p5.plain (op := op7cf p.wide) 0x7d5
    (pinned7cf p.wide) p5.ip rfl rfl
  obtain ⟨s7,p7,g7⟩ := p6.branch (op := op7d5 p.wide) 0x9aa 0x7db 5
    (pinned7d5 p.wide) p6.ip rfl rfl
  have k7 : Keep s s7 [1,2] := by
    intro r free
    have ne : r ≠ 1 ∧ r ≠ 2 := by simpa using free
    rw [g7,g6,g5,g4,g3]
    simp only [setReg,ne.1,ite_false]
    exact k2 r free
  split at p7
  · exact ⟨s7,.inl p7,k7⟩
  obtain ⟨s8,p8,g8⟩ := p7.edit (op := op7db p.wide) 0x7e2 1 _
    (pinned7db p.wide) ⟨p7.ip,(access.same p7.mem).read (x := 0x10005f91e) (by decide)⟩ rfl rfl
  obtain ⟨s9,p9,g9⟩ := p8.edit (op := op7e2 p.wide) 0x7e4 2 _
    (pinned7e2 p.wide) p8.ip rfl rfl
  obtain ⟨s10,p10,g10⟩ := p9.edit (op := op7e4 p.wide) 0x7e7 2 _
    (pinned7e4 p.wide) p9.ip rfl rfl
  obtain ⟨s11,p11,g11,_⟩ := p10.plain (op := op7e7 p.wide) 0x7ea
    (pinned7e7 p.wide) p10.ip rfl rfl
  obtain ⟨s12,p12,g12⟩ := p11.branch (op := op7ea p.wide) 0x9aa 0x7f0 5
    (pinned7ea p.wide) p11.ip rfl rfl
  have k12 : Keep s s12 [1,2] := by
    intro r free
    have ne : r ≠ 1 ∧ r ≠ 2 := by simpa using free
    rw [g12,g11,g10,g9,g8]
    simp only [setReg,ne.1,ne.2,ite_false]
    exact k7 r free
  split at p12
  · exact ⟨s12,.inl p12,k12⟩
  obtain ⟨s13,p13,g13,_⟩ := p12.plain (op := op7f0 p.wide) 0x7f7
    (pinned7f0 p.wide) ⟨p12.ip,(access.same p12.mem).read (x := 0x10005f927) (by decide)⟩ rfl rfl
  obtain ⟨s14,p14,g14⟩ := p13.branch (op := op7f7 p.wide) 0x9aa 0x7fd 5
    (pinned7f7 p.wide) p13.ip rfl rfl
  have k14 : Keep s s14 [1,2] := by
    intro r free
    rw [g14,g13]
    exact k12 r free
  split at p14
  · exact ⟨s14,.inl p14,k14⟩
  obtain ⟨s15,p15,g15⟩ := p14.edit (op := op7fd p.wide) 0x803 2 _
    (pinned7fd p.wide) ⟨p14.ip,(access.same p14.mem).read (x := 0x10005f92a) (by decide)⟩ rfl rfl
  obtain ⟨s16,p16,g16⟩ := p15.edit (op := op803 p.wide) 0x805 2 _
    (pinned803 p.wide) p15.ip rfl rfl
  obtain ⟨s17,p17,g17,_⟩ := p16.plain (op := op805 p.wide) 0x80b
    (pinned805 p.wide) ⟨p16.ip,(access.same p16.mem).read (x := 0x10002f290) (by decide)⟩ rfl rfl
  obtain ⟨s18,p18,g18⟩ := p17.branch (op := op80b p.wide) 0x9aa 0x811 5
    (pinned80b p.wide) p17.ip rfl rfl
  have k18 : Keep s s18 [1,2] := by
    intro r free
    have ne : r ≠ 1 ∧ r ≠ 2 := by simpa using free
    rw [g18,g17,g16,g15]
    simp only [setReg,ne.2,ite_false]
    exact k14 r free
  split at p18
  · exact ⟨s18,.inl p18,k18⟩
  obtain ⟨s19,p19,g19⟩ := p18.edit (op := op811 p.wide) 0x817 2 _
    (pinned811 p.wide) ⟨p18.ip,(access.same p18.mem).read (x := 0x10005f92e) (by decide)⟩ rfl rfl
  obtain ⟨s20,p20,g20⟩ := p19.edit (op := op817 p.wide) 0x819 2 _
    (pinned817 p.wide) p19.ip rfl rfl
  obtain ⟨s21,p21,g21,_⟩ := p20.plain (op := op819 p.wide) 0x81f
    (pinned819 p.wide) ⟨p20.ip,(access.same p20.mem).read (x := 0x10002f28c) (by decide)⟩ rfl rfl
  obtain ⟨s22,p22,g22⟩ := p21.branch (op := op81f p.wide) 0x9aa 0x825 5
    (pinned81f p.wide) p21.ip rfl rfl
  have k22 : Keep s s22 [1,2] := by
    intro r free
    have ne : r ≠ 1 ∧ r ≠ 2 := by simpa using free
    rw [g22,g21,g20,g19]
    simp only [setReg,ne.2,ite_false]
    exact k18 r free
  split at p22
  · exact ⟨s22,.inl p22,k22⟩
  exact ⟨s22,.inr p22,k22⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
