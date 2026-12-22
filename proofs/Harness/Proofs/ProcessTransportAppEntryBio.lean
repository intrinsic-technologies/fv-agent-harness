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

theorem doProtocols (tls : Rules) (p : Setup.State s 0x14ab) (cfg : gpr s 15 = configAddr) :
    Run tls s 0x14c2 [.protocols] := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op14ab p.wide) 0x14b2 6
    0x10002e030 (pinned14ab p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op14b2 p.wide) 0x14b5 7
    (gpr a0 15) (pinned14b2 p.wide) h0.ip rfl rfl
  have sp : gpr a1 4 = gpr s 4 := by rw [g1,g0]; rfl
  have q := p.advance (path h1) sp (by rw [g1,g0]; exact p.bx)
    (by rw [g1,g0]; rfl) (by rw [g1,g0]; rfl)
  have pre := Segment.read h1 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.protocols.fn.pc) 0x14ba 0x1db2a
    (pinned14b5 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a1 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .protocols u := by
    intro access ch top
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g1,g0]; exact cfg
    · rw [c.keep 6 (by decide),g1,g0]; rfl
    · exact access.protocol
    · exact access.terminator
    · exact access.policy.source alpn_pin
  have edge := ServiceStep.ofStep q.here (op14b5 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned14b5 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .protocols q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start pt.here).plain (op := op14ba p.wide) 0x14bc
    (pinned14ba p.wide) pt.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op14bc p.wide) 0x1604 0x14c2 5
    (pinned14bc p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword t 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword t 0 &&& dword t 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  have same := gy.trans gx
  have sp' : stackPtr y = stackPtr t := congrFun same 4
  by_cases z : dword t 0 = 0
  · rw [z] at py
    exact ⟨y,.read py sp',.inr ⟨pt.same (path py) same,z,trivial⟩⟩
  · rw [beq_eq_false_iff_ne.mpr z] at py
    exact ⟨y,.read py sp',.inl (pt.same (path py) same)⟩

theorem doSetup (tls : Rules) (p : Setup.State s 0x14c2) :
    Run tls s 0x14dd [.setup] := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op14c2 p.wide) 0x14c9 7
    0x100160130 (pinned14c2 p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op14c9 p.wide) 0x14d0 6
    0x1001602c0 (pinned14c9 p.wide) h0.ip rfl rfl
  have sp : gpr a1 4 = gpr s 4 := by rw [g1,g0]; rfl
  have q := p.advance (path h1) sp (by rw [g1,g0]; exact p.bx)
    (by rw [g1,g0]; rfl) (by rw [g1,g0]; rfl)
  have pre := Segment.read h1 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.setup.fn.pc) 0x14d5 0x1d6e6
    (pinned14d0 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a1 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .setup u := by
    intro access ch top
    refine ⟨?_,?_⟩
    · rw [c.keep 7 (by decide),g1,g0]; rfl
    · rw [c.keep 6 (by decide),g1,g0]; rfl
  have edge := ServiceStep.ofStep q.here (op14d0 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned14d0 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .setup q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start pt.here).plain (op := op14d5 p.wide) 0x14d7
    (pinned14d5 p.wide) pt.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op14d7 p.wide) 0x1604 0x14dd 5
    (pinned14d7 p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword t 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword t 0 &&& dword t 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  have same := gy.trans gx
  have sp' : stackPtr y = stackPtr t := congrFun same 4
  by_cases z : dword t 0 = 0
  · rw [z] at py
    exact ⟨y,.read py sp',.inr ⟨pt.same (path py) same,z,trivial⟩⟩
  · rw [beq_eq_false_iff_ne.mpr z] at py
    exact ⟨y,.read py sp',.inl (pt.same (path py) same)⟩

theorem doHostname (tls : Rules) (p : Setup.State s 0x14dd) :
    Run tls s 0x14f8 [.hostname] := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op14dd p.wide) 0x14e4 7
    0x100160130 (pinned14dd p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op14e4 p.wide) 0x14eb 6
    0x100027156 (pinned14e4 p.wide) h0.ip rfl rfl
  have sp : gpr a1 4 = gpr s 4 := by rw [g1,g0]; rfl
  have q := p.advance (path h1) sp (by rw [g1,g0]; exact p.bx)
    (by rw [g1,g0]; rfl) (by rw [g1,g0]; rfl)
  have pre := Segment.read h1 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.hostname.fn.pc) 0x14f0 0x1da19
    (pinned14eb p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a1 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .hostname u := by
    intro access ch top
    refine ⟨?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g1,g0]; rfl
    · rw [c.keep 6 (by decide),g1,g0]; rfl
    · exact access.policy.source host_pin
  have edge := ServiceStep.ofStep q.here (op14eb p.wide) ⟨q.rip,q.bank.room⟩
    (pinned14eb p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .hostname q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start pt.here).plain (op := op14f0 p.wide) 0x14f2
    (pinned14f0 p.wide) pt.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op14f2 p.wide) 0x1604 0x14f8 5
    (pinned14f2 p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword t 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword t 0 &&& dword t 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  have same := gy.trans gx
  have sp' : stackPtr y = stackPtr t := congrFun same 4
  by_cases z : dword t 0 = 0
  · rw [z] at py
    exact ⟨y,.read py sp',.inr ⟨pt.same (path py) same,z,trivial⟩⟩
  · rw [beq_eq_false_iff_ne.mpr z] at py
    exact ⟨y,.read py sp',.inl (pt.same (path py) same)⟩

theorem doBio (tls : Rules) (p : Setup.State s 0x14f8) :
    Run tls s 0x1519 [.bio] := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op14f8 p.wide) 0x14ff 7
    0x100160130 (pinned14f8 p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op14ff p.wide) 0x1506 2
    0x100001630 (pinned14ff p.wide) h0.ip rfl rfl
  obtain ⟨a2,h2,g2⟩ := h1.edit (op := op1506 p.wide) 0x150d 1
    0x100001685 (pinned1506 p.wide) h1.ip rfl rfl
  obtain ⟨a3,h3,g3⟩ := h2.edit (op := op150d p.wide) 0x150f 3
    ((dword a2 3 ^^^ dword a2 3).setWidth 64) (pinned150d p.wide) h2.ip rfl rfl
  obtain ⟨a4,h4,g4⟩ := h3.edit (op := op150f p.wide) 0x1511 6
    ((dword a3 6 ^^^ dword a3 6).setWidth 64) (pinned150f p.wide) h3.ip rfl rfl
  obtain ⟨a5,h5,g5⟩ := h4.edit (op := op1511 p.wide) 0x1514 8
    ((dword a4 8 ^^^ dword a4 8).setWidth 64) (pinned1511 p.wide) h4.ip rfl rfl
  have sp : gpr a5 4 = gpr s 4 := by rw [g5,g4,g3,g2,g1,g0]; rfl
  have q := p.advance (path h5) sp (by rw [g5,g4,g3,g2,g1,g0,BitVec.xor_self]; rfl)
    (by rw [g5,g4,g3,g2,g1,g0]; rfl) (by rw [g5,g4,g3,g2,g1,g0]; rfl)
  have pre := Segment.read h5 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.bio.fn.pc) 0x1519 0x1d908
    (pinned1514 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a5 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .bio u := by
    intro access ch top
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g5,g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 6 (by decide),g5,g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 2 (by decide),g5,g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 1 (by decide),g5,g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 8 (by decide),g5,g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
  have edge := ServiceStep.ofStep q.here (op1514 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned1514 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .bio q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  exact ⟨t,.refl _,.inr ⟨pt,trivial,trivial⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
