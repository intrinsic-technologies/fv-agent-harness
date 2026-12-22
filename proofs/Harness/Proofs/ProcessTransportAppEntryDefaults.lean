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

theorem prepareArena (p : Setup.State s 0x13c3) :
    ∃ a u, Segment s a ∧ Setup.State a 0x13cf ∧
      Pushed a u SetupOp.arena.fn.pc (pcAt 0x13d4) ∧ ServiceStep a u ∧
      SetupOp.arena.input u := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op13c3 p.wide) 0x13ca 7
    0x100060130 (pinned13c3 p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op13ca p.wide) 0x13cf 6
    0x100000 (pinned13ca p.wide) h0.ip rfl rfl
  have sp : gpr a1 4 = gpr s 4 := by rw [g1,g0]; rfl
  have q := p.advance (path h1) sp (by rw [g1,g0]; exact p.bx)
    (by rw [g1,g0]; rfl) (by rw [g1,g0]; rfl)
  have pre := Segment.read h1 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.arena.fn.pc) 0x13d4 0xfba7
    (pinned13cf p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a1 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .arena u := by
    intro access ch top
    refine ⟨?_,?_⟩
    · rw [c.keep 7 (by decide),g1,g0]; rfl
    · rw [c.keep 6 (by decide),g1,g0]; rfl
  have edge := ServiceStep.ofStep q.here (op13cf p.wide) ⟨q.rip,q.bank.room⟩
    (pinned13cf p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  obtain ⟨entry,delta,_,_⟩ := q.toPoint.push c
  have bytes := Binary.store c.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at bytes
  exact ⟨a1,u,pre,q,c,edge,args (q.access.next delta.start) bytes entry.top⟩

theorem doArena (tls : Rules) (p : Setup.State s 0x13c3) :
    Run tls s 0x13d4 [.arena] := by
  obtain ⟨_,_,pre,q,c,edge,args⟩ := prepareArena p
  apply Run.prepend _ pre
  apply invoke .arena q c edge (fun _ _ _ => args) rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  exact ⟨t,.refl _,.inr ⟨pt,trivial,trivial⟩⟩

theorem doCrypto (tls : Rules) (p : Setup.State s 0x13f8) :
    Run tls s 0x1405 [.crypto] := by
  have q := p
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.crypto.fn.pc) 0x13fd 0x143a8
    (pinned13f8 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change s u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .crypto u := by
    intro access ch top
    trivial
  have edge := ServiceStep.ofStep q.here (op13f8 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned13f8 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply invoke .crypto q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start pt.here).plain (op := op13fd p.wide) 0x13ff
    (pinned13fd p.wide) pt.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op13ff p.wide) 0x1604 0x1405 5
    (pinned13ff p.wide) px.ip rfl rfl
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

theorem doDefaults (tls : Rules) (p : Setup.State s 0x1405) :
    Run tls s 0x1421 [.defaults] := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op1405 p.wide) 0x140c 7
    0x1001602c0 (pinned1405 p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op140c p.wide) 0x140e 3
    ((dword a0 3 ^^^ dword a0 3).setWidth 64) (pinned140c p.wide) h0.ip rfl rfl
  obtain ⟨a2,h2,g2⟩ := h1.edit (op := op140e p.wide) 0x1410 6
    ((dword a1 6 ^^^ dword a1 6).setWidth 64) (pinned140e p.wide) h1.ip rfl rfl
  obtain ⟨a3,h3,g3⟩ := h2.edit (op := op1410 p.wide) 0x1412 2
    ((dword a2 2 ^^^ dword a2 2).setWidth 64) (pinned1410 p.wide) h2.ip rfl rfl
  obtain ⟨a4,h4,g4⟩ := h3.edit (op := op1412 p.wide) 0x1414 1
    ((dword a3 1 ^^^ dword a3 1).setWidth 64) (pinned1412 p.wide) h3.ip rfl rfl
  have sp : gpr a4 4 = gpr s 4 := by rw [g4,g3,g2,g1,g0]; rfl
  have q := p.advance (path h4) sp (by rw [g4,g3,g2,g1,g0,BitVec.xor_self]; rfl)
    (by rw [g4,g3,g2,g1,g0]; rfl) (by rw [g4,g3,g2,g1,g0]; rfl)
  have pre := Segment.read h4 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.defaults.fn.pc) 0x1419 0x1de67
    (pinned1414 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a4 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .defaults u := by
    intro access ch top
    refine ⟨?_,?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 6 (by decide),g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 2 (by decide),g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 1 (by decide),g4,g3,g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
  have edge := ServiceStep.ofStep q.here (op1414 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned1414 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .defaults q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt _
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start pt.here).plain (op := op1419 p.wide) 0x141b
    (pinned1419 p.wide) pt.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op141b p.wide) 0x1604 0x1421 5
    (pinned141b p.wide) px.ip rfl rfl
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
