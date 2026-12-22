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

theorem doAuth (tls : Rules) (p : Setup.State s 0x147c) (cfg : gpr s 15 = configAddr)
    (version : memLoad s.external configAddr 64 = 0x30400000304) :
    Run tls s 0x1489 [.auth] (fun t => gpr t 15 = configAddr) := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op147c p.wide) 0x147f 7
    (gpr s 15) (pinned147c p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op147f p.wide) 0x1484 6
    0x2 (pinned147f p.wide) h0.ip rfl rfl
  have sp : gpr a1 4 = gpr s 4 := by rw [g1,g0]; rfl
  have q := p.advance (path h1) sp (by rw [g1,g0]; exact p.bx)
    (by rw [g1,g0]; rfl) (by rw [g1,g0]; rfl)
  have pre := Segment.read h1 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.auth.fn.pc) 0x1489 0x1d980
    (pinned1484 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a1 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .auth u := by
    intro access ch top
    refine ⟨?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g1,g0]; exact cfg
    · rw [c.keep 6 (by decide),g1,g0]; rfl
    · exact (loadBelow (x := configAddr) (n := 64) ch (Nat.le_trans (by decide) top) (Nat.le_of_lt (stackPtr u).isLt)).trans (by rw [h1.mem]; exact version)
  have edge := ServiceStep.ofStep q.here (op1484 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned1484 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .auth q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt kept
  exact ⟨t,.refl _,.inr ⟨pt,trivial,by change gpr t 15 = configAddr; rw [kept 15 (by decide),g1,g0]; exact cfg⟩⟩

theorem doChain (tls : Rules) (p : Setup.State s 0x1489) (cfg : gpr s 15 = configAddr) :
    Run tls s 0x149a [.chain] (fun t => gpr t 15 = configAddr) := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op1489 p.wide) 0x1490 6
    0x100160390 (pinned1489 p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op1490 p.wide) 0x1493 7
    (gpr a0 15) (pinned1490 p.wide) h0.ip rfl rfl
  obtain ⟨a2,h2,g2⟩ := h1.edit (op := op1493 p.wide) 0x1495 2
    ((dword a1 2 ^^^ dword a1 2).setWidth 64) (pinned1493 p.wide) h1.ip rfl rfl
  have sp : gpr a2 4 = gpr s 4 := by rw [g2,g1,g0]; rfl
  have q := p.advance (path h2) sp (by rw [g2,g1,g0]; exact p.bx)
    (by rw [g2,g1,g0]; rfl) (by rw [g2,g1,g0]; rfl)
  have pre := Segment.read h2 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.chain.fn.pc) 0x149a 0x1d99d
    (pinned1495 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a2 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .chain u := by
    intro access ch top
    refine ⟨?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact cfg
    · rw [c.keep 6 (by decide),g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 2 (by decide),g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
  have edge := ServiceStep.ofStep q.here (op1495 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned1495 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .chain q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt kept
  exact ⟨t,.refl _,.inr ⟨pt,trivial,by change gpr t 15 = configAddr; rw [kept 15 (by decide),g2,g1,g0]; exact cfg⟩⟩

theorem doRng (tls : Rules) (p : Setup.State s 0x149a) (cfg : gpr s 15 = configAddr) :
    Run tls s 0x14ab [.rng] (fun t => gpr t 15 = configAddr) := by
  obtain ⟨a0,h0,g0⟩ := (AppSend.Path.start p.here).edit (op := op149a p.wide) 0x14a1 6
    0x100001615 (pinned149a p.wide) p.rip rfl rfl
  obtain ⟨a1,h1,g1⟩ := h0.edit (op := op14a1 p.wide) 0x14a4 7
    (gpr a0 15) (pinned14a1 p.wide) h0.ip rfl rfl
  obtain ⟨a2,h2,g2⟩ := h1.edit (op := op14a4 p.wide) 0x14a6 2
    ((dword a1 2 ^^^ dword a1 2).setWidth 64) (pinned14a4 p.wide) h1.ip rfl rfl
  have sp : gpr a2 4 = gpr s 4 := by rw [g2,g1,g0]; rfl
  have q := p.advance (path h2) sp (by rw [g2,g1,g0]; exact p.bx)
    (by rw [g2,g1,g0]; rfl) (by rw [g2,g1,g0]; rfl)
  have pre := Segment.read h2 sp
  obtain ⟨u,c⟩ := q.here.call q.bank.room (SetupOp.rng.fn.pc) 0x14ab 0x1d968
    (pinned14a6 p.wide) rfl rfl (by decide)
  have args : StartAccess u → Binary.Change a2 u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → SetupOp.input .rng u := by
    intro access ch top
    refine ⟨?_,?_,?_⟩
    · rw [c.keep 7 (by decide),g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact cfg
    · rw [c.keep 6 (by decide),g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
    · rw [c.keep 2 (by decide),g2,g1,g0]; simp only [BitVec.xor_self] <;> first | rfl | exact rfl
  have edge := ServiceStep.ofStep q.here (op14a6 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned14a6 p.wide) c.step (pos := Nat.zero_lt_succ _) (flow := by rw [c.rip]; decide)
  apply Run.prepend _ pre
  apply invoke .rng q c edge args rfl (by decide) (by decide) (by decide) (by decide)
  intro t pt kept
  exact ⟨t,.refl _,.inr ⟨pt,trivial,by change gpr t 15 = configAddr; rw [kept 15 (by decide),g2,g1,g0]; exact cfg⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
