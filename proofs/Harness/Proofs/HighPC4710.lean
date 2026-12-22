import Harness.Proofs.HighPC4710Forms

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem save : High.Supports movStoreForm 0x47bc [0x48, 0x89, 0x45, 0xc8] := by
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc8)).addr s (offsetBy (pcAt 0x47bc) 4)) 8 := operand
  refine ⟨knownAt (pcAt 0x47bc), ⟨0x48, 0, .base 5 (.d8 0xc8), by decide, by decide,
    by decide, by decide, rfl, ⟨rfl, ?_⟩, fun _ hit => hit⟩, (FlagSet.empty _).project (by decide)⟩
  rw [ip]
  exact mem.perms.2

private theorem restore : High.Supports movLoadForm 0x4892 [0x48, 0x8b, 0x45, 0xc8] := by
  intro s _ ip operand
  letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
  have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc8)).addr s (offsetBy (pcAt 0x4892) 4)) 8 := operand
  refine ⟨knownAt (pcAt 0x4892), ⟨0x48, 0, .base 5 (.d8 0xc8), by decide, by decide,
    by decide, by decide, rfl, ⟨rfl, ?_⟩, fun _ hit => hit⟩, (FlagSet.empty _).project (by decide)⟩
  rw [ip]
  exact mem.perms.1

private theorem from4710 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4710 0x472c := by
  have s4710 := op4710.dispatch p f.alu (Cert.alu (.add_r64_r64 0x48 0xcf (by decide) (by decide)))
  have s4713 := op4713.dispatch p f.call (Cert.call 0xffffb9b0)
  have s4718 := op4718.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x48 0xc1 (by decide) (by decide)))
  have s471b := op471b.dispatch p f.move (Cert.move (.mov_r32_r32 0xda (by decide)))
  have s471d := op471d.dispatch p f.logic (Cert.logic (fun _ _ => .xor_r32_r32 0xc0 (by decide)))
  have s471f := op471f.dispatch p f.alu (Cert.alu (.cmp_r64_r64 0x48 0xd1 (by decide) (by decide)))
  have s4722 := op4722.dispatch p f.cond (Cert.conditional 6 (.set8 0xc0 (by decide) (by decide)))
  have s4725 := op4725.dispatch p f.alu
    (Cert.alu (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))
  have s4729 := op4729.dispatch p f.stack (Cert.pop (fun _ mem => .pop 0x5b (by decide) mem))
  have s472a := op472a.dispatch p f.stack (Cert.pop (fun _ mem => .pop 0x5d (by decide) mem))
  have s472b := op472b.dispatch p f.ret (Cert.ret (i := 0x472b))
  exact ((s4710.join s4713).join (s4718.join (s471b.join s471d))).join
    ((s471f.join (s4722.join s4725)).join (s4729.join (s472a.join s472b)))

private theorem from472c (f : Forms) (p : Horizon r k t) : SiteRange r t 0x472c 0x4749 := by
  have s472c := op472c.dispatch p f.stack (Cert.push (fun _ mem => .push 0x55 (by decide) mem))
  have s472d := op472d.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have s4730 := op4730.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x57 (by decide) (by decide) mem))
  have s4732 := op4732.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x56 (by decide) (by decide) mem))
  have s4734 := op4734.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x55 (by decide) (by decide) mem))
  have s4736 := op4736.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x54 (by decide) (by decide) mem))
  have s4738 := op4738.dispatch p f.stack (Cert.push (fun _ mem => .push 0x53 (by decide) mem))
  have s4739 := op4739.dispatch p f.alu
    (Cert.alu (.sub_r64_imm8 0x48 0xec 0x68 (by decide) (by decide) (by decide)))
  have s473d := op473d.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x48 0xd3 (by decide) (by decide)))
  have s4740 := op4740.dispatch p f.logic (Cert.logic (fun _ _ => .test_r32_r32 0xff (by decide)))
  have s4742 := op4742.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x40
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4744 := op4744.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x41 0xfc (by decide) (by decide)))
  have s4747 := op4747.dispatch p f.move (Cert.move (.mov_r32_r32 0xf8 (by decide)))
  exact ((s472c.join (s472d.join s4730)).join (s4732.join (s4734.join s4736))).join
    ((s4738.join (s4739.join s473d)).join ((s4740.join s4742).join (s4744.join s4747)))

private theorem from4749 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4749 0x477f := by
  have s4749 := op4749.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  have s474d := op474d.dispatch p f.move
    (Cert.move (.lea_r64 0x4c (by decide) 5 (.rip 0x8a2ffc) (by decide) (by decide) (by decide)))
  have s4754 := op4754.dispatch p f.logic
    (Cert.logic (fun _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))
  have s4757 := op4757.dispatch p f.read
    (Cert.read (.sib 13 (some 0) 2 (.d8 0x0)) (fun _ =>
      ⟨_, .cmp_m32_imm8_rex 0x41 (by decide) (.sib 13 (some 0) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2,
        FlagSet.cfZf rfl rfl⟩))
  have s475d := op475d.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 5 0x141
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4763 := op4763.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x49 0xf6 (by decide) (by decide)))
  have s4766 := op4766.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r64_r64 0x48 0xdb (by decide) (by decide)))
  have s4769 := op4769.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x28
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s476b := op476b.dispatch p f.alu
    (Cert.alu (.inc_r32_rex 0x41 0xc4 (by decide) (by decide) (by decide)))
  have s476e := op476e.dispatch p f.load
    (Cert.load (.r32Rex 0x41 (by decide) 1 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide)))
  have s4773 := op4773.dispatch p f.store
    (Cert.store (.mov_m32_imm32 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0xfff1fdff))
  have s477a := op477a.dispatch p f.alu
    (Cert.alu (.cmp_r32_r32_rex 0x41 0xcc (by decide) (by decide)))
  have s477d := op477d.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x23
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  exact ((s4749.join (s474d.join s4754)).join (s4757.join (s475d.join s4763))).join
    ((s4766.join (s4769.join s476b)).join ((s476e.join s4773).join (s477a.join s477d)))

private theorem from477f (f : Forms) (p : Horizon r k t) : SiteRange r t 0x477f 0x47b1 := by
  have s477f := op477f.dispatch p f.jump (Cert.jump (fun _ ip => .jmp32 0x120 (by rw [ip]; decide +kernel)))
  have s4784 := op4784.dispatch p f.logic
    (Cert.logic (fun _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))
  have s4787 := op4787.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r64_r64 0x48 0xdb (by decide) (by decide)))
  have s478a := op478a.dispatch p f.cond
    (Cert.conditional 4 (.set8Rex 0x41 0xc7 (by decide) (by decide)))
  have s478e := op478e.dispatch p f.jump (Cert.jump (fun _ ip => .jmp32 0x111 (by rw [ip]; decide +kernel)))
  have s4793 := op4793.dispatch p f.load
    (Cert.load (.r32Rex 0x41 (by decide) 1 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide)))
  have s4798 := op4798.dispatch p f.alu
    (Cert.alu (.inc_r32_rex 0x41 0xc4 (by decide) (by decide) (by decide)))
  have s479b := op479b.dispatch p f.store
    (Cert.store (.mov_m32_imm32 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide) 0xfffdfdff))
  have s47a2 := op47a2.dispatch p f.move
    (Cert.move (.mov_r32_imm32_rex 0x41 0xbf (by decide) (by decide) 0x1))
  have s47a8 := op47a8.dispatch p f.alu
    (Cert.alu (.cmp_r32_r32_rex 0x41 0xcc (by decide) (by decide)))
  have s47ab := op47ab.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 3 0xf3
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  exact ((s477f.join s4784).join (s4787.join (s478a.join s478e))).join
    ((s4793.join (s4798.join s479b)).join (s47a2.join (s47a8.join s47ab)))

private theorem from47b1 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x47b1 0x47e2 := by
  have s47b1 := op47b1.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.abs (some 0) 2 0x4) (by decide) (by decide) (by decide)))
  have s47b9 := op47b9.dispatch p f.alu (Cert.alu (.add_r64_r64 0x4c 0xe8 (by decide) (by decide)))
  have s47bc := op47bc.dispatch p f.wordStore save
  have s47c0 := op47c0.dispatch p f.logic (Cert.logic (fun _ _ => .xor_r32_r32 0xc0 (by decide)))
  have s47c2 := op47c2.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r64_r64 0x48 0xdb (by decide) (by decide)))
  have s47c5 := op47c5.dispatch p f.cond (Cert.conditional 4 (.set8 0xc0 (by decide) (by decide)))
  have s47c8 := op47c8.dispatch p f.store
    (Cert.store (.mov_m32_r32_low 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
  have s47cb := op47cb.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xe7 (by decide) (by decide)))
  have s47ce := op47ce.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 6 (.base 5 (.d32 0xffffff70)) (by decide) (by decide) (by decide)))
  have s47d5 := op47d5.dispatch p f.call (Cert.call 0xfffffc21)
  have s47da := op47da.dispatch p f.logic (Cert.logic (fun _ _ => .test_r32_r32 0xc0 (by decide)))
  have s47dc := op47dc.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 4 0xbf
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  exact ((s47b1.join (s47b9.join s47bc)).join (s47c0.join (s47c2.join s47c5))).join
    ((s47c8.join (s47cb.join s47ce)).join (s47d5.join (s47da.join s47dc)))

private theorem from47e2 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x47e2 0x481d := by
  have s47e2 := op47e2.dispatch p f.read
    (Cert.read (.base 5 (.d8 0xd4)) (fun _ =>
      ⟨_, .and_r32_m32 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide),
        FlagSet.cfZf rfl rfl⟩))
  have s47e5 := op47e5.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 5 0xb6
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s47eb := op47eb.dispatch p f.load
    (Cert.load (.r32Low 0 (.base 5 (.d8 0x94)) (by decide) (by decide) (by decide)))
  have s47ee := op47ee.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  have s47f2 := op47f2.dispatch p f.read
    (Cert.read (.sib 13 (some 0) 2 (.d8 0x0)) (fun _ =>
      ⟨_, .cmp_m32_imm8_rex 0x41 (by decide) (.sib 13 (some 0) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x3,
        FlagSet.cfZf rfl rfl⟩))
  have s47f8 := op47f8.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 5 0xa3
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s47fe := op47fe.dispatch p f.load
    (Cert.load (.r32Rex 0x41 (by decide) 7 (.sib 13 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)))
  have s4803 := op4803.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.rip 0x9e2f66) (by decide) (by decide) (by decide)))
  have s480a := op480a.dispatch p f.alu (Cert.alu (.add_r64_r64 0x48 0xc7 (by decide) (by decide)))
  have s480d := op480d.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x4c 0xf6 (by decide) (by decide)))
  have s4810 := op4810.dispatch p f.call (Cert.call 0xffffb8cb)
  have s4815 := op4815.dispatch p f.logic (Cert.logic (fun _ _ => .test_r32_r32 0xc0 (by decide)))
  have s4817 := op4817.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 5 0x84
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  exact ((s47e2.join (s47e5.join s47eb)).join (s47ee.join (s47f2.join s47f8))).join
    ((s47fe.join (s4803.join s480a)).join ((s480d.join s4810).join (s4815.join s4817)))

private theorem from481d (f : Forms) (p : Horizon r k t) : SiteRange r t 0x481d 0x4842 := by
  have s481d := op481d.dispatch p f.load
    (Cert.load (.r32Low 7 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide)))
  have s4820 := op4820.dispatch p f.move (Cert.move (.mov_r32_imm32 0xbe (by decide) 0x100000))
  have s4825 := op4825.dispatch p f.load
    (Cert.load (.r32Low 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
  have s4828 := op4828.dispatch p f.call (Cert.call 0xfffffeb1)
  have s482d := op482d.dispatch p f.logic (Cert.logic (fun _ _ => .test_r32_r32 0xc0 (by decide)))
  have s482f := op482f.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x70
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4831 := op4831.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r64_r64 0x48 0xdb (by decide) (by decide)))
  have s4834 := op4834.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x50
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4836 := op4836.dispatch p f.load
    (Cert.load (.r32Low 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide)))
  have s4839 := op4839.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)))
  have s483c := op483c.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x15
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s483e := op483e.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  exact ((s481d.join (s4820.join s4825)).join (s4828.join (s482d.join s482f))).join
    ((s4831.join (s4834.join s4836)).join (s4839.join (s483c.join s483e)))

private theorem from4842 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4842 0x4869 := by
  have s4842 := op4842.dispatch p f.read
    (Cert.read (.sib 13 (some 1) 2 (.d8 0x0)) (fun _ =>
      ⟨_, .cmp_m32_imm8_rex 0x41 (by decide) (.sib 13 (some 1) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2,
        FlagSet.cfZf rfl rfl⟩))
  have s4848 := op4848.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x57
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s484a := op484a.dispatch p f.alu (Cert.alu (.inc_r32 0xc0 (by decide) (by decide)))
  have s484c := op484c.dispatch p f.read
    (Cert.read (.sib 13 (some 1) 2 (.d8 0x4)) (fun _ =>
      ⟨_, .cmp_r32_m32_rex 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide),
        FlagSet.cfZf rfl rfl⟩))
  have s4851 := op4851.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x4e
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4853 := op4853.dispatch p f.load
    (Cert.load (.r32Low 0 (.base 5 (.d8 0xbc)) (by decide) (by decide) (by decide)))
  have s4856 := op4856.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide)))
  have s4859 := op4859.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x15
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s485b := op485b.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 1 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  have s485f := op485f.dispatch p f.read
    (Cert.read (.sib 13 (some 1) 2 (.d8 0x0)) (fun _ =>
      ⟨_, .cmp_m32_imm8_rex 0x41 (by decide) (.sib 13 (some 1) 2 (.d8 0x0)) (by decide) (by decide) (by decide) 0x2,
        FlagSet.cfZf rfl rfl⟩))
  have s4865 := op4865.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x3a
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4867 := op4867.dispatch p f.alu (Cert.alu (.inc_r32 0xc0 (by decide) (by decide)))
  exact ((s4842.join (s4848.join s484a)).join (s484c.join (s4851.join s4853))).join
    ((s4856.join (s4859.join s485b)).join (s485f.join (s4865.join s4867)))

private theorem from4869 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4869 0x4892 := by
  have s4869 := op4869.dispatch p f.read
    (Cert.read (.sib 13 (some 1) 2 (.d8 0x4)) (fun _ =>
      ⟨_, .cmp_r32_m32_rex 0x41 (by decide) 0 (.sib 13 (some 1) 2 (.d8 0x4)) (by decide) (by decide) (by decide),
        FlagSet.cfZf rfl rfl⟩))
  have s486e := op486e.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x31
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4870 := op4870.dispatch p f.load
    (Cert.load (.r32Low 1 (.base 5 (.d8 0xb4)) (by decide) (by decide) (by decide)))
  have s4873 := op4873.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x48 0xdf (by decide) (by decide)))
  have s4876 := op4876.dispatch p f.move (Cert.move (.mov_r32_imm32 0xbe (by decide) 0x7))
  have s487b := op487b.dispatch p f.logic (Cert.logic (fun _ _ => .xor_r32_r32 0xd2 (by decide)))
  have s487d := op487d.dispatch p f.call (Cert.call 0x34)
  have s4882 := op4882.dispatch p f.logic (Cert.logic (fun _ _ => .test_r32_r32 0xc0 (by decide)))
  have s4884 := op4884.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x1b
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4886 := op4886.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide)))
  have s4889 := op4889.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  have s488d := op488d.dispatch p f.load
    (Cert.load (.r32Rex 0x45 (by decide) 4 (.sib 13 (some 0) 2 (.d8 0x4)) (by decide) (by decide) (by decide)))
  exact ((s4869.join (s486e.join s4870)).join (s4873.join (s4876.join s487b))).join
    ((s487d.join (s4882.join s4884)).join (s4886.join (s4889.join s488d)))

private theorem from4892 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4892 0x48b6 := by
  have s4892 := op4892.dispatch p f.wordLoad restore
  have s4896 := op4896.dispatch p f.read
    (Cert.read (.base 0 .none) (fun _ =>
      ⟨_, .cmp_r32_m32_rex 0x44 (by decide) 4 (.base 0 .none) (by decide) (by decide) (by decide),
        FlagSet.cfZf rfl rfl⟩))
  have s4899 := op4899.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 2 0xffffff2c
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s489f := op489f.dispatch p f.jump (Cert.jump (fun _ ip => .jmp8 0x3 (by rw [ip]; decide +kernel)))
  have s48a1 := op48a1.dispatch p f.logic
    (Cert.logic (fun _ _ => .xor_r32_r32_rex 0x45 0xff (by decide) (by decide)))
  have s48a4 := op48a4.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xf8 (by decide) (by decide)))
  have s48a7 := op48a7.dispatch p f.alu
    (Cert.alu (.add_r64_imm8 0x48 0xc4 0x68 (by decide) (by decide) (by decide)))
  have s48ab := op48ab.dispatch p f.stack (Cert.pop (fun _ mem => .pop 0x5b (by decide) mem))
  have s48ac := op48ac.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5c (by decide) (by decide) mem))
  have s48ae := op48ae.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5d (by decide) (by decide) mem))
  have s48b0 := op48b0.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5e (by decide) (by decide) mem))
  have s48b2 := op48b2.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5f (by decide) (by decide) mem))
  have s48b4 := op48b4.dispatch p f.stack (Cert.pop (fun _ mem => .pop 0x5d (by decide) mem))
  have s48b5 := op48b5.dispatch p f.ret (Cert.ret (i := 0x48b5))
  exact ((s4892.join (s4896.join s4899)).join ((s489f.join s48a1).join (s48a4.join s48a7))).join
    ((s48ab.join (s48ac.join s48ae)).join ((s48b0.join s48b2).join (s48b4.join s48b5)))

private theorem from48b6 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x48b6 0x48dc := by
  have s48b6 := op48b6.dispatch p f.stack (Cert.push (fun _ mem => .push 0x55 (by decide) mem))
  have s48b7 := op48b7.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
  have s48ba := op48ba.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x57 (by decide) (by decide) mem))
  have s48bc := op48bc.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x56 (by decide) (by decide) mem))
  have s48be := op48be.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x55 (by decide) (by decide) mem))
  have s48c0 := op48c0.dispatch p f.stack
    (Cert.push (fun _ mem => .pushRex 0x41 0x54 (by decide) (by decide) mem))
  have s48c2 := op48c2.dispatch p f.stack (Cert.push (fun _ mem => .push 0x53 (by decide) mem))
  have s48c3 := op48c3.dispatch p f.stack (Cert.push (fun _ mem => .push 0x50 (by decide) mem))
  have s48c4 := op48c4.dispatch p f.logic
    (Cert.logic (fun _ _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)))
  have s48c7 := op48c7.dispatch p f.read
    (Cert.read (.base 7 .none) (fun _ =>
      ⟨_, .cmp_m32_imm8 (.base 7 .none) (by decide) (by decide) (by decide) 0x8,
        FlagSet.cfZf rfl rfl⟩))
  have s48ca := op48ca.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc32 4 0xaf
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s48d0 := op48d0.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x41 0xce (by decide) (by decide)))
  have s48d3 := op48d3.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x41 0xd7 (by decide) (by decide)))
  have s48d6 := op48d6.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x48 0xfb (by decide) (by decide)))
  have s48d9 := op48d9.dispatch p f.store
    (Cert.store (.mov_m32_r32_low 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)))
  exact ((s48b6.join (s48b7.join s48ba)).join ((s48bc.join s48be).join (s48c0.join s48c2))).join
    (((s48c3.join s48c4).join (s48c7.join s48ca)).join ((s48d0.join s48d3).join (s48d6.join s48d9)))

private theorem from48dc (f : Forms) (p : Horizon r k t) : SiteRange r t 0x48dc 0x490c := by
  have s48dc := op48dc.dispatch p f.move (Cert.move (.mov_r32_r32 0xc8 (by decide)))
  have s48de := op48de.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  have s48e2 := op48e2.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 1 (.rip 0x8a2e67) (by decide) (by decide) (by decide)))
  have s48e9 := op48e9.dispatch p f.load
    (Cert.load (.r32Low 7 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)))
  have s48ed := op48ed.dispatch p f.move
    (Cert.move (.lea_r64 0x4c (by decide) 5 (.rip 0x9e2e7c) (by decide) (by decide) (by decide)))
  have s48f4 := op48f4.dispatch p f.alu (Cert.alu (.add_r64_r64 0x4c 0xef (by decide) (by decide)))
  have s48f7 := op48f7.dispatch p f.call (Cert.call 0xffffb7cc)
  have s48fc := op48fc.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x49 0xc1 (by decide) (by decide)))
  have s48ff := op48ff.dispatch p f.logic
    (Cert.logic (fun _ _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)))
  have s4902 := op4902.dispatch p f.move (Cert.move (.mov_r32_imm32 0xb8 (by decide) 0x0))
  have s4907 := op4907.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)))
  have s490a := op490a.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x23
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  exact ((s48dc.join (s48de.join s48e2)).join (s48e9.join (s48ed.join s48f4))).join
    ((s48f7.join (s48fc.join s48ff)).join (s4902.join (s4907.join s490a)))

private theorem from490c (f : Forms) (p : Horizon r k t) : SiteRange r t 0x490c 0x4939 := by
  have s490c := op490c.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xf8 (by decide) (by decide)))
  have s490f := op490f.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 0 (.sib 0 (some 0) 2 .none) (by decide) (by decide) (by decide)))
  have s4913 := op4913.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 1 (.rip 0x8a2e36) (by decide) (by decide) (by decide)))
  have s491a := op491a.dispatch p f.load
    (Cert.load (.r32Low 0 (.sib 1 (some 0) 2 (.d8 0xc)) (by decide) (by decide) (by decide)))
  have s491e := op491e.dispatch p f.alu (Cert.alu (.add_r64_r64 0x49 0xc5 (by decide) (by decide)))
  have s4921 := op4921.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
  have s4924 := op4924.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x4d 0xcd (by decide) (by decide)))
  have s4927 := op4927.dispatch p f.call (Cert.call 0xffffb79c)
  have s492c := op492c.dispatch p f.move
    (Cert.move (.mov_r64_r64 0x4d 0xe9 (by decide) (by decide)))
  have s492f := op492f.dispatch p f.move
    (Cert.move (.lea_r32 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)))
  have s4932 := op4932.dispatch p f.logic
    (Cert.logic (fun _ _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)))
  have s4935 := op4935.dispatch p f.cond
    (Cert.conditional 4 (.cmov32Rex 0x41 0xcf (by decide) (by decide)))
  exact ((s490c.join (s490f.join s4913)).join (s491a.join (s491e.join s4921))).join
    ((s4924.join (s4927.join s492c)).join (s492f.join (s4932.join s4935)))

private theorem from4939 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4939 0x4961 := by
  have s4939 := op4939.dispatch p f.alu
    (Cert.alu (.add_r32_r32_rex 0x44 0xc9 (by decide) (by decide)))
  have s493c := op493c.dispatch p f.alu (Cert.alu (.add_r32_imm8 0xc1 0x5 (by decide) (by decide)))
  have s493f := op493f.dispatch p f.load
    (Cert.load (.r32Low 2 (.base 3 (.d8 0x4)) (by decide) (by decide) (by decide)))
  have s4942 := op4942.dispatch p f.move (Cert.move (.mov_r32_imm32 0xbe (by decide) 0x100000))
  have s4947 := op4947.dispatch p f.alu (Cert.alu (.sub_r32_r32 0xd6 (by decide)))
  have s4949 := op4949.dispatch p f.alu (Cert.alu (.cmp_r32_r32 0xf1 (by decide)))
  have s494b := op494b.dispatch p f.load
    (Cert.load (.r32Rex 0x44 (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide)))
  have s494f := op494f.dispatch p f.jump
    (Cert.jump (fun _ ip => .jcc8 7 0x2e
      (by intro bit hit; cases bit <;> revert hit <;> decide +kernel) (fun _ => by rw [ip]; decide +kernel)))
  have s4951 := op4951.dispatch p f.load
    (Cert.load (.r32Low 6 (.base 3 .none) (by decide) (by decide) (by decide)))
  have s4953 := op4953.dispatch p f.move
    (Cert.move (.lea_r32 7 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide)))
  have s4956 := op4956.dispatch p f.store
    (Cert.store (.mov_m32_r32_low 7 (.base 3 .none) (by decide) (by decide) (by decide)))
  have s4958 := op4958.dispatch p f.move
    (Cert.move (.lea_r64 0x48 (by decide) 6 (.sib 6 (some 6) 2 .none) (by decide) (by decide) (by decide)))
  have s495c := op495c.dispatch p f.store
    (Cert.store (.mov_m32_r32 0x44 (by decide) 0 (.sib 3 (some 6) 2 (.d8 0x8)) (by decide) (by decide) (by decide)))
  exact ((s4939.join (s493c.join s493f)).join (s4942.join (s4947.join s4949))).join
    ((s494b.join (s494f.join s4951)).join ((s4953.join s4956).join (s4958.join s495c)))

private theorem from4961 (f : Forms) (p : Horizon r k t) : SiteRange r t 0x4961 0x4991 := by
  have s4961 := op4961.dispatch p f.store
    (Cert.store (.mov_m32_r32 0x44 (by decide) 7 (.sib 3 (some 6) 2 (.d8 0xc)) (by decide) (by decide) (by decide)))
  have s4966 := op4966.dispatch p f.store
    (Cert.store (.mov_m32_r32 0x44 (by decide) 6 (.sib 3 (some 6) 2 (.d8 0x10)) (by decide) (by decide) (by decide)))
  have s496b := op496b.dispatch p f.store
    (Cert.store (.mov_m32_r32_low 0 (.sib 3 (some 6) 2 (.d8 0x14)) (by decide) (by decide) (by decide)))
  have s496f := op496f.dispatch p f.store
    (Cert.store (.mov_m32_r32 0x44 (by decide) 1 (.sib 3 (some 6) 2 (.d8 0x18)) (by decide) (by decide) (by decide)))
  have s4974 := op4974.dispatch p f.alu (Cert.alu (.add_r32_r32 0xd1 (by decide)))
  have s4976 := op4976.dispatch p f.store
    (Cert.store (.mov_m32_r32_low 1 (.base 3 (.d8 0x4)) (by decide) (by decide) (by decide)))
  have s4979 := op4979.dispatch p f.move
    (Cert.move (.mov_r32_imm32_rex 0x41 0xbc (by decide) (by decide) 0x1))
  have s497f := op497f.dispatch p f.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide)))
  have s4982 := op4982.dispatch p f.alu
    (Cert.alu (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)))
  have s4986 := op4986.dispatch p f.stack (Cert.pop (fun _ mem => .pop 0x5b (by decide) mem))
  have s4987 := op4987.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5c (by decide) (by decide) mem))
  have s4989 := op4989.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5d (by decide) (by decide) mem))
  have s498b := op498b.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5e (by decide) (by decide) mem))
  have s498d := op498d.dispatch p f.stack
    (Cert.pop (fun _ mem => .popRex 0x41 0x5f (by decide) (by decide) mem))
  have s498f := op498f.dispatch p f.stack (Cert.pop (fun _ mem => .pop 0x5d (by decide) mem))
  have s4990 := op4990.dispatch p f.ret (Cert.ret (i := 0x4990))
  exact (((s4961.join s4966).join (s496b.join s496f)).join ((s4974.join s4976).join (s4979.join s497f))).join
    (((s4982.join s4986).join (s4987.join s4989)).join ((s498b.join s498d).join (s498f.join s4990)))

theorem sitesOfForms (f : Forms) : Sites := by
  intro r k t p _
  have s4710 := from4710 f p
  have s472c := from472c f p
  have s4749 := from4749 f p
  have s477f := from477f f p
  have s47b1 := from47b1 f p
  have s47e2 := from47e2 f p
  have s481d := from481d f p
  have s4842 := from4842 f p
  have s4869 := from4869 f p
  have s4892 := from4892 f p
  have s48b6 := from48b6 f p
  have s48dc := from48dc f p
  have s490c := from490c f p
  have s4939 := from4939 f p
  have s4961 := from4961 f p
  exact ((s4710.join (s472c.join s4749)).join ((s477f.join s47b1).join (s47e2.join s481d))).join
    (((s4842.join s4869).join (s4892.join s48b6)).join ((s48dc.join s490c).join (s4939.join s4961)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710
