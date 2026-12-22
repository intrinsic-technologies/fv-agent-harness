import Harness.Proofs.HighPC18e5Rules

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem pc1a82 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1a82 0x1a83 :=
  interval (f := stackForm) p stack 0x1a82 0x1a83 [0x55]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.push 0x55 (by decide) mem.perms.2, rfl⟩))

private theorem pc1a83 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1a83 0x1a86 :=
  interval (f := RegMove.form) p moves 0x1a83 0x1a86 [0x48, 0x89, 0xe5]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩))

private theorem pc1a86 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1a86 0x1a88 :=
  interval (f := stackForm) p stack 0x1a86 0x1a88 [0x41, 0x57]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.pushRex 0x41 0x57 (by decide) (by decide) mem.perms.2, rfl⟩))

private theorem pc1a88 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1a88 0x1a8a :=
  interval (f := stackForm) p stack 0x1a88 0x1a8a [0x41, 0x56]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.pushRex 0x41 0x56 (by decide) (by decide) mem.perms.2, rfl⟩))

private theorem pc1a8a (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1a8a 0x1a8c :=
  interval (f := stackForm) p stack 0x1a8a 0x1a8c [0x41, 0x55]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.pushRex 0x41 0x55 (by decide) (by decide) mem.perms.2, rfl⟩))

private theorem pc1a8c (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1a8c 0x1a8e :=
  interval (f := stackForm) p stack 0x1a8c 0x1a8e [0x41, 0x54]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.pushRex 0x41 0x54 (by decide) (by decide) mem.perms.2, rfl⟩))

private theorem pc1a8e (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1a8e 0x1a8f :=
  interval (f := stackForm) p stack 0x1a8e 0x1a8f [0x53]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.push 0x53 (by decide) mem.perms.2, rfl⟩))

private theorem pc1a8f (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1a8f 0x1a96 :=
  interval (f := regAluForm) p alu 0x1a8f 0x1a96 [0x48, 0x81, 0xec, 0xa8, 0x05, 0x00, 0x00]
    (arithmetic (.sub_r64_imm32 0x48 0xec 0x5a8 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1a96 (p : Horizon r k t) (loads : LoadTransport) :
    SiteRange r t 0x1a96 0x1a99 :=
  interval (f := loadForm) p loads 0x1a96 0x1a99 [0x8b, 0x47, 0x08]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 7 (.d8 0x8)).addr s (offsetBy (pcAt 0x1a96) 3)) 4 := op
        exact ⟨_, _, _, _, _, .r32Low 0 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩))

private theorem pc1a99 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1a99 0x1a9b :=
  interval (f := regLogicForm) p logic 0x1a99 0x1a9b [0x31, 0xdb]
    (logical (fun _ => .xor_r32_r32 0xdb (by decide)) (by exact FlagSet.empty _))

private theorem pc1a9b (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1a9b 0x1a9d :=
  interval (f := regLogicForm) p logic 0x1a9b 0x1a9d [0x85, 0xc0]
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1a9d (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1a9d 0x1aa3 :=
  interval (f := jumpForm) p branch 0x1a9d 0x1aa3 [0x0f, 0x84, 0xf4, 0x00, 0x00, 0x00]
    (preserving (fun _ _ ip _ => ⟨.jcc32 4 0xf4
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1aa3 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1aa3 0x1aa6 :=
  interval (f := RegMove.form) p moves 0x1aa3 0x1aa6 [0x49, 0x89, 0xce]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x49 0xce (by decide) (by decide), rfl⟩))

private theorem pc1aa6 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1aa6 0x1aa9 :=
  interval (f := RegMove.form) p moves 0x1aa6 0x1aa9 [0x41, 0x89, 0xd4]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x41 0xd4 (by decide) (by decide), rfl⟩))

private theorem pc1aa9 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1aa9 0x1ab1 :=
  interval (f := RegMove.form) p moves 0x1aa9 0x1ab1 [0x41, 0x8d, 0x8c, 0x24, 0xff, 0xff, 0xbf, 0xff]
    (preserving (fun _ _ _ _ => ⟨.lea_r32_rex 0x41 (by decide) 1 (.sib 12 none 0 (.d32 0xffbfffff)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1ab1 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1ab1 0x1ab7 :=
  interval (f := regAluForm) p alu 0x1ab1 0x1ab7 [0x81, 0xf9, 0x00, 0x00, 0xc0, 0xff]
    (arithmetic (.cmp_r32_imm32 0xf9 0xffc00000 (by decide) (by decide)) (by exact FlagSet.single (i := 0) rfl))

private theorem pc1ab7 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1ab7 0x1abd :=
  interval (f := jumpForm) p branch 0x1ab7 0x1abd [0x0f, 0x82, 0xda, 0x00, 0x00, 0x00]
    (preserving (fun _ _ ip _ => ⟨.jcc32 2 0xda
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1abd (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1abd 0x1ac2 :=
  interval (f := regAluForm) p alu 0x1abd 0x1ac2 [0x3d, 0x00, 0x04, 0x00, 0x00]
    (arithmetic (.cmp_eax_imm32 0x400) (by exact FlagSet.cfZf rfl rfl))

private theorem pc1ac2 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1ac2 0x1ac8 :=
  interval (f := jumpForm) p branch 0x1ac2 0x1ac8 [0x0f, 0x87, 0xcf, 0x00, 0x00, 0x00]
    (preserving (fun _ _ ip _ => ⟨.jcc32 7 0xcf
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1ac8 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1ac8 0x1acb :=
  interval (f := RegMove.form) p moves 0x1ac8 0x1acb [0x49, 0x89, 0xf7]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x49 0xf7 (by decide) (by decide), rfl⟩))

private theorem pc1acb (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1acb 0x1ace :=
  interval (f := RegMove.form) p moves 0x1acb 0x1ace [0x49, 0x89, 0xfd]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x49 0xfd (by decide) (by decide), rfl⟩))

private theorem pc1ace (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1ace 0x1ad5 :=
  interval (f := RegMove.form) p moves 0x1ace 0x1ad5 [0x48, 0x8d, 0x85, 0x30, 0xfa, 0xff, 0xff]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 0 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1ad5 (p : Horizon r k t) (wordStore : MovStoreTransport) :
    SiteRange r t 0x1ad5 0x1ad9 :=
  interval (f := movStoreForm) p wordStore 0x1ad5 0x1ad9 [0x48, 0x89, 0x45, 0xb8]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (offsetBy (pcAt 0x1ad5) 4)) 8 := op
        exact ⟨0x48, 0, (.base 5 (.d8 0xb8)), (by decide), (by decide), (by decide), (by decide), rfl,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, fun _ h => h⟩))

private theorem pc1ad9 (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1ad9 0x1ae1 :=
  interval (f := storeForm) p stores 0x1ad9 0x1ae1 [0x48, 0xc7, 0x45, 0xc0, 0x00, 0x00, 0x00, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x1ad9) 8)) 8 := op
        exact ⟨_, _, _, _, .mov_m64_imm32 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide) 0x0,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc1ae1 (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1ae1 0x1ae9 :=
  interval (f := storeForm) p stores 0x1ae1 0x1ae9 [0x48, 0xc7, 0x45, 0xc8, 0x80, 0x05, 0x00, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc8)).addr s (offsetBy (pcAt 0x1ae1) 8)) 8 := op
        exact ⟨_, _, _, _, .mov_m64_imm32 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x580,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc1ae9 (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1ae9 0x1af0 :=
  interval (f := storeForm) p stores 0x1ae9 0x1af0 [0xc7, 0x45, 0xd0, 0x00, 0x00, 0x00, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xd0)).addr s (offsetBy (pcAt 0x1ae9) 7)) 4 := op
        exact ⟨_, _, _, _, .mov_m32_imm32 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0x0,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc1af0 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1af0 0x1af5 :=
  interval (f := callForm) p calls 0x1af0 0x1af5 [0xe8, 0x30, 0xf8, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffff830, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1af5 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1af5 0x1af7 :=
  interval (f := regLogicForm) p logic 0x1af5 0x1af7 [0x31, 0xdb]
    (logical (fun _ => .xor_r32_r32 0xdb (by decide)) (by exact FlagSet.empty _))

private theorem pc1af7 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1af7 0x1af9 :=
  interval (f := regLogicForm) p logic 0x1af7 0x1af9 [0x85, 0xc0]
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1af9 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1af9 0x1afb :=
  interval (f := jumpForm) p branch 0x1af9 0x1afb [0x74, 0x64]
    (preserving (fun _ _ ip _ => ⟨.jcc8 4 0x64
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1afb (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1afb 0x1b00 :=
  interval (f := callForm) p calls 0x1afb 0x1b00 [0xe8, 0xd6, 0xf7, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffff7d6, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b00 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1b00 0x1b02 :=
  interval (f := regLogicForm) p logic 0x1b00 0x1b02 [0x85, 0xc0]
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1b02 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1b02 0x1b04 :=
  interval (f := jumpForm) p branch 0x1b02 0x1b04 [0x74, 0x5b]
    (preserving (fun _ _ ip _ => ⟨.jcc8 4 0x5b
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1b04 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b04 0x1b0b :=
  interval (f := RegMove.form) p moves 0x1b04 0x1b0b [0x48, 0x8d, 0x35, 0xd2, 0x5c, 0x02, 0x00]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 6 (.rip 0x25cd2) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b0b (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b0b 0x1b0f :=
  interval (f := RegMove.form) p moves 0x1b0b 0x1b0f [0x48, 0x8d, 0x7d, 0xb8]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b0f (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b0f 0x1b14 :=
  interval (f := callForm) p calls 0x1b0f 0x1b14 [0xe8, 0xd4, 0xe6, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xffffe6d4, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b14 (p : Horizon r k t) (loads : LoadTransport) :
    SiteRange r t 0x1b14 0x1b18 :=
  interval (f := loadForm) p loads 0x1b14 0x1b18 [0x41, 0x8b, 0x55, 0x08]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 13 (.d8 0x8)).addr s (offsetBy (pcAt 0x1b14) 4)) 4 := op
        exact ⟨_, _, _, _, _, .r32Rex 0x41 (by decide) 2 (.base 13 (.d8 0x8)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩))

private theorem pc1b18 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1b18 0x1b1c :=
  interval (f := regAluForm) p alu 0x1b18 0x1b1c [0x49, 0x83, 0xc5, 0x0c]
    (arithmetic (.add_r64_imm8 0x49 0xc5 0xc (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1b1c (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b1c 0x1b20 :=
  interval (f := RegMove.form) p moves 0x1b1c 0x1b20 [0x48, 0x8d, 0x7d, 0xb8]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b20 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b20 0x1b23 :=
  interval (f := RegMove.form) p moves 0x1b20 0x1b23 [0x4c, 0x89, 0xee]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xee (by decide) (by decide), rfl⟩))

private theorem pc1b23 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b23 0x1b28 :=
  interval (f := callForm) p calls 0x1b23 0x1b28 [0xe8, 0x68, 0xe6, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xffffe668, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

theorem postStart (p : Horizon r k t)
    (moves : RegMove.Replay) (logic : RegLogicTransport) (alu : RegAluTransport)
    (branch : JumpTransport) (loads : LoadTransport) (stores : StoreTransport)
    (wordStore : MovStoreTransport) (stack : StackTransport) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1a82 0x1b28 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc1a82 p stack)
            (pc1a83 p moves))
          (SiteRange.join (pc1a86 p stack)
            (SiteRange.join (pc1a88 p stack)
              (pc1a8a p stack))))
        (SiteRange.join (SiteRange.join (pc1a8c p stack)
            (pc1a8e p stack))
          (SiteRange.join (pc1a8f p alu)
            (SiteRange.join (pc1a96 p loads)
              (pc1a99 p logic)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (pc1a9b p logic)
            (pc1a9d p branch))
          (SiteRange.join (pc1aa3 p moves)
            (SiteRange.join (pc1aa6 p moves)
              (pc1aa9 p moves))))
        (SiteRange.join (SiteRange.join (pc1ab1 p alu)
            (pc1ab7 p branch))
          (SiteRange.join (pc1abd p alu)
            (SiteRange.join (pc1ac2 p branch)
              (pc1ac8 p moves))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc1acb p moves)
            (pc1ace p moves))
          (SiteRange.join (pc1ad5 p wordStore)
            (SiteRange.join (pc1ad9 p stores)
              (pc1ae1 p stores))))
        (SiteRange.join (SiteRange.join (pc1ae9 p stores)
            (pc1af0 p calls))
          (SiteRange.join (pc1af5 p logic)
            (SiteRange.join (pc1af7 p logic)
              (pc1af9 p branch)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (pc1afb p calls)
            (pc1b00 p logic))
          (SiteRange.join (pc1b02 p branch)
            (SiteRange.join (pc1b04 p moves)
              (pc1b0b p moves))))
        (SiteRange.join (SiteRange.join (pc1b0f p calls)
            (SiteRange.join (pc1b14 p loads)
              (pc1b18 p alu)))
          (SiteRange.join (pc1b1c p moves)
            (SiteRange.join (pc1b20 p moves)
              (pc1b23 p calls)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
