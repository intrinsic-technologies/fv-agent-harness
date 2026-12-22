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

private theorem pc1b28 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b28 0x1b2f :=
  interval (f := RegMove.form) p moves 0x1b28 0x1b2f [0x48, 0x8d, 0x35, 0xe3, 0x56, 0x02, 0x00]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 6 (.rip 0x256e3) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b2f (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b2f 0x1b33 :=
  interval (f := RegMove.form) p moves 0x1b2f 0x1b33 [0x4c, 0x8d, 0x6d, 0xb8]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b33 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b33 0x1b36 :=
  interval (f := RegMove.form) p moves 0x1b33 0x1b36 [0x4c, 0x89, 0xef]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xef (by decide) (by decide), rfl⟩))

private theorem pc1b36 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b36 0x1b3b :=
  interval (f := callForm) p calls 0x1b36 0x1b3b [0xe8, 0xad, 0xe6, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xffffe6ad, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b3b (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b3b 0x1b3e :=
  interval (f := RegMove.form) p moves 0x1b3b 0x1b3e [0x45, 0x89, 0xe4]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_r32_rex 0x45 0xe4 (by decide) (by decide), rfl⟩))

private theorem pc1b3e (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b3e 0x1b41 :=
  interval (f := RegMove.form) p moves 0x1b3e 0x1b41 [0x4c, 0x89, 0xef]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xef (by decide) (by decide), rfl⟩))

private theorem pc1b41 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b41 0x1b44 :=
  interval (f := RegMove.form) p moves 0x1b41 0x1b44 [0x4c, 0x89, 0xe6]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xe6 (by decide) (by decide), rfl⟩))

private theorem pc1b44 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b44 0x1b49 :=
  interval (f := callForm) p calls 0x1b44 0x1b49 [0xe8, 0xbb, 0xe6, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xffffe6bb, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b49 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b49 0x1b50 :=
  interval (f := RegMove.form) p moves 0x1b49 0x1b50 [0x48, 0x8d, 0x35, 0xdb, 0x54, 0x02, 0x00]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 6 (.rip 0x254db) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b50 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b50 0x1b53 :=
  interval (f := RegMove.form) p moves 0x1b50 0x1b53 [0x4c, 0x89, 0xef]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xef (by decide) (by decide), rfl⟩))

private theorem pc1b53 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b53 0x1b58 :=
  interval (f := callForm) p calls 0x1b53 0x1b58 [0xe8, 0x90, 0xe6, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xffffe690, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b58 (p : Horizon r k t) (reads : ReadAlu.Transport) :
    SiteRange r t 0x1b58 0x1b5d :=
  interval (f := ReadAlu.Form) p reads 0x1b58 0x1b5d [0x41, 0x83, 0x7d, 0x18, 0x00]
    (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 13 (.d8 0x18)).addr s (offsetBy (pcAt 0x1b58) 5)) 4 := op
        refine ⟨(liveOut 0x1b58).getLsbD, ⟨_, _, _, _, .cmp_m32_imm8_rex 0x41 (by decide) (.base 13 (.d8 0x18)) (by decide) (by decide) (by decide) 0,
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, ?_⟩, fun _ h => h⟩
        exact FlagSet.zf rfl)

private theorem pc1b5d (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1b5d 0x1b5f :=
  interval (f := jumpForm) p branch 0x1b5d 0x1b5f [0x74, 0x4c]
    (preserving (fun _ _ ip _ => ⟨.jcc8 4 0x4c
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1b5f (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b5f 0x1b66 :=
  interval (f := RegMove.form) p moves 0x1b5f 0x1b66 [0x48, 0x8d, 0xbd, 0x30, 0xfa, 0xff, 0xff]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b66 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b66 0x1b6b :=
  interval (f := RegMove.form) p moves 0x1b66 0x1b6b [0xbe, 0x80, 0x05, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xbe (by decide) 0x580, rfl⟩))

private theorem pc1b6b (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b6b 0x1b70 :=
  interval (f := callForm) p calls 0x1b6b 0x1b70 [0xe8, 0x5c, 0xfd, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffffd5c, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b70 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b70 0x1b77 :=
  interval (f := RegMove.form) p moves 0x1b70 0x1b77 [0x48, 0x8d, 0x3d, 0x05, 0xeb, 0x15, 0x00]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.rip 0x15eb05) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b77 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b77 0x1b7c :=
  interval (f := RegMove.form) p moves 0x1b77 0x1b7c [0xbe, 0x0c, 0x40, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xbe (by decide) 0x400c, rfl⟩))

private theorem pc1b7c (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b7c 0x1b81 :=
  interval (f := callForm) p calls 0x1b7c 0x1b81 [0xe8, 0x4b, 0xfd, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffffd4b, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b81 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b81 0x1b88 :=
  interval (f := RegMove.form) p moves 0x1b81 0x1b88 [0x48, 0x8d, 0x3d, 0x08, 0x2b, 0x16, 0x00]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.rip 0x162b08) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1b88 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b88 0x1b8d :=
  interval (f := RegMove.form) p moves 0x1b88 0x1b8d [0xbe, 0x01, 0x20, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xbe (by decide) 0x2001, rfl⟩))

private theorem pc1b8d (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b8d 0x1b92 :=
  interval (f := callForm) p calls 0x1b8d 0x1b92 [0xe8, 0x3a, 0xfd, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffffd3a, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b92 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1b92 0x1b97 :=
  interval (f := callForm) p calls 0x1b92 0x1b97 [0xe8, 0x88, 0xfc, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffffc88, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1b97 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1b97 0x1b99 :=
  interval (f := RegMove.form) p moves 0x1b97 0x1b99 [0x89, 0xd8]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_r32 0xd8 (by decide), rfl⟩))

private theorem pc1b99 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1b99 0x1ba0 :=
  interval (f := regAluForm) p alu 0x1b99 0x1ba0 [0x48, 0x81, 0xc4, 0xa8, 0x05, 0x00, 0x00]
    (arithmetic (.add_r64_imm32 0x48 0xc4 0x5a8 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1ba0 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1ba0 0x1ba1 :=
  interval (f := stackForm) p stack 0x1ba0 0x1ba1 [0x5b]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨.pop 0x5b (by decide) mem.perms.1, rfl⟩))

private theorem pc1ba1 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1ba1 0x1ba3 :=
  interval (f := stackForm) p stack 0x1ba1 0x1ba3 [0x41, 0x5c]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨.popRex 0x41 0x5c (by decide) (by decide) mem.perms.1, rfl⟩))

private theorem pc1ba3 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1ba3 0x1ba5 :=
  interval (f := stackForm) p stack 0x1ba3 0x1ba5 [0x41, 0x5d]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨.popRex 0x41 0x5d (by decide) (by decide) mem.perms.1, rfl⟩))

private theorem pc1ba5 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1ba5 0x1ba7 :=
  interval (f := stackForm) p stack 0x1ba5 0x1ba7 [0x41, 0x5e]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨.popRex 0x41 0x5e (by decide) (by decide) mem.perms.1, rfl⟩))

private theorem pc1ba7 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1ba7 0x1ba9 :=
  interval (f := stackForm) p stack 0x1ba7 0x1ba9 [0x41, 0x5f]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨.popRex 0x41 0x5f (by decide) (by decide) mem.perms.1, rfl⟩))

private theorem pc1ba9 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1ba9 0x1baa :=
  interval (f := stackForm) p stack 0x1ba9 0x1baa [0x5d]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨.pop 0x5d (by decide) mem.perms.1, rfl⟩))

private theorem pc1baa (p : Horizon r k t) (returns : RetTransport) :
    SiteRange r t 0x1baa 0x1bab :=
  interval (f := retForm) p returns 0x1baa 0x1bab [0xc3]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 ∧
            (stackTop s).toNat < memoryLimit Slot.Mem := op
        exact ⟨rfl, ⟨⟨rfl, mem.1.perms.1⟩, mem.2⟩, rfl⟩))

private theorem pc1bab (p : Horizon r k t) (wordLoad : MovLoadTransport) :
    SiteRange r t 0x1bab 0x1baf :=
  interval (f := movLoadForm) p wordLoad 0x1bab 0x1baf [0x48, 0x8b, 0x75, 0xc0]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (offsetBy (pcAt 0x1bab) 4)) 8 := op
        exact ⟨0x48, 6, (.base 5 (.d8 0xc0)), (by decide), (by decide), (by decide), (by decide), rfl,
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, fun _ h => h⟩))

private theorem pc1baf (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1baf 0x1bb6 :=
  interval (f := RegMove.form) p moves 0x1baf 0x1bb6 [0x48, 0x8d, 0xbd, 0x30, 0xfa, 0xff, 0xff]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.base 5 (.d32 0xfffffa30)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1bb6 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1bb6 0x1bbb :=
  interval (f := callForm) p calls 0x1bb6 0x1bbb [0xe8, 0x42, 0xfb, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffffb42, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1bbb (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1bbb 0x1bbd :=
  interval (f := regLogicForm) p logic 0x1bbb 0x1bbd [0x85, 0xc0]
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1bbd (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1bbd 0x1bbf :=
  interval (f := jumpForm) p branch 0x1bbd 0x1bbf [0x74, 0xa0]
    (preserving (fun _ _ ip _ => ⟨.jcc8 4 0xa0
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1bbf (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1bbf 0x1bc2 :=
  interval (f := RegMove.form) p moves 0x1bbf 0x1bc2 [0x4c, 0x89, 0xff]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xff (by decide) (by decide), rfl⟩))

private theorem pc1bc2 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1bc2 0x1bc5 :=
  interval (f := RegMove.form) p moves 0x1bc2 0x1bc5 [0x4c, 0x89, 0xe6]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xe6 (by decide) (by decide), rfl⟩))

private theorem pc1bc5 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1bc5 0x1bca :=
  interval (f := callForm) p calls 0x1bc5 0x1bca [0xe8, 0x33, 0xfb, 0xff, 0xff]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0xfffffb33, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1bca (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1bca 0x1bcc :=
  interval (f := regLogicForm) p logic 0x1bca 0x1bcc [0x85, 0xc0]
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1bcc (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1bcc 0x1bce :=
  interval (f := jumpForm) p branch 0x1bcc 0x1bce [0x74, 0x91]
    (preserving (fun _ _ ip _ => ⟨.jcc8 4 0x91
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1bce (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1bce 0x1bd1 :=
  interval (f := RegMove.form) p moves 0x1bce 0x1bd1 [0x4c, 0x89, 0xf7]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x4c 0xf7 (by decide) (by decide), rfl⟩))

private theorem pc1bd1 (p : Horizon r k t) (calls : SlotTransportFor callForm) :
    SiteRange r t 0x1bd1 0x1bd6 :=
  interval (f := callForm) p calls 0x1bd1 0x1bd6 [0xe8, 0x04, 0x00, 0x00, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨rfl, .inl ⟨0x4, rfl, by rw [ip]; decide, ⟨rfl, mem.perms.2⟩⟩⟩))

private theorem pc1bd6 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1bd6 0x1bd8 :=
  interval (f := RegMove.form) p moves 0x1bd6 0x1bd8 [0x89, 0xc3]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_r32 0xc3 (by decide), rfl⟩))

private theorem pc1bd8 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1bd8 0x1bda :=
  interval (f := jumpForm) p branch 0x1bd8 0x1bda [0xeb, 0x85]
    (preserving (fun _ _ ip _ => ⟨.jmp8 0x85 (by rw [ip]; decide), fun _ h => h⟩))

theorem postFinish (p : Horizon r k t)
    (moves : RegMove.Replay) (logic : RegLogicTransport) (alu : RegAluTransport)
    (branch : JumpTransport) (wordLoad : MovLoadTransport) (reads : ReadAlu.Transport)
    (stack : StackTransport) (calls : SlotTransportFor callForm) (returns : RetTransport) :
    SiteRange r t 0x1b28 0x1bda :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc1b28 p moves)
            (pc1b2f p moves))
          (SiteRange.join (pc1b33 p moves)
            (SiteRange.join (pc1b36 p calls)
              (pc1b3b p moves))))
        (SiteRange.join (SiteRange.join (pc1b3e p moves)
            (SiteRange.join (pc1b41 p moves)
              (pc1b44 p calls)))
          (SiteRange.join (pc1b49 p moves)
            (SiteRange.join (pc1b50 p moves)
              (pc1b53 p calls)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (pc1b58 p reads)
            (SiteRange.join (pc1b5d p branch)
              (pc1b5f p moves)))
          (SiteRange.join (pc1b66 p moves)
            (SiteRange.join (pc1b6b p calls)
              (pc1b70 p moves))))
        (SiteRange.join (SiteRange.join (pc1b77 p moves)
            (SiteRange.join (pc1b7c p calls)
              (pc1b81 p moves)))
          (SiteRange.join (pc1b88 p moves)
            (SiteRange.join (pc1b8d p calls)
              (pc1b92 p calls))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc1b97 p moves)
            (pc1b99 p alu))
          (SiteRange.join (pc1ba0 p stack)
            (SiteRange.join (pc1ba1 p stack)
              (pc1ba3 p stack))))
        (SiteRange.join (SiteRange.join (pc1ba5 p stack)
            (SiteRange.join (pc1ba7 p stack)
              (pc1ba9 p stack)))
          (SiteRange.join (pc1baa p returns)
            (SiteRange.join (pc1bab p wordLoad)
              (pc1baf p moves)))))
      (SiteRange.join (SiteRange.join (SiteRange.join (pc1bb6 p calls)
            (SiteRange.join (pc1bbb p logic)
              (pc1bbd p branch)))
          (SiteRange.join (pc1bbf p moves)
            (SiteRange.join (pc1bc2 p moves)
              (pc1bc5 p calls))))
        (SiteRange.join (SiteRange.join (pc1bca p logic)
            (SiteRange.join (pc1bcc p branch)
              (pc1bce p moves)))
          (SiteRange.join (pc1bd1 p calls)
            (SiteRange.join (pc1bd6 p moves)
              (pc1bd8 p branch)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
