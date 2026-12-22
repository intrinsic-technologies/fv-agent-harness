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

private theorem pc1944 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1944 0x1946 :=
  interval (f := regLogicForm) p logic 0x1944 0x1946 [0x31, 0xff]
    (logical (fun _ => .xor_r32_r32 0xff (by decide)) (by exact FlagSet.empty _))

private theorem pc1946 (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1946 0x194a :=
  interval (f := storeForm) p stores 0x1946 0x194a [0xc6, 0x04, 0x3e, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 6 (some 7) 0 .none).addr s (offsetBy (pcAt 0x1946) 4)) 1 := op
        exact ⟨_, _, _, _, .mov_m8_imm8 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0x0,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc194a (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x194a 0x194d :=
  interval (f := regAluForm) p alu 0x194a 0x194d [0x48, 0xff, 0xc7]
    (arithmetic (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc194d (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x194d 0x1954 :=
  interval (f := regAluForm) p alu 0x194d 0x1954 [0x48, 0x81, 0xff, 0x00, 0x10, 0x00, 0x00]
    (arithmetic (.cmp_r64_imm32 0x48 0xff 0x1000 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1954 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1954 0x1956 :=
  interval (f := jumpForm) p branch 0x1954 0x1956 [0x75, 0xf0]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xf0
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1956 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1956 0x1958 :=
  interval (f := regLogicForm) p logic 0x1956 0x1958 [0x85, 0xc0]
    (logical (fun _ => .test_r32_r32 0xc0 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1958 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1958 0x195e :=
  interval (f := jumpForm) p branch 0x1958 0x195e [0x0f, 0x84, 0xaa, 0x00, 0x00, 0x00]
    (preserving (fun _ _ ip _ => ⟨.jcc32 4 0xaa
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc195e (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x195e 0x1960 :=
  interval (f := regLogicForm) p logic 0x195e 0x1960 [0x84, 0xc9]
    (logical (fun _ => .test_r8_r8 0xc9 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1960 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1960 0x1966 :=
  interval (f := jumpForm) p branch 0x1960 0x1966 [0x0f, 0x84, 0xa2, 0x00, 0x00, 0x00]
    (preserving (fun _ _ ip _ => ⟨.jcc32 4 0xa2
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1966 (p : Horizon r k t) (reads : ReadAlu.Transport) :
    SiteRange r t 0x1966 0x1969 :=
  interval (f := ReadAlu.Form) p reads 0x1966 0x1969 [0xf6, 0x02, 0x01]
    (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 2 .none).addr s (offsetBy (pcAt 0x1966) 3)) 1 := op
        refine ⟨(liveOut 0x1966).getLsbD, ⟨_, _, _, _, .test_m8_imm8 (.base 2 .none) (by decide) (by decide) (by decide) 1,
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, ?_⟩, fun _ h => h⟩
        exact FlagSet.zf rfl)

private theorem pc1969 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1969 0x196f :=
  interval (f := jumpForm) p branch 0x1969 0x196f [0x0f, 0x85, 0x99, 0x00, 0x00, 0x00]
    (preserving (fun _ _ ip _ => ⟨.jcc32 5 0x99
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc196f (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x196f 0x1973 :=
  interval (f := RegMove.form) p moves 0x196f 0x1973 [0x48, 0x8d, 0x7a, 0x0c]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 7 (.base 2 (.d8 0xc)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1973 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x1973 0x1975 :=
  interval (f := regLogicForm) p logic 0x1973 0x1975 [0x31, 0xc0]
    (logical (fun _ => .xor_r32_r32 0xc0 (by decide)) (by exact FlagSet.empty _))

private theorem pc1975 (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1975 0x1979 :=
  interval (f := storeForm) p stores 0x1975 0x1979 [0xc6, 0x04, 0x07, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 7 (some 0) 0 .none).addr s (offsetBy (pcAt 0x1975) 4)) 1 := op
        exact ⟨_, _, _, _, .mov_m8_imm8 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0,
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc1979 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1979 0x197c :=
  interval (f := regAluForm) p alu 0x1979 0x197c [0x48, 0xff, 0xc0]
    (arithmetic (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc197c (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x197c 0x1982 :=
  interval (f := regAluForm) p alu 0x197c 0x1982 [0x48, 0x3d, 0x00, 0x04, 0x00, 0x00]
    (arithmetic (.cmp_rax_imm32 0x48 0x400 (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1982 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1982 0x1984 :=
  interval (f := jumpForm) p branch 0x1982 0x1984 [0x75, 0xf1]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xf1
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1984 (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x1984 0x1985 :=
  interval (f := stackForm) p stack 0x1984 0x1985 [0x55]
    (preserving (fun s _ _ op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (pushAddr s) 8 := op
        exact ⟨.push 0x55 (by decide) mem.perms.2, rfl⟩))

private theorem pc1985 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1985 0x1988 :=
  interval (f := RegMove.form) p moves 0x1985 0x1988 [0x48, 0x89, 0xe5]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x48 0xe5 (by decide) (by decide), rfl⟩))

-- The next local instruction is at 0x198f. The intervening SYSCALL
-- at 0x198d is handled by the physical service dispatch and return proofs.
private theorem pc1988 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1988 0x198f :=
  interval (f := RegMove.form) p moves 0x1988 0x198f [0xb8, 0x24, 0x00, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xb8 (by decide) 0x24, rfl⟩))

private theorem pc198f (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x198f 0x1996 :=
  interval (f := RegMove.form) p moves 0x198f 0x1996 [0x48, 0x8d, 0x88, 0xff, 0xfb, 0xff, 0xff]
    (preserving (fun _ _ _ _ => ⟨.lea_r64 0x48 (by decide) 1 (.base 0 (.d32 0xfffffbff)) (by decide) (by decide) (by decide), rfl⟩))

private theorem pc1996 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1996 0x199d :=
  interval (f := regAluForm) p alu 0x1996 0x199d [0x48, 0x81, 0xf9, 0x00, 0xfc, 0xff, 0xff]
    (arithmetic (.cmp_r64_imm32 0x48 0xf9 0xfffffc00 (by decide) (by decide) (by decide)) (by exact FlagSet.single (i := 0) rfl))

-- POP preserves the carry flag consumed by the length check at 0x199e.
private theorem pc199d (p : Horizon r k t) (stack : StackTransport) :
    SiteRange r t 0x199d 0x199e :=
  interval (f := stackForm) p stack 0x199d 0x199e [0x5d]
    (by
        intro s _ _ op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s (stackPtr s) 8 := op
        exact ⟨knownAt (pcAt 0x199d), ⟨.pop 0x5d (by decide) mem.perms.1, rfl⟩,
          FlagSet.single (i := 0) rfl⟩)

private theorem pc199e (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x199e 0x19a0 :=
  interval (f := jumpForm) p branch 0x199e 0x19a0 [0x72, 0x68]
    (preserving (fun _ _ ip _ => ⟨.jcc8 2 0x68
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

theorem prepareTokenRead (p : Horizon r k t)
    (moves : RegMove.Replay) (logic : RegLogicTransport) (alu : RegAluTransport)
    (branch : JumpTransport) (stores : StoreTransport) (reads : ReadAlu.Transport)
    (stack : StackTransport) :
    SiteRange r t 0x1944 0x19a0 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc1944 p logic)
          (SiteRange.join (pc1946 p stores)
            (pc194a p alu)))
        (SiteRange.join (pc194d p alu)
          (SiteRange.join (pc1954 p branch)
            (pc1956 p logic))))
      (SiteRange.join (SiteRange.join (pc1958 p branch)
          (SiteRange.join (pc195e p logic)
            (pc1960 p branch)))
        (SiteRange.join (pc1966 p reads)
          (SiteRange.join (pc1969 p branch)
            (pc196f p moves)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (pc1973 p logic)
          (SiteRange.join (pc1975 p stores)
            (pc1979 p alu)))
        (SiteRange.join (pc197c p alu)
          (SiteRange.join (pc1982 p branch)
            (pc1984 p stack))))
      (SiteRange.join (SiteRange.join (pc1985 p moves)
          (SiteRange.join (pc1988 p moves)
            (pc198f p moves)))
        (SiteRange.join (pc1996 p alu)
          (SiteRange.join (pc199d p stack)
            (pc199e p branch))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
