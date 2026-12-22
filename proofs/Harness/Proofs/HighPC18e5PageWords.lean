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

private theorem pc18e5 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x18e5 0x18e8 :=
  interval (f := RegMove.form) p moves 0x18e5 0x18e8 [0x48, 0x89, 0xfa]
    (preserving (fun _ _ _ _ => ⟨.mov_r64_r64 0x48 0xfa (by decide) (by decide), rfl⟩))

private theorem pc18e8 (p : Horizon r k t) (loads : LoadTransport) :
    SiteRange r t 0x18e8 0x18ea :=
  interval (f := loadForm) p loads 0x18e8 0x18ea [0x8a, 0x0e]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.base 6 .none).addr s (offsetBy (pcAt 0x18e8) 2)) 1 := op
        exact ⟨_, _, _, _, _, .r8 1 (.base 6 .none) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩))

private theorem pc18ea (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x18ea 0x18ec :=
  interval (f := regLogicForm) p logic 0x18ea 0x18ec [0x31, 0xc0]
    (logical (fun _ => .xor_r32_r32 0xc0 (by decide)) (by exact FlagSet.empty _))

private theorem pc18ec (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x18ec 0x18ef :=
  interval (f := regAluForm) p alu 0x18ec 0x18ef [0x80, 0xf9, 0x01]
    (arithmetic (.cmp_r8_imm8 0xf9 0x1 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc18ef (p : Horizon r k t) (cond : CondTransport) :
    SiteRange r t 0x18ef 0x18f2 :=
  interval (f := condForm) p cond 0x18ef 0x18f2 [0x0f, 0x94, 0xc0]
    (preserving (fun _ _ _ _ => ⟨4, .set8 0xc0 (by decide) (by decide),
        (by intro f hf; cases f <;> revert hf <;> decide), rfl⟩))

private theorem pc18f2 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x18f2 0x18f7 :=
  interval (f := RegMove.form) p moves 0x18f2 0x18f7 [0xb9, 0x01, 0x00, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xb9 (by decide) 0x1, rfl⟩))

private theorem pc18f7 (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x18f7 0x18f9 :=
  interval (f := regLogicForm) p logic 0x18f7 0x18f9 [0x31, 0xff]
    (logical (fun _ => .xor_r32_r32 0xff (by decide)) (by exact FlagSet.empty _))

private theorem pc18f9 (p : Horizon r k t) (reads : ReadAlu.Transport) :
    SiteRange r t 0x18f9 0x18fd :=
  interval (f := ReadAlu.Form) p reads 0x18f9 0x18fd [0x80, 0x3c, 0x0e, 0x00]
    (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 6 (some 1) 0 .none).addr s (offsetBy (pcAt 0x18f9) 4)) 1 := op
        refine ⟨(liveOut 0x18f9).getLsbD, ⟨_, _, _, _, .cmp_m8_imm8 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide) 0,
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, ?_⟩, fun _ h => h⟩
        exact FlagSet.zf rfl)

private theorem pc18fd (p : Horizon r k t) (cond : CondTransport) :
    SiteRange r t 0x18fd 0x1900 :=
  interval (f := condForm) p cond 0x18fd 0x1900 [0x0f, 0x45, 0xc7]
    (preserving (fun _ _ _ _ => ⟨5, .cmov32 0xc7 (by decide),
        (by intro f hf; cases f <;> revert hf <;> decide), rfl⟩))

private theorem pc1900 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1900 0x1903 :=
  interval (f := regAluForm) p alu 0x1900 0x1903 [0x48, 0xff, 0xc1]
    (arithmetic (.inc_r64 0x48 0xc1 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1903 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1903 0x190a :=
  interval (f := regAluForm) p alu 0x1903 0x190a [0x48, 0x81, 0xf9, 0x20, 0x04, 0x00, 0x00]
    (arithmetic (.cmp_r64_imm32 0x48 0xf9 0x420 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc190a (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x190a 0x190c :=
  interval (f := jumpForm) p branch 0x190a 0x190c [0x75, 0xed]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xed
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc190c (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x190c 0x190e :=
  interval (f := regLogicForm) p logic 0x190c 0x190e [0x31, 0xff]
    (logical (fun _ => .xor_r32_r32 0xff (by decide)) (by exact FlagSet.empty _))

private theorem pc190e (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x190e 0x1910 :=
  interval (f := regLogicForm) p logic 0x190e 0x1910 [0x31, 0xc9]
    (logical (fun _ => .xor_r32_r32 0xc9 (by decide)) (by exact FlagSet.empty _))

private theorem pc1910 (p : Horizon r k t) (loads : LoadTransport) :
    SiteRange r t 0x1910 0x1918 :=
  interval (f := loadForm) p loads 0x1910 0x1918 [0x44, 0x8a, 0x84, 0x3e, 0x20, 0x04, 0x00, 0x00]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 6 (some 7) 0 (.d32 0x420)).addr s (offsetBy (pcAt 0x1910) 8)) 1 := op
        exact ⟨_, _, _, _, _, .r8Rex 0x44 (by decide) 0 (.sib 6 (some 7) 0 (.d32 0x420)) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, rfl⟩))

private theorem pc1918 (p : Horizon r k t) (stores : StoreTransport) :
    SiteRange r t 0x1918 0x191c :=
  interval (f := storeForm) p stores 0x1918 0x191c [0x44, 0x88, 0x04, 0x3a]
    (preserving (fun s _ ip op => by
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 2 (some 7) 0 .none).addr s (offsetBy (pcAt 0x1918) 4)) 1 := op
        exact ⟨_, _, _, _, .mov_m8_r8_rex 0x44 (by decide) 0 (.sib 2 (some 7) 0 .none) (by decide) (by decide) (by decide),
          ⟨rfl, by rw [ip]; exact mem.perms.2⟩, rfl⟩))

private theorem pc191c (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x191c 0x191f :=
  interval (f := regLogicForm) p logic 0x191c 0x191f [0x44, 0x08, 0xc1]
    (logical (fun _ => .or_r8_r8_rex 0x44 0xc1 (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc191f (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x191f 0x1922 :=
  interval (f := regAluForm) p alu 0x191f 0x1922 [0x48, 0xff, 0xc7]
    (arithmetic (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1922 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1922 0x1926 :=
  interval (f := regAluForm) p alu 0x1922 0x1926 [0x48, 0x83, 0xff, 0x06]
    (arithmetic (.cmp_r64_imm8 0x48 0xff 0x6 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1926 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1926 0x1928 :=
  interval (f := jumpForm) p branch 0x1926 0x1928 [0x75, 0xe8]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xe8
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

private theorem pc1928 (p : Horizon r k t) (moves : RegMove.Replay) :
    SiteRange r t 0x1928 0x192d :=
  interval (f := RegMove.form) p moves 0x1928 0x192d [0xbf, 0x26, 0x04, 0x00, 0x00]
    (preserving (fun _ _ _ _ => ⟨.mov_r32_imm32 0xbf (by decide) 0x426, rfl⟩))

private theorem pc192d (p : Horizon r k t) (logic : RegLogicTransport) :
    SiteRange r t 0x192d 0x1930 :=
  interval (f := regLogicForm) p logic 0x192d 0x1930 [0x45, 0x31, 0xc0]
    (logical (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc1930 (p : Horizon r k t) (reads : ReadAlu.Transport) :
    SiteRange r t 0x1930 0x1934 :=
  interval (f := ReadAlu.Form) p reads 0x1930 0x1934 [0x80, 0x3c, 0x3e, 0x00]
    (by
        intro s _ ip op
        letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
        have mem : OperandBytes s ((AddrMode.sib 6 (some 7) 0 .none).addr s (offsetBy (pcAt 0x1930) 4)) 1 := op
        refine ⟨(liveOut 0x1930).getLsbD, ⟨_, _, _, _, .cmp_m8_imm8 (.sib 6 (some 7) 0 .none) (by decide) (by decide) (by decide) 0,
          ⟨rfl, by rw [ip]; exact mem.perms.1⟩, ?_⟩, fun _ h => h⟩
        exact FlagSet.zf rfl)

private theorem pc1934 (p : Horizon r k t) (cond : CondTransport) :
    SiteRange r t 0x1934 0x1938 :=
  interval (f := condForm) p cond 0x1934 0x1938 [0x41, 0x0f, 0x45, 0xc0]
    (preserving (fun _ _ _ _ => ⟨5, .cmov32Rex 0x41 0xc0 (by decide) (by decide),
        (by intro f hf; cases f <;> revert hf <;> decide), rfl⟩))

private theorem pc1938 (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x1938 0x193b :=
  interval (f := regAluForm) p alu 0x1938 0x193b [0x48, 0xff, 0xc7]
    (arithmetic (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide)) (by exact FlagSet.empty _))

private theorem pc193b (p : Horizon r k t) (alu : RegAluTransport) :
    SiteRange r t 0x193b 0x1942 :=
  interval (f := regAluForm) p alu 0x193b 0x1942 [0x48, 0x81, 0xff, 0x00, 0x10, 0x00, 0x00]
    (arithmetic (.cmp_r64_imm32 0x48 0xff 0x1000 (by decide) (by decide) (by decide)) (by exact FlagSet.zf rfl))

private theorem pc1942 (p : Horizon r k t) (branch : JumpTransport) :
    SiteRange r t 0x1942 0x1944 :=
  interval (f := jumpForm) p branch 0x1942 0x1944 [0x75, 0xec]
    (preserving (fun _ _ ip _ => ⟨.jcc8 5 0xec
        (by intro f hf; cases f <;> revert hf <;> decide)
        (fun _ => by rw [ip]; decide), fun _ h => h⟩))

theorem validatePage (p : Horizon r k t)
    (moves : RegMove.Replay) (logic : RegLogicTransport) (alu : RegAluTransport)
    (branch : JumpTransport) (cond : CondTransport) (loads : LoadTransport)
    (stores : StoreTransport) (reads : ReadAlu.Transport) :
    SiteRange r t 0x18e5 0x1944 :=
  (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (pc18e5 p moves)
          (SiteRange.join (pc18e8 p loads)
            (pc18ea p logic)))
        (SiteRange.join (pc18ec p alu)
          (SiteRange.join (pc18ef p cond)
            (pc18f2 p moves))))
      (SiteRange.join (SiteRange.join (pc18f7 p logic)
          (SiteRange.join (pc18f9 p reads)
            (pc18fd p cond)))
        (SiteRange.join (SiteRange.join (pc1900 p alu)
            (pc1903 p alu))
          (SiteRange.join (pc190a p branch)
            (pc190c p logic)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (pc190e p logic)
          (SiteRange.join (pc1910 p loads)
            (pc1918 p stores)))
        (SiteRange.join (SiteRange.join (pc191c p logic)
            (pc191f p alu))
          (SiteRange.join (pc1922 p alu)
            (pc1926 p branch))))
      (SiteRange.join (SiteRange.join (pc1928 p moves)
          (SiteRange.join (pc192d p logic)
            (pc1930 p reads)))
        (SiteRange.join (SiteRange.join (pc1934 p cond)
            (pc1938 p alu))
          (SiteRange.join (pc193b p alu)
            (pc1942 p branch))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
