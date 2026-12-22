import Harness.Proofs.ServiceWallTimeForms
import Harness.Proofs.ServiceElfOpsPlatform

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
namespace WallTime
variable {r : KernelRun} {k t : Nat}

private theorem startf77 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf77 := by
  refine replay (form := stackForm) f.stack p (i := 0xf77) (raw := [0x55])
    (Ops.pinnedf77 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (pushAddr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xf77)),⟨.push 0x55 (by decide) op.perms.2,rfl⟩,
    dead (by decide) _⟩

private theorem startf78 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf78 := by
  exact move f p (i := 0xf78) (raw := [0x48, 0x89, 0xE5])
    (Ops.pinnedf78 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

private theorem startf7b (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf7b := by
  refine replay (form := regLogicForm) f.logic p (i := 0xf7b) (raw := [0x31, 0xC9])
    (Ops.pinnedf7b (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨logicKnown (knownAt (pcAt 0xf7b)),⟨logicKnown (knownAt (pcAt 0xf7b)),
    .xor_r32_r32 0xc9 (by decide),fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startf7d (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf7d := by
  refine replay (form := regLogicForm) f.logic p (i := 0xf7d) (raw := [0x85, 0xFF])
    (Ops.pinnedf7d (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨logicKnown (knownAt (pcAt 0xf7d)),⟨logicKnown (knownAt (pcAt 0xf7d)),
    .test_r32_r32 0xff (by decide),fun _ h => h⟩,
    oneFlag (bit := 6) (by decide) rfl⟩

private theorem startf7f (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf7f := by
  refine replay (form := condForm) f.cond p (i := 0xf7f) (raw := [0x0F, 0x95, 0xC1])
    (Ops.pinnedf7f (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨(knownAt (pcAt 0xf7f)),⟨5,.set8 0xc1 (by decide) (by decide),
    (by intro flag hf; cases flag <;> revert hf <;> decide),rfl⟩,
    dead (by decide) _⟩

private theorem startf82 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf82 := by
  exact move f p (i := 0xf82) (raw := [0xB8, 0x19, 0x00, 0x00, 0x00])
    (Ops.pinnedf82 (σ := Slot.Mem) (by decide)) (.mov_r32_imm32 0xb8 (by decide) 25)

private theorem startf87 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf87 := by
  exact move f p (i := 0xf87) (raw := [0x48, 0x89, 0xCF])
    (Ops.pinnedf87 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xcf (by decide) (by decide))

private theorem startf8e (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf8e := by
  refine replay (form := stackForm) f.stack p (i := 0xf8e) (raw := [0x55])
    (Ops.pinnedf8e (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (pushAddr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xf8e)),⟨.push 0x55 (by decide) op.perms.2,rfl⟩,
    dead (by decide) _⟩

private theorem startf8f (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf8f := by
  exact move f p (i := 0xf8f) (raw := [0x48, 0x89, 0xE5])
    (Ops.pinnedf8f (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))

private theorem startf92 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf92 := by
  refine replay (form := stackForm) f.stack p (i := 0xf92) (raw := [0x41, 0x56])
    (Ops.pinnedf92 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (pushAddr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xf92)),⟨.pushRex 0x41 0x56 (by decide) (by decide) op.perms.2,rfl⟩,
    dead (by decide) _⟩

private theorem startf94 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf94 := by
  refine replay (form := stackForm) f.stack p (i := 0xf94) (raw := [0x53])
    (Ops.pinnedf94 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (pushAddr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xf94)),⟨.push 0x53 (by decide) op.perms.2,rfl⟩,
    dead (by decide) _⟩

private theorem startf95 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf95 := by
  exact alu f p (i := 0xf95) (raw := [0x48, 0x83, 0xEC, 0x10])
    (Ops.pinnedf95 (σ := Slot.Mem) (by decide)) (.sub_r64_imm8 0x48 0xec 16 (by decide) (by decide) (by decide))

private theorem startf99 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf99 := by
  exact move f p (i := 0xf99) (raw := [0x48, 0x89, 0xFB])
    (Ops.pinnedf99 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xfb (by decide) (by decide))

private theorem startf9c (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xf9c := by
  exact move f p (i := 0xf9c) (raw := [0x4C, 0x8D, 0x75, 0xE0])
    (Ops.pinnedf9c (σ := Slot.Mem) (by decide)) (.lea_r64 0x4c (by decide) 6 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))

private theorem startfa0 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfa0 := by
  exact move f p (i := 0xfa0) (raw := [0x4C, 0x89, 0xF7])
    (Ops.pinnedfa0 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x4c 0xf7 (by decide) (by decide))

private theorem startfa3 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfa3 := by
  refine replay (form := callForm) f.call p (i := 0xfa3) (raw := [0xE8, 0xF0, 0x02, 0x00, 0x00])
    (Ops.pinnedfa3 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (pushAddr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xfa3)),⟨rfl,.inl ⟨0x2f0,rfl,by rw [ip]; decide,⟨rfl,op.perms.2⟩⟩⟩,
    dead (by decide) _⟩

private theorem startfa8 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfa8 := by
  exact move f p (i := 0xfa8) (raw := [0x48, 0x89, 0xC1])
    (Ops.pinnedfa8 (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xc1 (by decide) (by decide))

private theorem startfab (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfab := by
  refine replay (form := movLoadForm) f.load p (i := 0xfab) (raw := [0x49, 0x8B, 0x06])
    (Ops.pinnedfab (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s ((AddrMode.base 14 .none).addr s (pcAt 0xfab + 3)) 8 := rights
  exact ⟨(knownAt (pcAt 0xfab)),⟨0x49,0,.base 14 .none,
    (by decide), (by decide), (by decide), (by decide),rfl,⟨rfl,by rw [ip]; exact op.perms.1⟩,fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startfae (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfae := by
  exact move f p (i := 0xfae) (raw := [0x48, 0x89, 0xC2])
    (Ops.pinnedfae (σ := Slot.Mem) (by decide)) (.mov_r64_r64 0x48 0xc2 (by decide) (by decide))

private theorem startfb1 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfb1 := by
  refine replay (form := regLogicForm) f.logic p (i := 0xfb1) (raw := [0x48, 0xC1, 0xEA, 0x08])
    (Ops.pinnedfb1 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨shiftKnown (knownAt (pcAt 0xfb1)) (shiftCount 64 8),⟨shiftKnown (knownAt (pcAt 0xfb1)) (shiftCount 64 8),
    .shr_r64_imm8 0x48 0xea 0x08 (by decide) (by decide) (by decide),fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startfb5 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfb5 := by
  refine replay (form := ReadAlu.Form) f.read p (i := 0xfb5) (raw := [0x49, 0x81, 0x7E, 0x08, 0x00, 0xCA, 0x9A, 0x3B])
    (Ops.pinnedfb5 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s ((AddrMode.base 14 (.d8 8)).addr s (pcAt 0xfb5 + 8)) 8 := rights
  exact ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (knownAt (pcAt 0xfb5))
      (cmpMImm32Effect s.RIP 8 64 (.base 14 (.d8 8)) 0x3b9aca00 s),⟨.base 14 (.d8 8),8,8,_,
    .cmp_m64_imm32 0x49 (by decide) (.base 14 (.d8 8)) (by decide) (by decide) (by decide) 0x3b9aca00,
    ⟨rfl,by rw [ip]; exact op.perms.1⟩,fun _ h => h⟩,
    oneFlag (bit := 0) (by decide) rfl⟩

private theorem startfbd (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfbd := by
  exact move f p (i := 0xfbd) (raw := [0x48, 0xC7, 0xC6, 0xFF, 0xFF, 0xFF, 0xFF])
    (Ops.pinnedfbd (σ := Slot.Mem) (by decide)) (.mov_r64_imm32 0x48 0xc6 (by decide) (by decide) (by decide) 0xffffffff)

private theorem startfc4 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfc4 := by
  exact move f p (i := 0xfc4) (raw := [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF])
    (Ops.pinnedfc4 (σ := Slot.Mem) (by decide)) (.mov_r64_imm32 0x48 0xc7 (by decide) (by decide) (by decide) 0xffffffff)

private theorem startfcb (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfcb := by
  refine replay (form := condForm) f.cond p (i := 0xfcb) (raw := [0x48, 0x0F, 0x42, 0xF8])
    (Ops.pinnedfcb (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨(knownAt (pcAt 0xfcb)),⟨2,.cmov64 0x48 0xf8 (by decide) (by decide),
    (by intro flag hf; cases flag <;> revert hf <;> decide),rfl⟩,
    dead (by decide) _⟩

private theorem startfcf (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfcf := by
  exact alu f p (i := 0xfcf) (raw := [0x48, 0x81, 0xFA, 0x57, 0x86, 0xF4, 0x00])
    (Ops.pinnedfcf (σ := Slot.Mem) (by decide)) (.cmp_r64_imm32 0x48 0xfa 0xf48657 (by decide) (by decide) (by decide))

private theorem startfd6 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfd6 := by
  refine replay (form := condForm) f.cond p (i := 0xfd6) (raw := [0x48, 0x0F, 0x43, 0xFE])
    (Ops.pinnedfd6 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨(knownAt (pcAt 0xfd6)),⟨3,.cmov64 0x48 0xfe (by decide) (by decide),
    (by intro flag hf; cases flag <;> revert hf <;> decide),rfl⟩,
    dead (by decide) _⟩

private theorem startfda (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfda := by
  exact alu f p (i := 0xfda) (raw := [0x48, 0x3D, 0x80, 0x85, 0x74, 0x67])
    (Ops.pinnedfda (σ := Slot.Mem) (by decide)) (.cmp_rax_imm32 0x48 0x67748580 (by decide))

private theorem startfe0 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfe0 := by
  refine replay (form := condForm) f.cond p (i := 0xfe0) (raw := [0x48, 0x0F, 0x42, 0xFE])
    (Ops.pinnedfe0 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨(knownAt (pcAt 0xfe0)),⟨2,.cmov64 0x48 0xfe (by decide) (by decide),
    (by intro flag hf; cases flag <;> revert hf <;> decide),rfl⟩,
    dead (by decide) _⟩

private theorem startfe4 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfe4 := by
  refine replay (form := regLogicForm) f.logic p (i := 0xfe4) (raw := [0x31, 0xC0])
    (Ops.pinnedfe4 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨logicKnown (knownAt (pcAt 0xfe4)),⟨logicKnown (knownAt (pcAt 0xfe4)),
    .xor_r32_r32 0xc0 (by decide),fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startfe6 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfe6 := by
  exact alu f p (i := 0xfe6) (raw := [0x48, 0xF7, 0xD9])
    (Ops.pinnedfe6 (σ := Slot.Mem) (by decide)) (.neg_r64 0x48 0xd9 (by decide) (by decide) (by decide))

private theorem startfe9 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfe9 := by
  refine replay (form := regSbbForm) f.sbb p (i := 0xfe9) (raw := [0x48, 0x19, 0xC0])
    (Ops.pinnedfe9 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨regAluFlags false (knownAt (pcAt 0xfe9)),⟨by decide,.sbb_r64_r64 0x48 0xc0 (by decide) (by decide),fun _ h => h.2⟩,
    dead (by decide) _⟩

private theorem startfec (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfec := by
  refine replay (form := regLogicForm) f.logic p (i := 0xfec) (raw := [0x48, 0x09, 0xF8])
    (Ops.pinnedfec (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨logicKnown (knownAt (pcAt 0xfec)),⟨logicKnown (knownAt (pcAt 0xfec)),
    .or_r64_r64 0x48 0xf8 (by decide) (by decide),fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startfef (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfef := by
  refine replay (form := regLogicForm) f.logic p (i := 0xfef) (raw := [0x48, 0x85, 0xDB])
    (Ops.pinnedfef (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨logicKnown (knownAt (pcAt 0xfef)),⟨logicKnown (knownAt (pcAt 0xfef)),
    .test_r64_r64 0x48 0xdb (by decide) (by decide),fun _ h => h⟩,
    oneFlag (bit := 6) (by decide) rfl⟩

private theorem startff2 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xff2 := by
  refine replay (form := jumpForm) f.jump p (i := 0xff2) (raw := [0x74, 0x03])
    (Ops.pinnedff2 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  exact ⟨(knownAt (pcAt 0xff2)),⟨.jcc8 4 3
    (by intro flag hf; cases flag <;> revert hf <;> decide) (fun _ => by rw [ip]; decide),fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startff4 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xff4 := by
  refine replay (form := movStoreForm) f.store p (i := 0xff4) (raw := [0x48, 0x89, 0x03])
    (Ops.pinnedff4 (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s ((AddrMode.base 3 .none).addr s (pcAt 0xff4 + 3)) 8 := rights
  exact ⟨(knownAt (pcAt 0xff4)),⟨0x48,0,.base 3 .none,
    (by decide), (by decide), (by decide), (by decide),rfl,⟨rfl,by rw [ip]; exact op.perms.2⟩,fun _ h => h⟩,
    dead (by decide) _⟩

private theorem startff7 (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xff7 := by
  exact alu f p (i := 0xff7) (raw := [0x48, 0x83, 0xC4, 0x10])
    (Ops.pinnedff7 (σ := Slot.Mem) (by decide)) (.add_r64_imm8 0x48 0xc4 16 (by decide) (by decide) (by decide))

private theorem startffb (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xffb := by
  refine replay (form := stackForm) f.stack p (i := 0xffb) (raw := [0x5B])
    (Ops.pinnedffb (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (stackPtr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xffb)),⟨.pop 0x5b (by decide) op.perms.1,rfl⟩,
    dead (by decide) _⟩

private theorem startffc (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xffc := by
  refine replay (form := stackForm) f.stack p (i := 0xffc) (raw := [0x41, 0x5E])
    (Ops.pinnedffc (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (stackPtr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xffc)),⟨.popRex 0x41 0x5e (by decide) (by decide) op.perms.1,rfl⟩,
    dead (by decide) _⟩

private theorem startffe (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xffe := by
  refine replay (form := stackForm) f.stack p (i := 0xffe) (raw := [0x5D])
    (Ops.pinnedffe (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (stackPtr s) 8 := rights
  exact ⟨(knownAt (pcAt 0xffe)),⟨.pop 0x5d (by decide) op.perms.1,rfl⟩,
    dead (by decide) _⟩

private theorem startfff (f : Forms) (p : Horizon r k t) : ExecutesSite r t 0xfff := by
  refine replay (form := retForm) f.ret p (i := 0xfff) (raw := [0xC3])
    (Ops.pinnedfff (σ := Slot.Mem) (by decide)) ?_
  intro s _ ip rights
  have op : OperandBytes s (stackPtr s) 8 ∧
      (stackTop s).toNat < memoryLimit Slot.Mem := rights
  exact ⟨(knownAt (pcAt 0xfff)),⟨rfl,⟨⟨rfl,op.1.perms.1⟩,op.2⟩,rfl⟩,
    dead (by decide) _⟩

theorem starts (f : Forms) (p : Horizon r k t) : Starts r t where
  atf77 := startf77 f p
  atf78 := startf78 f p
  atf7b := startf7b f p
  atf7d := startf7d f p
  atf7f := startf7f f p
  atf82 := startf82 f p
  atf87 := startf87 f p
  atf8e := startf8e f p
  atf8f := startf8f f p
  atf92 := startf92 f p
  atf94 := startf94 f p
  atf95 := startf95 f p
  atf99 := startf99 f p
  atf9c := startf9c f p
  atfa0 := startfa0 f p
  atfa3 := startfa3 f p
  atfa8 := startfa8 f p
  atfab := startfab f p
  atfae := startfae f p
  atfb1 := startfb1 f p
  atfb5 := startfb5 f p
  atfbd := startfbd f p
  atfc4 := startfc4 f p
  atfcb := startfcb f p
  atfcf := startfcf f p
  atfd6 := startfd6 f p
  atfda := startfda f p
  atfe0 := startfe0 f p
  atfe4 := startfe4 f p
  atfe6 := startfe6 f p
  atfe9 := startfe9 f p
  atfec := startfec f p
  atfef := startfef f p
  atff2 := startff2 f p
  atff4 := startff4 f p
  atff7 := startff7 f p
  atffb := startffb f p
  atffc := startffc f p
  atffe := startffe f p
  atfff := startfff f p

end WallTime

theorem wallTimeSitesOfForms (f : WallTime.Forms) : WallTimeSites := by
  intro r k t p _
  exact (WallTime.starts f p).range

end JobChannel.HTTPS.Agent.ServiceElf.Transport
