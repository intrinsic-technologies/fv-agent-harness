import Harness.Proofs.HighPC2100Forms
import Harness.Proofs.HighPC2100Response
import Harness.Proofs.HighPC2100Lines
import Harness.Proofs.ProcessSlotMulForms

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem part229e (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x229e 0x22af := by
  have s229e := High.covered (i := 0x229e) (b := 0x229f) (f := stackForm)
    (bytes := [0x55]) p rules.stack
    (Cert.push (fun _ h => .push 0x55 (by decide) h))
    (Ops.pinned229e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s229f := High.covered (i := 0x229f) (b := 0x22a2) (f := RegMove.form)
    (bytes := [0x48, 0x89, 0xe5]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
    (Ops.pinned229f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22a2 := High.covered (i := 0x22a2) (b := 0x22a4) (f := stackForm)
    (bytes := [0x41, 0x57]) p rules.stack
    (Cert.push (fun _ h => .pushRex 0x41 0x57 (by decide) (by decide) h))
    (Ops.pinned22a2 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22a4 := High.covered (i := 0x22a4) (b := 0x22a6) (f := stackForm)
    (bytes := [0x41, 0x56]) p rules.stack
    (Cert.push (fun _ h => .pushRex 0x41 0x56 (by decide) (by decide) h))
    (Ops.pinned22a4 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22a6 := High.covered (i := 0x22a6) (b := 0x22a8) (f := stackForm)
    (bytes := [0x41, 0x54]) p rules.stack
    (Cert.push (fun _ h => .pushRex 0x41 0x54 (by decide) (by decide) h))
    (Ops.pinned22a6 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22a8 := High.covered (i := 0x22a8) (b := 0x22a9) (f := stackForm)
    (bytes := [0x53]) p rules.stack
    (Cert.push (fun _ h => .push 0x53 (by decide) h))
    (Ops.pinned22a8 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22a9 := High.covered (i := 0x22a9) (b := 0x22ac) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xe4]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)))
    (Ops.pinned22a9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22ac := High.covered (i := 0x22ac) (b := 0x22af) (f := ReadAlu.Form)
    (bytes := [0x80, 0x3f, 0x00]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 7 .none).addr s (offsetBy (pcAt 0x22ac) 3)) 1 := op
      refine ⟨(liveOut 0x22ac).getLsbD, ⟨_, _, _, _, .cmp_m8_imm8 (.base 7 .none) (by decide) (by decide) (by decide) 0x0,
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.zf rfl).project (by decide))
    (Ops.pinned22ac (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s229e s229f) (SiteRange.join s22a2 s22a4)) (SiteRange.join (SiteRange.join s22a6 s22a8) (SiteRange.join s22a9 s22ac))

private theorem part22af (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x22af 0x22cc := by
  have s22af := High.covered (i := 0x22af) (b := 0x22b5) (f := jumpForm)
    (bytes := [0x0f, 0x84, 0x84, 0x00, 0x00, 0x00]) p rules.jump
    (Cert.jump (fun _ ip => .jcc32 4 0x84
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned22af (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22b5 := High.covered (i := 0x22b5) (b := 0x22b8) (f := RegMove.form)
    (bytes := [0x48, 0x89, 0xd3]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xd3 (by decide) (by decide)))
    (Ops.pinned22b5 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22b8 := High.covered (i := 0x22b8) (b := 0x22bb) (f := RegMove.form)
    (bytes := [0x41, 0x89, 0xf6]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x41 0xf6 (by decide) (by decide)))
    (Ops.pinned22b8 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22bb := High.covered (i := 0x22bb) (b := 0x22be) (f := RegMove.form)
    (bytes := [0x49, 0x89, 0xff]) p rules.move
    (Cert.move (.mov_r64_r64 0x49 0xff (by decide) (by decide)))
    (Ops.pinned22bb (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22be := High.covered (i := 0x22be) (b := 0x22c3) (f := callForm)
    (bytes := [0xe8, 0x05, 0xde, 0xff, 0xff]) p rules.call
    (Cert.call 0xffffde05)
    (Ops.pinned22be (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22c3 := High.covered (i := 0x22c3) (b := 0x22c7) (f := regAluForm)
    (bytes := [0x48, 0x83, 0xf8, 0x0a]) p rules.alu
    (Cert.alu (.cmp_r64_imm8 0x48 0xf8 0xa (by decide) (by decide) (by decide)))
    (Ops.pinned22c3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22c7 := High.covered (i := 0x22c7) (b := 0x22c9) (f := jumpForm)
    (bytes := [0x77, 0x70]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 7 0x70
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned22c7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22c9 := High.covered (i := 0x22c9) (b := 0x22cc) (f := loadForm)
    (bytes := [0x41, 0x8a, 0x07]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 15 .none).addr s (offsetBy (pcAt 0x22c9) 3)) 1 := op
      exact ⟨_, ⟨_, _, _, _, _, .r8Rex 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x22c9)⟩)
    (Ops.pinned22c9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s22af s22b5) (SiteRange.join s22b8 s22bb)) (SiteRange.join (SiteRange.join s22be s22c3) (SiteRange.join s22c7 s22c9))

private theorem part22cc (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x22cc 0x22e3 := by
  have s22cc := High.covered (i := 0x22cc) (b := 0x22ce) (f := regLogicForm)
    (bytes := [0x84, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))
    (Ops.pinned22cc (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22ce := High.covered (i := 0x22ce) (b := 0x22d0) (f := jumpForm)
    (bytes := [0x74, 0x5a]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 4 0x5a
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned22ce (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22d0 := High.covered (i := 0x22d0) (b := 0x22d3) (f := regAluForm)
    (bytes := [0x49, 0xff, 0xc7]) p rules.alu
    (Cert.inc (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)))
    (Ops.pinned22d0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22d3 := High.covered (i := 0x22d3) (b := 0x22d8) (f := RegMove.form)
    (bytes := [0xb9, 0x10, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xb9 (by decide) 0x10))
    (Ops.pinned22d3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22d8 := High.covered (i := 0x22d8) (b := 0x22da) (f := regLogicForm)
    (bytes := [0x31, 0xff]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xff (by decide)))
    (Ops.pinned22d8 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22da := High.covered (i := 0x22da) (b := 0x22dd) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xe4]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)))
    (Ops.pinned22da (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22dd := High.covered (i := 0x22dd) (b := 0x22e0) (f := RegMove.form)
    (bytes := [0x0f, 0xbe, 0xc0]) p rules.move
    (Cert.move (.movsx_r32_r8 0xc0 (by decide) (by decide)))
    (Ops.pinned22dd (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22e0 := High.covered (i := 0x22e0) (b := 0x22e3) (f := RegMove.form)
    (bytes := [0x8d, 0x50, 0xbf]) p rules.move
    (Cert.move (.lea_r32 2 (.base 0 (.d8 0xbf)) (by decide) (by decide) (by decide)))
    (Ops.pinned22e0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s22cc s22ce) (SiteRange.join s22d0 s22d3)) (SiteRange.join (SiteRange.join s22d8 s22da) (SiteRange.join s22dd s22e0))

private theorem part22e3 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x22e3 0x22fb := by
  have s22e3 := High.covered (i := 0x22e3) (b := 0x22e6) (f := RegMove.form)
    (bytes := [0x8d, 0x70, 0x20]) p rules.move
    (Cert.move (.lea_r32 6 (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide)))
    (Ops.pinned22e3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22e6 := High.covered (i := 0x22e6) (b := 0x22e9) (f := regAluForm)
    (bytes := [0x83, 0xfa, 0x1a]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xfa 0x1a (by decide) (by decide)))
    (Ops.pinned22e6 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22e9 := High.covered (i := 0x22e9) (b := 0x22ec) (f := condForm)
    (bytes := [0x0f, 0x43, 0xf0]) p rules.cond
    (Cert.cond 3 (.cmov32 0xf0 (by decide)))
    (Ops.pinned22e9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22ec := High.covered (i := 0x22ec) (b := 0x22ef) (f := RegMove.form)
    (bytes := [0x8d, 0x46, 0xd0]) p rules.move
    (Cert.move (.lea_r32 0 (.base 6 (.d8 0xd0)) (by decide) (by decide) (by decide)))
    (Ops.pinned22ec (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22ef := High.covered (i := 0x22ef) (b := 0x22f2) (f := RegMove.form)
    (bytes := [0x8d, 0x56, 0x9f]) p rules.move
    (Cert.move (.lea_r32 2 (.base 6 (.d8 0x9f)) (by decide) (by decide) (by decide)))
    (Ops.pinned22ef (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22f2 := High.covered (i := 0x22f2) (b := 0x22f5) (f := regAluForm)
    (bytes := [0x83, 0xc6, 0xa9]) p rules.alu
    (Cert.alu (.add_r32_imm8 0xc6 0xa9 (by decide) (by decide)))
    (Ops.pinned22f2 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22f5 := High.covered (i := 0x22f5) (b := 0x22f8) (f := regAluForm)
    (bytes := [0x83, 0xfa, 0x06]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xfa 0x6 (by decide) (by decide)))
    (Ops.pinned22f5 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22f8 := High.covered (i := 0x22f8) (b := 0x22fb) (f := condForm)
    (bytes := [0x0f, 0x43, 0xf1]) p rules.cond
    (Cert.cond 3 (.cmov32 0xf1 (by decide)))
    (Ops.pinned22f8 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s22e3 s22e6) (SiteRange.join s22e9 s22ec)) (SiteRange.join (SiteRange.join s22ef s22f2) (SiteRange.join s22f5 s22f8))

private theorem part22fb (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x22fb 0x2312 := by
  have s22fb := High.covered (i := 0x22fb) (b := 0x22fe) (f := regAluForm)
    (bytes := [0x83, 0xf8, 0x0a]) p rules.alu
    (Cert.alu (.cmp_r32_imm8 0xf8 0xa (by decide) (by decide)))
    (Ops.pinned22fb (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s22fe := High.covered (i := 0x22fe) (b := 0x2301) (f := condForm)
    (bytes := [0x0f, 0x42, 0xf0]) p rules.cond
    (Cert.cond 2 (.cmov32 0xf0 (by decide)))
    (Ops.pinned22fe (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2301 := High.covered (i := 0x2301) (b := 0x2304) (f := regAluForm)
    (bytes := [0x44, 0x39, 0xf6]) p rules.alu
    (Cert.alu (.cmp_r32_r32_rex 0x44 0xf6 (by decide) (by decide)))
    (Ops.pinned2301 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2304 := High.covered (i := 0x2304) (b := 0x2306) (f := jumpForm)
    (bytes := [0x73, 0x30]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 3 0x30
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2304 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2306 := High.covered (i := 0x2306) (b := 0x230b) (f := RegMove.form)
    (bytes := [0xb8, 0x00, 0x00, 0x40, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xb8 (by decide) 0x400000))
    (Ops.pinned2306 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s230b := High.covered (i := 0x230b) (b := 0x230d) (f := regAluForm)
    (bytes := [0x29, 0xf0]) p rules.alu
    (Cert.alu (.sub_r32_r32 0xf0 (by decide)))
    (Ops.pinned230b (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s230d := High.covered (i := 0x230d) (b := 0x230f) (f := regLogicForm)
    (bytes := [0x31, 0xd2]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xd2 (by decide)))
    (Ops.pinned230d (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s230f := High.covered (i := 0x230f) (b := 0x2312) (f := mulRegForm)
    (bytes := [0x41, 0xf7, 0xf6]) p mulRegTransport
    (by
      intro s _ _ op
      rw [divideSite.1] at op
      exact ⟨_, ⟨_, .divR32Rex 0x41 0xf6 (by decide) (by decide) (by decide) op, rfl⟩,
        (FlagSet.empty _).project (by decide)⟩)
    (Ops.pinned230f (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s22fb s22fe) (SiteRange.join s2301 s2304)) (SiteRange.join (SiteRange.join s2306 s230b) (SiteRange.join s230d s230f))

private theorem part2312 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2312 0x2326 := by
  have s2312 := High.covered (i := 0x2312) (b := 0x2314) (f := regAluForm)
    (bytes := [0x39, 0xc7]) p rules.alu
    (Cert.alu (.cmp_r32_r32 0xc7 (by decide)))
    (Ops.pinned2312 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2314 := High.covered (i := 0x2314) (b := 0x2316) (f := jumpForm)
    (bytes := [0x77, 0x23]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 7 0x23
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2314 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2316 := High.covered (i := 0x2316) (b := 0x231a) (f := mulRegForm)
    (bytes := [0x41, 0x0f, 0xaf, 0xfe]) p mulRegTransport
    (by
      intro s _ _ _
      exact ⟨_, ⟨_, .imulR32R32Rex 0x41 (by decide) 0xfe (by decide), rfl⟩, (FlagSet.empty _).project (by decide)⟩)
    (Ops.pinned2316 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s231a := High.covered (i := 0x231a) (b := 0x231c) (f := regAluForm)
    (bytes := [0x01, 0xfe]) p rules.alu
    (Cert.alu (.add_r32_r32 0xfe (by decide)))
    (Ops.pinned231a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s231c := High.covered (i := 0x231c) (b := 0x231f) (f := loadForm)
    (bytes := [0x41, 0x8a, 0x07]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 15 .none).addr s (offsetBy (pcAt 0x231c) 3)) 1 := op
      exact ⟨_, ⟨_, _, _, _, _, .r8Rex 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x231c)⟩)
    (Ops.pinned231c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s231f := High.covered (i := 0x231f) (b := 0x2322) (f := regAluForm)
    (bytes := [0x49, 0xff, 0xc7]) p rules.alu
    (Cert.inc (.inc_r64 0x49 0xc7 (by decide) (by decide) (by decide)))
    (Ops.pinned231f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2322 := High.covered (i := 0x2322) (b := 0x2324) (f := RegMove.form)
    (bytes := [0x89, 0xf7]) p rules.move
    (Cert.move (.mov_r32_r32 0xf7 (by decide)))
    (Ops.pinned2322 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2324 := High.covered (i := 0x2324) (b := 0x2326) (f := regLogicForm)
    (bytes := [0x84, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))
    (Ops.pinned2324 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2312 s2314) (SiteRange.join s2316 s231a)) (SiteRange.join (SiteRange.join s231c s231f) (SiteRange.join s2322 s2324))

private theorem part2326 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2326 0x233c := by
  have s2326 := High.covered (i := 0x2326) (b := 0x2328) (f := jumpForm)
    (bytes := [0x75, 0xb5]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 5 0xb5
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2326 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2328 := High.covered (i := 0x2328) (b := 0x232a) (f := jumpForm)
    (bytes := [0xeb, 0x02]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x2 (by rw [ip]; decide)))
    (Ops.pinned2328 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s232a := High.covered (i := 0x232a) (b := 0x232c) (f := regLogicForm)
    (bytes := [0x31, 0xf6]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xf6 (by decide)))
    (Ops.pinned232a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s232c := High.covered (i := 0x232c) (b := 0x232e) (f := storeForm)
    (bytes := [0x89, 0x33]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.base 3 .none).addr s (offsetBy (pcAt 0x232c) 2)) 4 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m32_r32_low 6 (.base 3 .none) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x232c)⟩)
    (Ops.pinned232c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s232e := High.covered (i := 0x232e) (b := 0x2334) (f := RegMove.form)
    (bytes := [0x41, 0xbc, 0x01, 0x00, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32_rex 0x41 0xbc (by decide) (by decide) 0x1))
    (Ops.pinned232e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2334 := High.covered (i := 0x2334) (b := 0x2336) (f := jumpForm)
    (bytes := [0xeb, 0x03]) p rules.jump
    (Cert.jump (fun _ ip => .jmp8 0x3 (by rw [ip]; decide)))
    (Ops.pinned2334 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2336 := High.covered (i := 0x2336) (b := 0x2339) (f := regLogicForm)
    (bytes := [0x45, 0x31, 0xe4]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32_rex 0x45 0xe4 (by decide) (by decide)))
    (Ops.pinned2336 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2339 := High.covered (i := 0x2339) (b := 0x233c) (f := RegMove.form)
    (bytes := [0x44, 0x89, 0xe0]) p rules.move
    (Cert.move (.mov_r32_r32_rex 0x44 0xe0 (by decide) (by decide)))
    (Ops.pinned2339 (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2326 s2328) (SiteRange.join s232a s232c)) (SiteRange.join (SiteRange.join s232e s2334) (SiteRange.join s2336 s2339))

private theorem part233c (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x233c 0x2351 := by
  have s233c := High.covered (i := 0x233c) (b := 0x233d) (f := stackForm)
    (bytes := [0x5b]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5b (by decide) h))
    (Ops.pinned233c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s233d := High.covered (i := 0x233d) (b := 0x233f) (f := stackForm)
    (bytes := [0x41, 0x5c]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5c (by decide) (by decide) h))
    (Ops.pinned233d (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s233f := High.covered (i := 0x233f) (b := 0x2341) (f := stackForm)
    (bytes := [0x41, 0x5e]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5e (by decide) (by decide) h))
    (Ops.pinned233f (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2341 := High.covered (i := 0x2341) (b := 0x2343) (f := stackForm)
    (bytes := [0x41, 0x5f]) p rules.stack
    (Cert.pop (fun _ h => .popRex 0x41 0x5f (by decide) (by decide) h))
    (Ops.pinned2341 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2343 := High.covered (i := 0x2343) (b := 0x2344) (f := stackForm)
    (bytes := [0x5d]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5d (by decide) h))
    (Ops.pinned2343 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2344 := High.covered (i := 0x2344) (b := 0x2345) (f := retForm)
    (bytes := [0xc3]) p rules.ret
    (Cert.ret (i := 0x2344))
    (Ops.pinned2344 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2345 := High.covered (i := 0x2345) (b := 0x234b) (f := loadForm)
    (bytes := [0x8b, 0x05, 0x31, 0x23, 0x16, 0x00]) p rules.load
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x162331).addr s (offsetBy (pcAt 0x2345) 6)) 4 := op
      exact ⟨_, ⟨_, _, _, _, _, .r32Low 0 (.rip 0x162331) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, rfl⟩, Cert.preserve (i := 0x2345)⟩)
    (Ops.pinned2345 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s234b := High.covered (i := 0x234b) (b := 0x2351) (f := ReadAlu.Form)
    (bytes := [0x3b, 0x05, 0x2f, 0x23, 0x16, 0x00]) p rules.readAlu
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x16232f).addr s (offsetBy (pcAt 0x234b) 6)) 4 := op
      refine ⟨(liveOut 0x234b).getLsbD, ⟨_, _, _, _, .cmp_r32_m32 0 (.rip 0x16232f) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.1⟩, ?_⟩, fun _ h => h⟩
      exact (FlagSet.zf rfl).project (by decide))
    (Ops.pinned234b (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s233c s233d) (SiteRange.join s233f s2341)) (SiteRange.join (SiteRange.join s2343 s2344) (SiteRange.join s2345 s234b))

private theorem part2351 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2351 0x2373 := by
  have s2351 := High.covered (i := 0x2351) (b := 0x2353) (f := jumpForm)
    (bytes := [0x75, 0x31]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 5 0x31
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned2351 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2353 := High.covered (i := 0x2353) (b := 0x2354) (f := stackForm)
    (bytes := [0x55]) p rules.stack
    (Cert.push (fun _ h => .push 0x55 (by decide) h))
    (Ops.pinned2353 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2354 := High.covered (i := 0x2354) (b := 0x2357) (f := RegMove.form)
    (bytes := [0x48, 0x89, 0xe5]) p rules.move
    (Cert.move (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
    (Ops.pinned2354 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2357 := High.covered (i := 0x2357) (b := 0x235e) (f := RegMove.form)
    (bytes := [0x48, 0x8d, 0x3d, 0x1e, 0xe3, 0x15, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 7 (.rip 0x15e31e) (by decide) (by decide) (by decide)))
    (Ops.pinned2357 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s235e := High.covered (i := 0x235e) (b := 0x2363) (f := RegMove.form)
    (bytes := [0xbe, 0x00, 0x40, 0x00, 0x00]) p rules.move
    (Cert.move (.mov_r32_imm32 0xbe (by decide) 0x4000))
    (Ops.pinned235e (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2363 := High.covered (i := 0x2363) (b := 0x2368) (f := callForm)
    (bytes := [0xe8, 0x25, 0xf4, 0xff, 0xff]) p rules.call
    (Cert.call 0xfffff425)
    (Ops.pinned2363 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2368 := High.covered (i := 0x2368) (b := 0x236e) (f := RegMove.form)
    (bytes := [0x8d, 0x90, 0xff, 0xbf, 0xff, 0xff]) p rules.move
    (Cert.move (.lea_r32 2 (.base 0 (.d32 0xffffbfff)) (by decide) (by decide) (by decide)))
    (Ops.pinned2368 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s236e := High.covered (i := 0x236e) (b := 0x2373) (f := RegMove.form)
    (bytes := [0xb9, 0xff, 0xff, 0xff, 0xff]) p rules.move
    (Cert.move (.mov_r32_imm32 0xb9 (by decide) 0xffffffff))
    (Ops.pinned236e (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2351 s2353) (SiteRange.join s2354 s2357)) (SiteRange.join (SiteRange.join s235e s2363) (SiteRange.join s2368 s236e))

private theorem part2373 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2373 0x2394 := by
  have s2373 := High.covered (i := 0x2373) (b := 0x2379) (f := regAluForm)
    (bytes := [0x81, 0xfa, 0x00, 0xc0, 0xff, 0xff]) p rules.alu
    (Cert.alu (.cmp_r32_imm32 0xfa 0xffffc000 (by decide) (by decide)))
    (Ops.pinned2373 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2379 := High.covered (i := 0x2379) (b := 0x237a) (f := stackForm)
    (bytes := [0x5d]) p rules.stack
    (Cert.pop (fun _ h => .pop 0x5d (by decide) h))
    (Ops.pinned2379 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s237a := High.covered (i := 0x237a) (b := 0x237c) (f := jumpForm)
    (bytes := [0x72, 0x1e]) p rules.jump
    (Cert.jump (fun _ ip => .jcc8 2 0x1e
      (by intro f hf; cases f <;> revert hf <;> decide) (fun _ => by rw [ip]; decide)))
    (Ops.pinned237a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s237c := High.covered (i := 0x237c) (b := 0x2382) (f := storeForm)
    (bytes := [0x89, 0x05, 0xfe, 0x22, 0x16, 0x00]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x1622fe).addr s (offsetBy (pcAt 0x237c) 6)) 4 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m32_r32_low 0 (.rip 0x1622fe) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x237c)⟩)
    (Ops.pinned237c (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2382 := High.covered (i := 0x2382) (b := 0x2384) (f := regLogicForm)
    (bytes := [0x31, 0xc0]) p rules.logic
    (Cert.logic (fun _ => .xor_r32_r32 0xc0 (by decide)))
    (Ops.pinned2382 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2384 := High.covered (i := 0x2384) (b := 0x2387) (f := RegMove.form)
    (bytes := [0x8d, 0x48, 0x01]) p rules.move
    (Cert.move (.lea_r32 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)))
    (Ops.pinned2384 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2387 := High.covered (i := 0x2387) (b := 0x238d) (f := storeForm)
    (bytes := [0x89, 0x0d, 0xef, 0x22, 0x16, 0x00]) p rules.store
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.rip 0x1622ef).addr s (offsetBy (pcAt 0x2387) 6)) 4 := op
      exact ⟨_, ⟨_, _, _, _, .mov_m32_r32_low 1 (.rip 0x1622ef) (by decide) (by decide) (by decide),
        ⟨rfl, by rw [ip]; exact data.perms.2⟩, rfl⟩, Cert.preserve (i := 0x2387)⟩)
    (Ops.pinned2387 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s238d := High.covered (i := 0x238d) (b := 0x2394) (f := RegMove.form)
    (bytes := [0x48, 0x8d, 0x0d, 0xe8, 0xe2, 0x15, 0x00]) p rules.move
    (Cert.move (.lea_r64 0x48 (by decide) 1 (.rip 0x15e2e8) (by decide) (by decide) (by decide)))
    (Ops.pinned238d (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join (SiteRange.join s2373 s2379) (SiteRange.join s237a s237c)) (SiteRange.join (SiteRange.join s2382 s2384) (SiteRange.join s2387 s238d))

private theorem part2394 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2394 0x23aa := by
  have s2394 := High.covered (i := 0x2394) (b := 0x2396) (f := RegMove.form)
    (bytes := [0x89, 0xc0]) p rules.move
    (Cert.move (.mov_r32_r32 0xc0 (by decide)))
    (Ops.pinned2394 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s2396 := High.covered (i := 0x2396) (b := 0x239a) (f := extendForm)
    (bytes := [0x0f, 0xb6, 0x0c, 0x08]) p rules.extend
    (by
      intro s _ ip op
      letI : Bindings := JobChannel.Broker.Linked.Binary.Slot3.profile
      have data : OperandBytes s ((AddrMode.sib 0 (some 1) 0 .none).addr s (offsetBy (pcAt 0x2396) 4)) 1 := op
      exact ⟨knownAt (pcAt 0x2396), ⟨fun _ h => h, 1, (.sib 0 (some 1) 0 .none), 1, by decide,
        .plain 0xb6 1 (by decide) rfl rfl, by rw [ip]; exact data.span⟩, Cert.preserve (i := 0x2396)⟩)
    (Ops.pinned2396 (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s239a := High.covered (i := 0x239a) (b := 0x239c) (f := RegMove.form)
    (bytes := [0x89, 0xc8]) p rules.move
    (Cert.move (.mov_r32_r32 0xc8 (by decide)))
    (Ops.pinned239a (σ := Slot.Mem) (by decide)) rfl (by decide)
  have s239c := High.covered (i := 0x239c) (b := 0x23aa) (f := retForm)
    (bytes := [0xc3]) p rules.ret
    (Cert.ret (i := 0x239c))
    (Ops.pinned239c (σ := Slot.Mem) (by decide)) rfl (by decide)
  exact SiteRange.join (SiteRange.join s2394 s2396) (SiteRange.join s239a s239c)

theorem tailRange (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x229e 0x23aa :=
  SiteRange.join
    (SiteRange.join
    (SiteRange.join (part229e rules p) (part22af rules p))
    (SiteRange.join (part22cc rules p)
    (SiteRange.join (part22e3 rules p) (part22fb rules p))))
    (SiteRange.join
    (SiteRange.join (part2312 rules p)
    (SiteRange.join (part2326 rules p) (part233c rules p)))
    (SiteRange.join (part2351 rules p)
    (SiteRange.join (part2373 rules p) (part2394 rules p))))

theorem sitesOfFamilies (rules : Families) : Sites := by
  intro r k t p _
  have first : SiteRange r t 0x2100 0x2101 := SiteRange.empty (by decide)
  exact first.join ((responseRange rules p).join ((linesRange rules p).join (tailRange rules p)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
