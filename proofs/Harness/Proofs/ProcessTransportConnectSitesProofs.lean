import Harness.Proofs.ProcessTransportConnectMoffs
import Harness.Proofs.ProcessTransportConnectSitesData
import Harness.Proofs.ProcessTransportConnectSitesControl
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotMulFormReg
import Harness.Proofs.ProcessSlotStoreMov

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Forms : Prop where
  stack : StackStep
  call : CallRelStep
  ret : RetStep
  move : RegMove.Transport
  loads : LoadForms
  stores : StoreSteps
  alu : RegAluSteps
  mul : MulRegStep
  logic : RegLogicSteps
  inc : WriteAluStep
  extend : ExtendSteps
  jump : JmpRel8Step
  branch : JccRel8Step
  longBranch : JccRel32Step
  cond : CondStep

open Kernel.Proofs.Direct.UserStepBus (MulRegInput)
variable {r : KernelRun} {k t i : Nat}

theorem multiply (p : Horizon r k t) (step : MulRegStep) (raw : List UInt8)
    (form : ∀ s : Slot.CPU, ∃ e, MulRegInput s raw e)
    (pin : Slice image i raw) (size : siteLength i = raw.length)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  obtain ⟨next,op⟩ := form s
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    op (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem Forms.setup (f : Forms) (p : Horizon r k t) : SetupSites r t where
  at27d := ConnectSites.stack (i := 0x27d) p f.stack [0x55] (fun s op => .push 0x55 (by decide)
      (show OperandBytes s (pushAddr s) 8 from op).perms.2)
      (Ops.pinned27d (σ := Slot.Mem) (by decide)) rfl (by decide)
  at27e := movReg p 0x48 0xe5 (by decide) (by decide)
      (Ops.pinned27e (σ := Slot.Mem) (by decide)) rfl (by decide)
  at281 := load p 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) (by decide) (by decide)
      (Ops.pinned281 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at285 := store p movStoreStep 0x48 (by decide) 0 (.rip 0x2f004) (by decide) (by decide) (by decide)
      (Ops.pinned285 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at28c := load p 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide)
      (Ops.pinned28c (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at28f := load p 0x48 (by decide) 1 (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide)
      (Ops.pinned28f (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at293 := store p movStoreStep 0x48 (by decide) 1 (.rip 0x2efee) (by decide) (by decide) (by decide)
      (Ops.pinned293 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at29a := store p movStoreStep 0x48 (by decide) 0 (.rip 0x2efdf) (by decide) (by decide) (by decide)
      (Ops.pinned29a (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at2a1 := ConnectSites.stack (i := 0x2a1) p f.stack [0x5d] (fun s op => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from op).perms.1)
      (Ops.pinned2a1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2a2 := ConnectSites.ret p f.ret (Ops.pinned2a2 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem Forms.seed (f : Forms) (p : Horizon r k t) : SeedSites r t where
  at2a3 := ConnectSites.stack (i := 0x2a3) p f.stack [0x55] (fun s op => .push 0x55 (by decide)
      (show OperandBytes s (pushAddr s) 8 from op).perms.2)
      (Ops.pinned2a3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2a4 := movReg p 0x48 0xe5 (by decide) (by decide)
      (Ops.pinned2a4 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2a7 := ConnectSites.stack (i := 0x2a7) p f.stack [0x41,0x57] (fun s op => .pushRex 0x41 0x57 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from op).perms.2)
      (Ops.pinned2a7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2a9 := ConnectSites.stack (i := 0x2a9) p f.stack [0x41,0x56] (fun s op => .pushRex 0x41 0x56 (by decide) (by decide)
      (show OperandBytes s (pushAddr s) 8 from op).perms.2)
      (Ops.pinned2a9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2ab := ConnectSites.stack (i := 0x2ab) p f.stack [0x53] (fun s op => .push 0x53 (by decide)
      (show OperandBytes s (pushAddr s) 8 from op).perms.2)
      (Ops.pinned2ab (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2ac := ConnectSites.stack (i := 0x2ac) p f.stack [0x50] (fun s op => .push 0x50 (by decide)
      (show OperandBytes s (pushAddr s) 8 from op).perms.2)
      (Ops.pinned2ac (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2ad := movReg p 0x48 0xfb (by decide) (by decide)
      (Ops.pinned2ad (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2b0 := ConnectSites.logic p f.logic [0x45,0x31,0xf6]
      (fun _ => ⟨_, .xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)⟩)
      (Ops.pinned2b0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2b3 := ConnectSites.move p f.move (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xe2)) (by decide) (by decide) (by decide))
      (Ops.pinned2b3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2b7 := ConnectSites.move p f.move (.mov_r32_imm32 0xbe (by decide) 0x6)
      (Ops.pinned2b7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2bc := ConnectSites.move p f.move (.mov_r32_imm32 0xb8 (by decide) 0x21)
      (Ops.pinned2bc (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2c1 := ConnectSites.logic p f.logic [0x31,0xd2]
      (fun _ => ⟨_, .xor_r32_r32 0xd2 (by decide)⟩)
      (Ops.pinned2c1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2c5 := arithmetic p f.alu (.cmp_r64_imm8 0x48 0xf8 0x6 (by decide) (by decide) (by decide))
      (Ops.pinned2c5 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2c9 := shortSeed p f.longBranch
  at2cf := seedPort p f.extend
  at2d3 := ConnectSites.logic p f.logic [0x66,0xc1,0xc0,0x08]
      (fun _ => ⟨_, .rol_r16_imm8 0xc0 0x8 (by decide) (by decide)⟩)
      (Ops.pinned2d3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2d7 := ConnectSites.move p f.move (.movzx_r32_r16 0xc8 (by decide))
      (Ops.pinned2d7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2da := ConnectSites.logic p f.logic [0xc1,0xe9,0x07]
      (fun _ => ⟨_, .shr_r32_imm8 0xe9 0x7 (by decide) (by decide)⟩)
      (Ops.pinned2da (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2dd := multiply p f.mul [0x69,0xc9,0x0d,0x02,0x00,0x00]
      (fun _ => ⟨_, .imulR32R32Imm32 0xc9 (by decide) 0x20d⟩)
      (Ops.pinned2dd (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2e3 := ConnectSites.logic p f.logic [0xc1,0xe9,0x10]
      (fun _ => ⟨_, .shr_r32_imm8 0xe9 0x10 (by decide) (by decide)⟩)
      (Ops.pinned2e3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2e6 := multiply p f.mul [0x69,0xc9,0x80,0x3e,0x00,0x00]
      (fun _ => ⟨_, .imulR32R32Imm32 0xc9 (by decide) 0x3e80⟩)
      (Ops.pinned2e6 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2ec := arithmetic p f.alu (.sub_r32_r32 0xc8 (by decide))
      (Ops.pinned2ec (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2ee := ConnectSites.logic p f.logic [0x0d,0x00,0xc0,0x00,0x00]
      (fun _ => ⟨_, .or_eax_imm32 0xc000⟩)
      (Ops.pinned2ee (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2f3 := narrowStore p f.stores
      (.mov_m16_r16 0 (.rip 0x2ef9e) (by decide) (by decide) (by decide))
      (Ops.pinned2f3 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at2fa := narrowLoad p f.loads
      (.r32Low 0 (.base 5 (.d8 0xe4)) (by decide) (by decide) (by decide))
      (Ops.pinned2fa (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at2fd := ConnectSites.logic p f.logic [0x0f,0xc8]
      (fun _ => ⟨_, .bswap_r32 0xc8 (by decide)⟩)
      (Ops.pinned2fd (σ := Slot.Mem) (by decide)) rfl (by decide)
  at2ff := narrowStore p f.stores
      (.mov_m32_r32_low 0 (.rip 0x2ef97) (by decide) (by decide) (by decide))
      (Ops.pinned2ff (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at305 := store p movStoreStep 0x4c (by decide) 6 (.rip 0x2ef94) (by decide) (by decide) (by decide)
      (Ops.pinned305 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at30c := store p movStoreStep 0x4c (by decide) 6 (.rip 0x2ef95) (by decide) (by decide) (by decide)
      (Ops.pinned30c (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at313 := store p movStoreStep 0x4c (by decide) 6 (.rip 0x2ef96) (by decide) (by decide) (by decide)
      (Ops.pinned313 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at31a := narrowStore p f.stores
      (.mov_m16_imm16 (.rip 0x2dce5) (by decide) (by decide) (by decide) 0x218)
      (Ops.pinned31a (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at323 := narrowStore p f.stores
      (.mov_m32_r32 0x44 (by decide) 6 (.rip 0x2ef8e) (by decide) (by decide) (by decide))
      (Ops.pinned323 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at32a := narrowStore p f.stores
      (.mov_m32_r32_low 0 (.rip 0x2ef8c) (by decide) (by decide) (by decide))
      (Ops.pinned32a (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at330 := narrowStore p f.stores
      (.mov_m32_r32_low 0 (.rip 0x2ef8a) (by decide) (by decide) (by decide))
      (Ops.pinned330 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at336 := narrowStore p f.stores
      (.mov_m32_imm32 (.rip 0x2ef84) (by decide) (by decide) (by decide) 0x1)
      (Ops.pinned336 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at340 := narrowStore p f.stores
      (.mov_m32_r32 0x44 (by decide) 6 (.rip 0x2ef81) (by decide) (by decide) (by decide))
      (Ops.pinned340 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at347 := narrowStore p f.stores
      (.mov_m64_imm32 0x48 (by decide) (.rip 0x2ef7e) (by decide) (by decide) (by decide) 0xbebc200)
      (Ops.pinned347 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)

theorem Forms.waitLoop (f : Forms) (p : Horizon r k t) : AwaitSites r t where
  at352 := ConnectSites.call p f.call 0xfffffe0d (Ops.pinned352 (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)
  at357 := multiply p f.mul [0x4c,0x69,0xfb,0x40,0x42,0x0f,0x00]
      (fun _ => ⟨_, .imulR64R64Imm32 0x4c (by decide) 0xfb (by decide) 0xf4240⟩)
      (Ops.pinned357 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at35e := arithmetic p f.alu (.add_r64_r64 0x49 0xc7 (by decide) (by decide))
      (Ops.pinned35e (σ := Slot.Mem) (by decide)) rfl (by decide)
  at361 := narrowLoad p f.loads
      (.r32Low 1 (.rip 0x2ef5d) (by decide) (by decide) (by decide))
      (Ops.pinned361 (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at367 := arithmetic p f.alu (.cmp_r32_imm8 0xf9 0x1 (by decide) (by decide))
      (Ops.pinned367 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at36a := ConnectSites.branch p f.branch 5 0x54 (Ops.pinned36a (σ := Slot.Mem) (by decide)) rfl
      (by decide) (by decide) (by decide)
  at36c := ConnectSites.call p f.call 0xfffffdf3 (Ops.pinned36c (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)
  at371 := arithmetic p f.alu (.cmp_r64_r64 0x4c 0xf8 (by decide) (by decide))
      (Ops.pinned371 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at374 := ConnectSites.branch p f.branch 3 0x56 (Ops.pinned374 (σ := Slot.Mem) (by decide)) rfl
      (by decide) (by decide) (by decide)
  at376 := movReg p 0x48 0xc3 (by decide) (by decide)
      (Ops.pinned376 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at379 := arithmetic p f.alu (.cmp_r64_r64 0x4c 0xf0 (by decide) (by decide))
      (Ops.pinned379 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at37c := ConnectSites.branch p f.branch 2 0x2e (Ops.pinned37c (σ := Slot.Mem) (by decide)) rfl
      (by decide) (by decide) (by decide)
  at37e := narrowLoad p f.loads
      (.r32Low 7 (.rip 0x2ef18) (by decide) (by decide) (by decide))
      (Ops.pinned37e (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at384 := ConnectSites.move p f.move (.mov_r32_imm32 0xbe (by decide) 0x2)
      (Ops.pinned384 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at389 := ConnectSites.logic p f.logic [0x31,0xd2]
      (fun _ => ⟨_, .xor_r32_r32 0xd2 (by decide)⟩)
      (Ops.pinned389 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at38b := ConnectSites.logic p f.logic [0x31,0xc9]
      (fun _ => ⟨_, .xor_r32_r32 0xc9 (by decide)⟩)
      (Ops.pinned38b (σ := Slot.Mem) (by decide)) rfl (by decide)
  at38d := ConnectSites.call p f.call 0x62 (Ops.pinned38d (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)
  at392 := test p f.logic [0x85,0xc0] (fun _ => .test_r32_r32 0xc0 (by decide))
      (Ops.pinned392 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at394 := ConnectSites.branch p f.branch 8 0x4e (Ops.pinned394 (σ := Slot.Mem) (by decide)) rfl
      (by decide) (by decide) (by decide)
  at396 := test p f.logic [0x4d,0x85,0xf6] (fun _ => .test_r64_r64 0x4d 0xf6 (by decide) (by decide))
      (Ops.pinned396 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at399 := ConnectSites.branch p f.branch 4 0x7 (Ops.pinned399 (σ := Slot.Mem) (by decide)) rfl
      (by decide) (by decide) (by decide)
  at39b := increment p f.inc
  at3a2 := arithmetic p f.alu (.add_r64_imm32 0x48 0xc3 0x3b9aca00 (by decide) (by decide) (by decide))
      (Ops.pinned3a2 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3a9 := movReg p 0x49 0xde (by decide) (by decide)
      (Ops.pinned3a9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3ac := ConnectSites.call p f.call 0x3ac (Ops.pinned3ac (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)

theorem Forms.finish (f : Forms) (p : Horizon r k t) : ExitSites r t where
  at3b1 := test p f.logic [0x85,0xc0] (fun _ => .test_r32_r32 0xc0 (by decide))
      (Ops.pinned3b1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3b3 := ConnectSites.branch p f.branch 9 0xac (Ops.pinned3b3 (σ := Slot.Mem) (by decide)) rfl
      (by decide) (by decide) (by decide)
  at3b5 := ConnectSites.jump p f.jump 0x2d (Ops.pinned3b5 (σ := Slot.Mem) (by decide)) rfl (by decide) (by decide)
  at3b7 := ConnectSites.move p f.move (.lea_r64 0x48 (by decide) 0 (.rip 0x26e1e) (by decide) (by decide) (by decide))
      (Ops.pinned3b7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3be := ConnectSites.jump p f.jump 0x13 (Ops.pinned3be (σ := Slot.Mem) (by decide)) rfl (by decide) (by decide)
  at3c0 := ConnectSites.logic p f.logic [0x31,0xc0]
      (fun _ => ⟨_, .xor_r32_r32 0xc0 (by decide)⟩)
      (Ops.pinned3c0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3c2 := arithmetic p f.alu (.cmp_r32_imm8 0xf9 0x2 (by decide) (by decide))
      (Ops.pinned3c2 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3c5 := setResult p f.cond
  at3c8 := arithmetic p f.alu (.neg_r32 0xd8 (by decide) (by decide))
      (Ops.pinned3c8 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3ca := ConnectSites.jump p f.jump 0x1d (Ops.pinned3ca (σ := Slot.Mem) (by decide)) rfl (by decide) (by decide)
  at3cc := ConnectSites.move p f.move (.lea_r64 0x48 (by decide) 0 (.rip 0x27249) (by decide) (by decide) (by decide))
      (Ops.pinned3cc (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3d3 := store p movStoreStep 0x48 (by decide) 0 (.rip 0x2dc26) (by decide) (by decide) (by decide)
      (Ops.pinned3d3 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at3da := narrowStore p f.stores
      (.mov_m32_imm32 (.rip 0x2eee0) (by decide) (by decide) (by decide) 0x4)
      (Ops.pinned3da (σ := Slot.Mem) (by decide)) rfl rfl rfl (by decide)
  at3e4 := ConnectSites.move p f.move (.mov_r32_imm32 0xb8 (by decide) 0xffffffff)
      (Ops.pinned3e4 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3e9 := arithmetic p f.alu (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      (Ops.pinned3e9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3ed := ConnectSites.stack (i := 0x3ed) p f.stack [0x5b] (fun s op => .pop 0x5b (by decide)
      (show OperandBytes s (stackPtr s) 8 from op).perms.1)
      (Ops.pinned3ed (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3ee := ConnectSites.stack (i := 0x3ee) p f.stack [0x41,0x5e] (fun s op => .popRex 0x41 0x5e (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from op).perms.1)
      (Ops.pinned3ee (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3f0 := ConnectSites.stack (i := 0x3f0) p f.stack [0x41,0x5f] (fun s op => .popRex 0x41 0x5f (by decide) (by decide)
      (show OperandBytes s (stackPtr s) 8 from op).perms.1)
      (Ops.pinned3f0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3f2 := ConnectSites.stack (i := 0x3f2) p f.stack [0x5d] (fun s op => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from op).perms.1)
      (Ops.pinned3f2 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at3f3 := ConnectSites.ret p f.ret (Ops.pinned3f3 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem profileLoad (p : Horizon r k t) (lin : BitVec 64)
    (pin : Slice image i (0x48 :: 0xa1 :: immBytes 64 lin))
    (canonical : LAM_Canonicalize_Effective_Address (BitVec.ofNat 64 lin.toNat) = .ok lin)
    (size : siteLength i = 10)
    (address : ∀ s : Slot.CPU, (siteAccess i).Mapped s i 10 → OperandBytes s lin 8)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin (by simp [size])
  subst bytes
  have data := address s h.operand
  have out := moffsStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    lin canonical (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code data.perms.1 h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem Forms.configure (f : Forms) (p : Horizon r k t) : ConfigureSites r t where
  at1519 := profileLoad p 0x10002d490 ServiceElf.mov1519 rfl rfl (fun _ h => h) (by decide)
  at1523 := ConnectSites.move p f.move (.lea_r64 0x4c (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (Ops.pinned1523 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at1527 := store p movStoreStep 0x49 (by decide) 0 (.base 15 (.d8 0x10)) (by decide) (by decide) (by decide)
      (Ops.pinned1527 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at152b := profileLoad p 0x10002d488 ServiceElf.mov152b rfl rfl (fun _ h => h) (by decide)
  at1535 := store p movStoreStep 0x49 (by decide) 0 (.base 15 (.d8 0x8)) (by decide) (by decide) (by decide)
      (Ops.pinned1535 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at1539 := profileLoad p 0x10002d480 ServiceElf.mov1539 rfl rfl (fun _ h => h) (by decide)
  at1543 := store p movStoreStep 0x49 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide)
      (Ops.pinned1543 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)
  at1546 := ConnectSites.move p f.move (.mov_r32_imm32 0xba (by decide) 0x6)
      (Ops.pinned1546 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at154b := movReg p 0x4c 0xff (by decide) (by decide)
      (Ops.pinned154b (σ := Slot.Mem) (by decide)) rfl (by decide)
  at154e := movReg p 0x4c 0xf6 (by decide) (by decide)
      (Ops.pinned154e (σ := Slot.Mem) (by decide)) rfl (by decide)
  at1551 := ConnectSites.call p f.call 0xffffeac9 (Ops.pinned1551 (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)
  at1556 := movReg p 0x4c 0xff (by decide) (by decide)
      (Ops.pinned1556 (σ := Slot.Mem) (by decide)) rfl (by decide)
  at1559 := ConnectSites.call p f.call 0xffffed1f (Ops.pinned1559 (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)
  at155e := ConnectSites.move p f.move (.mov_r32_imm32 0xbf (by decide) 0x2710)
      (Ops.pinned155e (σ := Slot.Mem) (by decide)) rfl (by decide)
  at1563 := ConnectSites.call p f.call 0xffffed3b (Ops.pinned1563 (σ := Slot.Mem) (by decide)) rfl rfl
      (by decide) (by decide)

theorem Forms.coverage (f : Forms) : ConnectSites := by
  intro r k t p _
  exact ranges (f.setup p) (f.seed p) (f.waitLoop p) (f.finish p) (f.configure p)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
