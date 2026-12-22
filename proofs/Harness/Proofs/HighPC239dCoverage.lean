import Harness.Proofs.HighPC239dSpec
import Harness.Proofs.HighPC239dForms
import Harness.Proofs.ServiceElfOpsHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC239d
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

private theorem one (p : Horizon r k t) (i b : Nat) (raw : List UInt8)
    {f : FormFamily} (rule : SlotTransportFor f)
    (cert : High.Supports f i raw) (pin : Slice image i raw)
    (len : siteLength i = raw.length := by rfl)
    (gap : ∀ d : Fin (b - (i+1)), siteLength (i+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t i b :=
  High.covered p rule cert pin len gap

private theorem range23aa (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x23aa 0x23e9 :=
  SiteRange.join
    (one p 0x23aa 0x23ab [0x55] rules.stack
      (Cert.stack (i := 0x23aa) (fun _ w => .push 0x55 (by decide) w))
      (Ops.pinned23aa (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23ab 0x23ae [0x48, 0x89, 0xe5] rules.move
      (Cert.move (i := 0x23ab) (.mov_r64_r64 0x48 0xe5 (by decide) (by decide)))
      (Ops.pinned23ab (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23ae 0x23b0 [0x41, 0x57] rules.stack
      (Cert.stack (i := 0x23ae) (fun _ w => .pushRex 0x41 0x57 (by decide) (by decide) w))
      (Ops.pinned23ae (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23b0 0x23b2 [0x41, 0x56] rules.stack
      (Cert.stack (i := 0x23b0) (fun _ w => .pushRex 0x41 0x56 (by decide) (by decide) w))
      (Ops.pinned23b0 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23b2 0x23b4 [0x41, 0x55] rules.stack
      (Cert.stack (i := 0x23b2) (fun _ w => .pushRex 0x41 0x55 (by decide) (by decide) w))
      (Ops.pinned23b2 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23b4 0x23b6 [0x41, 0x54] rules.stack
      (Cert.stack (i := 0x23b4) (fun _ w => .pushRex 0x41 0x54 (by decide) (by decide) w))
      (Ops.pinned23b4 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23b6 0x23b7 [0x53] rules.stack
      (Cert.stack (i := 0x23b6) (fun _ w => .push 0x53 (by decide) w))
      (Ops.pinned23b6 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23b7 0x23bb [0x48, 0x83, 0xec, 0x48] rules.alu
      (Cert.alu (i := 0x23b7) (.sub_r64_imm8 0x48 0xec 0x48 (by decide) (by decide) (by decide)))
      (Ops.pinned23b7 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23bb 0x23be [0x41, 0x89, 0xf6] rules.move
      (Cert.move (i := 0x23bb) (.mov_r32_r32_rex 0x41 0xf6 (by decide) (by decide)))
      (Ops.pinned23bb (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23be 0x23c4 [0x8b, 0x1d, 0xd0, 0x42, 0x16, 0x00] rules.load
      (Cert.load (i := 0x23be) (.r32Low 3 (.rip 0x1642d0) (by decide) (by decide) (by decide)))
      (Ops.pinned23be (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23c4 0x23ca [0xf7, 0xc3, 0xfd, 0xff, 0xff, 0xff] rules.logic
      (Cert.logic (i := 0x23c4) (fun _ => .test_r32_imm32 0xc3 0xfffffffd (by decide) (by decide)))
      (Ops.pinned23c4 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23ca 0x23cd [0x0f, 0x94, 0xc0] rules.cond
      (Cert.setEqual)
      (Ops.pinned23ca (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23cd 0x23d7 [0xc7, 0x05, 0xbd, 0x42, 0x16, 0x00, 0x04, 0x00, 0x00, 0x00] rules.store
      (Cert.store (i := 0x23cd) (.mov_m32_imm32 (.rip 0x1642bd) (by decide) (by decide) (by decide) 0x4))
      (Ops.pinned23cd (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23d7 0x23db [0x41, 0x8d, 0x4e, 0xff] rules.move
      (Cert.move (i := 0x23d7) (.lea_r32_rex 0x41 (by decide) 1 (.base 14 (.d8 0xff)) (by decide) (by decide) (by decide)))
      (Ops.pinned23d7 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23db 0x23dd [0x31, 0xd2] rules.logic
      (Cert.logic (i := 0x23db) (fun _ => .xor_r32_r32 0xd2 (by decide)))
      (Ops.pinned23db (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23dd 0x23e3 [0x41, 0xbd, 0x00, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x23dd) (.mov_r32_imm32_rex 0x41 0xbd (by decide) (by decide) 0x0))
      (Ops.pinned23dd (σ := Slot.Mem) (by decide)))
    (one p 0x23e3 0x23e9 [0x81, 0xf9, 0xff, 0xff, 0x1f, 0x00] rules.alu
      (Cert.alu (i := 0x23e3) (.cmp_r32_imm32 0xf9 0x1fffff (by decide) (by decide)))
      (Ops.pinned23e3 (σ := Slot.Mem) (by decide)))

private theorem range23e9 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x23e9 0x2412 :=
  SiteRange.join
    (one p 0x23e9 0x23ef [0x0f, 0x87, 0x8d, 0x04, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x23e9) 7 0x48d)
      (Ops.pinned23e9 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23ef 0x23f1 [0x84, 0xc0] rules.logic
      (Cert.logic (i := 0x23ef) (fun _ => .test_r8_r8 0xc0 (by decide) (by decide) (by decide)))
      (Ops.pinned23ef (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23f1 0x23f7 [0x0f, 0x84, 0x85, 0x04, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x23f1) 4 0x485)
      (Ops.pinned23f1 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23f7 0x23fa [0x49, 0x89, 0xfc] rules.move
      (Cert.move (i := 0x23f7) (.mov_r64_r64 0x49 0xfc (by decide) (by decide)))
      (Ops.pinned23f7 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23fa 0x23fd [0x44, 0x89, 0xf6] rules.move
      (Cert.move (i := 0x23fa) (.mov_r32_r32_rex 0x44 0xf6 (by decide) (by decide)))
      (Ops.pinned23fa (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x23fd 0x2402 [0xe8, 0x5e, 0x05, 0x00, 0x00] rules.call
      (Cert.call (i := 0x23fd) 0x55e)
      (Ops.pinned23fd (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2402 0x2404 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x2402) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned2402 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2404 0x240a [0x0f, 0x84, 0x6d, 0x04, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2404) 4 0x46d)
      (Ops.pinned2404 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x240a 0x240c [0x85, 0xdb] rules.logic
      (Cert.logic (i := 0x240a) (fun _ => .test_r32_r32 0xdb (by decide)))
      (Ops.pinned240a (σ := Slot.Mem) (by decide)))
    (one p 0x240c 0x2412 [0x0f, 0x84, 0xce, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x240c) 4 0x3ce)
      (Ops.pinned240c (σ := Slot.Mem) (by decide)))

private theorem range2412 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2412 0x2455 :=
  SiteRange.join
    (one p 0x2412 0x2419 [0x44, 0x8b, 0x2d, 0x87, 0x42, 0x36, 0x00] rules.load
      (Cert.load (i := 0x2412) (.r32Rex 0x44 (by decide) 5 (.rip 0x364287) (by decide) (by decide) (by decide)))
      (Ops.pinned2412 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2419 0x241c [0x45, 0x39, 0xee] rules.alu
      (Cert.alu (i := 0x2419) (.cmp_r32_r32_rex 0x45 0xee (by decide) (by decide)))
      (Ops.pinned2419 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x241c 0x2422 [0x0f, 0x82, 0x55, 0x04, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x241c) 2 0x455)
      (Ops.pinned241c (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2422 0x2429 [0x48, 0x8d, 0x35, 0x77, 0x42, 0x16, 0x00] rules.move
      (Cert.move (i := 0x2422) (.lea_r64 0x48 (by decide) 6 (.rip 0x164277) (by decide) (by decide) (by decide)))
      (Ops.pinned2422 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2429 0x242c [0x4c, 0x89, 0xe7] rules.move
      (Cert.move (i := 0x2429) (.mov_r64_r64 0x4c 0xe7 (by decide) (by decide)))
      (Ops.pinned2429 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x242c 0x242f [0x4c, 0x89, 0xea] rules.move
      (Cert.move (i := 0x242c) (.mov_r64_r64 0x4c 0xea (by decide) (by decide)))
      (Ops.pinned242c (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x242f 0x2434 [0xe8, 0x6a, 0xdc, 0xff, 0xff] rules.call
      (Cert.call (i := 0x242f) 0xffffdc6a)
      (Ops.pinned242f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2434 0x2436 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x2434) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned2434 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2436 0x243c [0x0f, 0x85, 0x3b, 0x04, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2436) 5 0x43b)
      (Ops.pinned2436 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x243c 0x243f [0x44, 0x89, 0xe8] rules.move
      (Cert.move (i := 0x243c) (.mov_r32_r32_rex 0x44 0xe8 (by decide) (by decide)))
      (Ops.pinned243c (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x243f 0x2442 [0x4d, 0x01, 0xe5] rules.alu
      (Cert.alu (i := 0x243f) (.add_r64_r64 0x4d 0xe5 (by decide) (by decide)))
      (Ops.pinned243f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2442 0x2445 [0x45, 0x89, 0xf7] rules.move
      (Cert.move (i := 0x2442) (.mov_r32_r32_rex 0x45 0xf7 (by decide) (by decide)))
      (Ops.pinned2442 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2445 0x2448 [0x41, 0x29, 0xc7] rules.alu
      (Cert.alu (i := 0x2445) (.sub_r32_r32_rex 0x41 0xc7 (by decide) (by decide)))
      (Ops.pinned2445 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2448 0x244f [0x80, 0x3d, 0x61, 0x42, 0x36, 0x00, 0x00] rules.readAlu
      (Cert.batch)
      (Ops.pinned2448 (σ := Slot.Mem) (by decide)))
    (one p 0x244f 0x2455 [0x0f, 0x84, 0x0f, 0x04, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x244f) 4 0x40f)
      (Ops.pinned244f (σ := Slot.Mem) (by decide)))

private theorem range2455 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2455 0x2488 :=
  SiteRange.join
    (one p 0x2455 0x245c [0x48, 0x8d, 0x0d, 0x60, 0x42, 0x46, 0x00] rules.move
      (Cert.move (i := 0x2455) (.lea_r64 0x48 (by decide) 1 (.rip 0x464260) (by decide) (by decide) (by decide)))
      (Ops.pinned2455 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x245c 0x245e [0x31, 0xd2] rules.logic
      (Cert.logic (i := 0x245c) (fun _ => .xor_r32_r32 0xd2 (by decide)))
      (Ops.pinned245c (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x245e 0x2462 [0x4c, 0x89, 0x65, 0xa8] rules.storeWord
      (Cert.storeWord (i := 0x245e) 0x4c 4 (.base 5 (.d8 0xa8)))
      (Ops.pinned245e (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2462 0x2465 [0x8b, 0x41, 0xf4] rules.load
      (Cert.load (i := 0x2462) (.r32Low 0 (.base 1 (.d8 0xf4)) (by decide) (by decide) (by decide)))
      (Ops.pinned2462 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2465 0x2468 [0x8b, 0x79, 0xfc] rules.load
      (Cert.load (i := 0x2465) (.r32Low 7 (.base 1 (.d8 0xfc)) (by decide) (by decide) (by decide)))
      (Ops.pinned2465 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2468 0x246f [0x48, 0x8d, 0x35, 0x41, 0x42, 0x36, 0x00] rules.move
      (Cert.move (i := 0x2468) (.lea_r64 0x48 (by decide) 6 (.rip 0x364241) (by decide) (by decide) (by decide)))
      (Ops.pinned2468 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x246f 0x2472 [0x48, 0x01, 0xf7] rules.alu
      (Cert.alu (i := 0x246f) (.add_r64_r64 0x48 0xf7 (by decide) (by decide)))
      (Ops.pinned246f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2472 0x2476 [0x48, 0x83, 0xf8, 0x07] rules.alu
      (Cert.alu (i := 0x2472) (.cmp_r64_imm8 0x48 0xf8 0x7 (by decide) (by decide) (by decide)))
      (Ops.pinned2472 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2476 0x247a [0x48, 0x89, 0x4d, 0xb8] rules.storeWord
      (Cert.storeWord (i := 0x2476) 0x48 1 (.base 5 (.d8 0xb8)))
      (Ops.pinned2476 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x247a 0x247e [0x48, 0x89, 0x55, 0xb0] rules.storeWord
      (Cert.storeWord (i := 0x247a) 0x48 2 (.base 5 (.d8 0xb0)))
      (Ops.pinned247a (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x247e 0x2482 [0x48, 0x89, 0x7d, 0xc0] rules.storeWord
      (Cert.storeWord (i := 0x247e) 0x48 7 (.base 5 (.d8 0xc0)))
      (Ops.pinned247e (σ := Slot.Mem) (by decide)))
    (one p 0x2482 0x2488 [0x0f, 0x85, 0x9c, 0x00, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2482) 5 0x9c)
      (Ops.pinned2482 (σ := Slot.Mem) (by decide)))

private theorem range2488 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x2488 0x24d1 :=
  SiteRange.join
    (one p 0x2488 0x248c [0x41, 0x83, 0xff, 0x4e] rules.alu
      (Cert.alu (i := 0x2488) (.cmp_r32_imm8_rex 0x41 0xff 0x4e (by decide) (by decide) (by decide)))
      (Ops.pinned2488 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x248c 0x2492 [0x0f, 0x82, 0xe5, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x248c) 2 0x3e5)
      (Ops.pinned248c (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2492 0x2497 [0xba, 0x4e, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x2492) (.mov_r32_imm32 0xba (by decide) 0x4e))
      (Ops.pinned2492 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2497 0x249a [0x4c, 0x89, 0xef] rules.move
      (Cert.move (i := 0x2497) (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
      (Ops.pinned2497 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x249a 0x24a1 [0x48, 0x8d, 0x35, 0x90, 0x4d, 0x02, 0x00] rules.move
      (Cert.move (i := 0x249a) (.lea_r64 0x48 (by decide) 6 (.rip 0x24d90) (by decide) (by decide) (by decide)))
      (Ops.pinned249a (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24a1 0x24a6 [0xe8, 0xf8, 0xdb, 0xff, 0xff] rules.call
      (Cert.call (i := 0x24a1) 0xffffdbf8)
      (Ops.pinned24a1 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24a6 0x24a8 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x24a6) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned24a6 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24a8 0x24ae [0x0f, 0x85, 0xc9, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x24a8) 5 0x3c9)
      (Ops.pinned24a8 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24ae 0x24b2 [0x49, 0x83, 0xc5, 0x4e] rules.alu
      (Cert.alu (i := 0x24ae) (.add_r64_imm8 0x49 0xc5 0x4e (by decide) (by decide) (by decide)))
      (Ops.pinned24ae (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24b2 0x24b6 [0x4c, 0x89, 0x6d, 0xc8] rules.storeWord
      (Cert.storeWord (i := 0x24b2) 0x4c 5 (.base 5 (.d8 0xc8)))
      (Ops.pinned24b2 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24b6 0x24ba [0x41, 0x83, 0xc7, 0xb2] rules.alu
      (Cert.alu (i := 0x24b6) (.add_r32_imm8_rex 0x41 0xc7 0xb2 (by decide) (by decide) (by decide)))
      (Ops.pinned24b6 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24ba 0x24be [0x44, 0x89, 0x7d, 0xd0] rules.store
      (Cert.store (i := 0x24ba) (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned24ba (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24be 0x24c2 [0x48, 0x8b, 0x45, 0xb8] rules.loadWord
      (Cert.loadWord (i := 0x24be) 0x48 0 (.base 5 (.d8 0xb8)))
      (Ops.pinned24be (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24c2 0x24c4 [0x8b, 0x10] rules.load
      (Cert.load (i := 0x24c2) (.r32Low 2 (.base 0 .none) (by decide) (by decide) (by decide)))
      (Ops.pinned24c2 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24c4 0x24c8 [0x48, 0x8d, 0x7d, 0xc8] rules.move
      (Cert.move (i := 0x24c4) (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)))
      (Ops.pinned24c4 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24c8 0x24cc [0x48, 0x8b, 0x75, 0xc0] rules.loadWord
      (Cert.loadWord (i := 0x24c8) 0x48 6 (.base 5 (.d8 0xc0)))
      (Ops.pinned24c8 (σ := Slot.Mem) (by decide)))
    (one p 0x24cc 0x24d1 [0xe8, 0x89, 0x0a, 0x00, 0x00] rules.call
      (Cert.call (i := 0x24cc) 0xa89)
      (Ops.pinned24cc (σ := Slot.Mem) (by decide)))

private theorem range24d1 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x24d1 0x251f :=
  SiteRange.join
    (one p 0x24d1 0x24d4 [0x45, 0x31, 0xed] rules.logic
      (Cert.logic (i := 0x24d1) (fun _ => .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)))
      (Ops.pinned24d1 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24d4 0x24d6 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x24d4) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned24d4 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24d6 0x24dc [0x0f, 0x84, 0x9e, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x24d6) 4 0x39e)
      (Ops.pinned24d6 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24dc 0x24e0 [0x44, 0x8b, 0x7d, 0xd0] rules.load
      (Cert.load (i := 0x24dc) (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned24dc (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24e0 0x24e5 [0xba, 0x00, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x24e0) (.mov_r32_imm32 0xba (by decide) 0x0))
      (Ops.pinned24e0 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24e5 0x24e9 [0x41, 0x83, 0xff, 0x03] rules.alu
      (Cert.alu (i := 0x24e5) (.cmp_r32_imm8_rex 0x41 0xff 0x3 (by decide) (by decide) (by decide)))
      (Ops.pinned24e5 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24e9 0x24ef [0x0f, 0x82, 0x8d, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x24e9) 2 0x38d)
      (Ops.pinned24e9 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24ef 0x24f3 [0x4c, 0x8b, 0x6d, 0xc8] rules.loadWord
      (Cert.loadWord (i := 0x24ef) 0x4c 5 (.base 5 (.d8 0xc8)))
      (Ops.pinned24ef (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24f3 0x24f8 [0xba, 0x03, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x24f3) (.mov_r32_imm32 0xba (by decide) 0x3))
      (Ops.pinned24f3 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24f8 0x24fb [0x4c, 0x89, 0xef] rules.move
      (Cert.move (i := 0x24f8) (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
      (Ops.pinned24f8 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x24fb 0x2502 [0x48, 0x8d, 0x35, 0x0a, 0x4d, 0x02, 0x00] rules.move
      (Cert.move (i := 0x24fb) (.lea_r64 0x48 (by decide) 6 (.rip 0x24d0a) (by decide) (by decide) (by decide)))
      (Ops.pinned24fb (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2502 0x2507 [0xe8, 0x97, 0xdb, 0xff, 0xff] rules.call
      (Cert.call (i := 0x2502) 0xffffdb97)
      (Ops.pinned2502 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2507 0x2509 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x2507) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned2507 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2509 0x250f [0x0f, 0x85, 0x68, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2509) 5 0x368)
      (Ops.pinned2509 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x250f 0x2513 [0x49, 0x83, 0xc5, 0x03] rules.alu
      (Cert.alu (i := 0x250f) (.add_r64_imm8 0x49 0xc5 0x3 (by decide) (by decide) (by decide)))
      (Ops.pinned250f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2513 0x2517 [0x4c, 0x89, 0x6d, 0xc8] rules.storeWord
      (Cert.storeWord (i := 0x2513) 0x4c 5 (.base 5 (.d8 0xc8)))
      (Ops.pinned2513 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2517 0x251b [0x41, 0x83, 0xc7, 0xfd] rules.alu
      (Cert.alu (i := 0x2517) (.add_r32_imm8_rex 0x41 0xc7 0xfd (by decide) (by decide) (by decide)))
      (Ops.pinned2517 (σ := Slot.Mem) (by decide)))
    (one p 0x251b 0x251f [0x44, 0x89, 0x7d, 0xd0] rules.store
      (Cert.store (i := 0x251b) (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned251b (σ := Slot.Mem) (by decide)))

private theorem range251f (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x251f 0x255d :=
  SiteRange.join
    (one p 0x251f 0x2524 [0xe9, 0x98, 0x02, 0x00, 0x00] rules.jump
      (Cert.jump)
      (Ops.pinned251f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2524 0x2528 [0x41, 0x83, 0xff, 0x23] rules.alu
      (Cert.alu (i := 0x2524) (.cmp_r32_imm8_rex 0x41 0xff 0x23 (by decide) (by decide) (by decide)))
      (Ops.pinned2524 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2528 0x252e [0x0f, 0x82, 0x49, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2528) 2 0x349)
      (Ops.pinned2528 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x252e 0x2532 [0x44, 0x8b, 0x61, 0xf8] rules.load
      (Cert.load (i := 0x252e) (.r32Rex 0x44 (by decide) 4 (.base 1 (.d8 0xf8)) (by decide) (by decide) (by decide)))
      (Ops.pinned252e (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2532 0x2539 [0x48, 0x8d, 0x0d, 0x07, 0xbb, 0x02, 0x00] rules.move
      (Cert.move (i := 0x2532) (.lea_r64 0x48 (by decide) 1 (.rip 0x2bb07) (by decide) (by decide) (by decide)))
      (Ops.pinned2532 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2539 0x253d [0x48, 0x8b, 0x04, 0xc1] rules.loadWord
      (Cert.loadWord (i := 0x2539) 0x48 0 (.sib 1 (some 0) 3 .none))
      (Ops.pinned2539 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x253d 0x2541 [0x48, 0x89, 0x45, 0x90] rules.storeWord
      (Cert.storeWord (i := 0x253d) 0x48 0 (.base 5 (.d8 0x90)))
      (Ops.pinned253d (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2541 0x2546 [0xba, 0x23, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x2541) (.mov_r32_imm32 0xba (by decide) 0x23))
      (Ops.pinned2541 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2546 0x2549 [0x4c, 0x89, 0xef] rules.move
      (Cert.move (i := 0x2546) (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
      (Ops.pinned2546 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2549 0x2550 [0x48, 0x8d, 0x35, 0xd8, 0x4b, 0x02, 0x00] rules.move
      (Cert.move (i := 0x2549) (.lea_r64 0x48 (by decide) 6 (.rip 0x24bd8) (by decide) (by decide) (by decide)))
      (Ops.pinned2549 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2550 0x2555 [0xe8, 0x49, 0xdb, 0xff, 0xff] rules.call
      (Cert.call (i := 0x2550) 0xffffdb49)
      (Ops.pinned2550 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2555 0x2557 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x2555) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned2555 (σ := Slot.Mem) (by decide)))
    (one p 0x2557 0x255d [0x0f, 0x85, 0x1a, 0x03, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2557) 5 0x31a)
      (Ops.pinned2557 (σ := Slot.Mem) (by decide)))

private theorem range255d (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x255d 0x259f :=
  SiteRange.join
    (one p 0x255d 0x2560 [0x4c, 0x89, 0xe0] rules.move
      (Cert.move (i := 0x255d) (.mov_r64_r64 0x4c 0xe0 (by decide) (by decide)))
      (Ops.pinned255d (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2560 0x2564 [0x48, 0xc1, 0xe0, 0x06] rules.logic
      (Cert.shift)
      (Ops.pinned2560 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2564 0x256b [0x48, 0x8d, 0x0d, 0xd5, 0x41, 0x86, 0x00] rules.move
      (Cert.move (i := 0x2564) (.lea_r64 0x48 (by decide) 1 (.rip 0x8641d5) (by decide) (by decide) (by decide)))
      (Ops.pinned2564 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x256b 0x256f [0x4a, 0x8d, 0x14, 0x21] rules.move
      (Cert.move (i := 0x256b) (.lea_r64 0x4a (by decide) 2 (.sib 1 (some 12) 0 .none) (by decide) (by decide) (by decide)))
      (Ops.pinned256b (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x256f 0x2572 [0x48, 0x01, 0xc2] rules.alu
      (Cert.alu (i := 0x256f) (.add_r64_r64 0x48 0xc2 (by decide) (by decide)))
      (Ops.pinned256f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2572 0x2576 [0x49, 0x83, 0xc5, 0x23] rules.alu
      (Cert.alu (i := 0x2572) (.add_r64_imm8 0x49 0xc5 0x23 (by decide) (by decide) (by decide)))
      (Ops.pinned2572 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2576 0x257a [0x4c, 0x89, 0x6d, 0xc8] rules.storeWord
      (Cert.storeWord (i := 0x2576) 0x4c 5 (.base 5 (.d8 0xc8)))
      (Ops.pinned2576 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x257a 0x257e [0x41, 0x83, 0xc7, 0xdd] rules.alu
      (Cert.alu (i := 0x257a) (.add_r32_imm8_rex 0x41 0xc7 0xdd (by decide) (by decide) (by decide)))
      (Ops.pinned257a (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x257e 0x2582 [0x44, 0x89, 0x7d, 0xd0] rules.store
      (Cert.store (i := 0x257e) (.mov_m32_r32 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned257e (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2582 0x2585 [0x4c, 0x01, 0xe0] rules.alu
      (Cert.alu (i := 0x2582) (.add_r64_r64 0x4c 0xe0 (by decide) (by decide)))
      (Ops.pinned2582 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2585 0x2589 [0x4c, 0x8d, 0x3c, 0x01] rules.move
      (Cert.move (i := 0x2585) (.lea_r64 0x4c (by decide) 7 (.sib 1 (some 0) 0 .none) (by decide) (by decide) (by decide)))
      (Ops.pinned2585 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2589 0x258c [0x49, 0xff, 0xc7] rules.alu
      (Cert.increment)
      (Ops.pinned2589 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x258c 0x2590 [0x48, 0x89, 0x55, 0x98] rules.storeWord
      (Cert.storeWord (i := 0x258c) 0x48 2 (.base 5 (.d8 0x98)))
      (Ops.pinned258c (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2590 0x2593 [0x0f, 0xb6, 0x12] rules.extend
      (Cert.extend)
      (Ops.pinned2590 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2593 0x2597 [0x48, 0x8d, 0x7d, 0xc8] rules.move
      (Cert.move (i := 0x2593) (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)))
      (Ops.pinned2593 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2597 0x259a [0x4c, 0x89, 0xfe] rules.move
      (Cert.move (i := 0x2597) (.mov_r64_r64 0x4c 0xfe (by decide) (by decide)))
      (Ops.pinned2597 (σ := Slot.Mem) (by decide)))
    (one p 0x259a 0x259f [0xe8, 0xbb, 0x09, 0x00, 0x00] rules.call
      (Cert.call (i := 0x259a) 0x9bb)
      (Ops.pinned259a (σ := Slot.Mem) (by decide)))

private theorem range259f (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x259f 0x25e9 :=
  SiteRange.join
    (one p 0x259f 0x25a1 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x259f) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned259f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25a1 0x25a7 [0x0f, 0x84, 0xd0, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x25a1) 4 0x2d0)
      (Ops.pinned25a1 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25a7 0x25ab [0x44, 0x8b, 0x65, 0xd0] rules.load
      (Cert.load (i := 0x25a7) (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned25a7 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25ab 0x25af [0x41, 0x83, 0xfc, 0x09] rules.alu
      (Cert.alu (i := 0x25ab) (.cmp_r32_imm8_rex 0x41 0xfc 0x9 (by decide) (by decide) (by decide)))
      (Ops.pinned25ab (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25af 0x25b5 [0x0f, 0x82, 0xc2, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x25af) 2 0x2c2)
      (Ops.pinned25af (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25b5 0x25b9 [0x4c, 0x8b, 0x6d, 0xc8] rules.loadWord
      (Cert.loadWord (i := 0x25b5) 0x4c 5 (.base 5 (.d8 0xc8)))
      (Ops.pinned25b5 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25b9 0x25be [0xba, 0x09, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x25b9) (.mov_r32_imm32 0xba (by decide) 0x9))
      (Ops.pinned25b9 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25be 0x25c1 [0x4c, 0x89, 0xef] rules.move
      (Cert.move (i := 0x25be) (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
      (Ops.pinned25be (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25c1 0x25c8 [0x48, 0x8d, 0x35, 0x84, 0x4b, 0x02, 0x00] rules.move
      (Cert.move (i := 0x25c1) (.lea_r64 0x48 (by decide) 6 (.rip 0x24b84) (by decide) (by decide) (by decide)))
      (Ops.pinned25c1 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25c8 0x25cd [0xe8, 0xd1, 0xda, 0xff, 0xff] rules.call
      (Cert.call (i := 0x25c8) 0xffffdad1)
      (Ops.pinned25c8 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25cd 0x25cf [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x25cd) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned25cd (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25cf 0x25d5 [0x0f, 0x85, 0xa2, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x25cf) 5 0x2a2)
      (Ops.pinned25cf (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25d5 0x25d9 [0x4c, 0x89, 0x7d, 0xa0] rules.storeWord
      (Cert.storeWord (i := 0x25d5) 0x4c 7 (.base 5 (.d8 0xa0)))
      (Ops.pinned25d5 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25d9 0x25dd [0x41, 0x83, 0xc4, 0xf7] rules.alu
      (Cert.alu (i := 0x25d9) (.add_r32_imm8_rex 0x41 0xc4 0xf7 (by decide) (by decide) (by decide)))
      (Ops.pinned25d9 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25dd 0x25e1 [0x4c, 0x8b, 0x7d, 0x90] rules.loadWord
      (Cert.loadWord (i := 0x25dd) 0x4c 7 (.base 5 (.d8 0x90)))
      (Ops.pinned25dd (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25e1 0x25e4 [0x4c, 0x89, 0xff] rules.move
      (Cert.move (i := 0x25e1) (.mov_r64_r64 0x4c 0xff (by decide) (by decide)))
      (Ops.pinned25e1 (σ := Slot.Mem) (by decide)))
    (one p 0x25e4 0x25e9 [0xe8, 0xdf, 0xda, 0xff, 0xff] rules.call
      (Cert.call (i := 0x25e4) 0xffffdadf)
      (Ops.pinned25e4 (σ := Slot.Mem) (by decide)))

private theorem range25e9 (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x25e9 0x262d :=
  SiteRange.join
    (one p 0x25e9 0x25ec [0x41, 0x29, 0xc4] rules.alu
      (Cert.alu (i := 0x25e9) (.sub_r32_r32_rex 0x41 0xc4 (by decide) (by decide)))
      (Ops.pinned25e9 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25ec 0x25f2 [0x0f, 0x82, 0x85, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x25ec) 2 0x285)
      (Ops.pinned25ec (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25f2 0x25f6 [0x49, 0x83, 0xc5, 0x09] rules.alu
      (Cert.alu (i := 0x25f2) (.add_r64_imm8 0x49 0xc5 0x9 (by decide) (by decide) (by decide)))
      (Ops.pinned25f2 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25f6 0x25f8 [0x89, 0xc0] rules.move
      (Cert.move (i := 0x25f6) (.mov_r32_r32 0xc0 (by decide)))
      (Ops.pinned25f6 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25f8 0x25fb [0x4c, 0x89, 0xef] rules.move
      (Cert.move (i := 0x25f8) (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
      (Ops.pinned25f8 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25fb 0x25fe [0x4c, 0x89, 0xfe] rules.move
      (Cert.move (i := 0x25fb) (.mov_r64_r64 0x4c 0xfe (by decide) (by decide)))
      (Ops.pinned25fb (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x25fe 0x2601 [0x49, 0x89, 0xc7] rules.move
      (Cert.move (i := 0x25fe) (.mov_r64_r64 0x49 0xc7 (by decide) (by decide)))
      (Ops.pinned25fe (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2601 0x2604 [0x48, 0x89, 0xc2] rules.move
      (Cert.move (i := 0x2601) (.mov_r64_r64 0x48 0xc2 (by decide) (by decide)))
      (Ops.pinned2601 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2604 0x2609 [0xe8, 0x95, 0xda, 0xff, 0xff] rules.call
      (Cert.call (i := 0x2604) 0xffffda95)
      (Ops.pinned2604 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2609 0x260b [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x2609) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned2609 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x260b 0x2611 [0x0f, 0x85, 0x66, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x260b) 5 0x266)
      (Ops.pinned260b (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2611 0x2615 [0x41, 0x83, 0xfc, 0x0e] rules.alu
      (Cert.alu (i := 0x2611) (.cmp_r32_imm8_rex 0x41 0xfc 0xe (by decide) (by decide) (by decide)))
      (Ops.pinned2611 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2615 0x261b [0x0f, 0x82, 0x5c, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2615) 2 0x25c)
      (Ops.pinned2615 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x261b 0x261e [0x4d, 0x01, 0xfd] rules.alu
      (Cert.alu (i := 0x261b) (.add_r64_r64 0x4d 0xfd (by decide) (by decide)))
      (Ops.pinned261b (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x261e 0x2623 [0xba, 0x0e, 0x00, 0x00, 0x00] rules.move
      (Cert.move (i := 0x261e) (.mov_r32_imm32 0xba (by decide) 0xe))
      (Ops.pinned261e (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2623 0x2626 [0x4c, 0x89, 0xef] rules.move
      (Cert.move (i := 0x2623) (.mov_r64_r64 0x4c 0xef (by decide) (by decide)))
      (Ops.pinned2623 (σ := Slot.Mem) (by decide)))
    (one p 0x2626 0x262d [0x48, 0x8d, 0x35, 0xbe, 0x4a, 0x02, 0x00] rules.move
      (Cert.move (i := 0x2626) (.lea_r64 0x48 (by decide) 6 (.rip 0x24abe) (by decide) (by decide) (by decide)))
      (Ops.pinned2626 (σ := Slot.Mem) (by decide)))

private theorem range262d (rules : Families) (p : Horizon r k t) :
    SiteRange r t 0x262d 0x2670 :=
  SiteRange.join
    (one p 0x262d 0x2632 [0xe8, 0x6c, 0xda, 0xff, 0xff] rules.call
      (Cert.call (i := 0x262d) 0xffffda6c)
      (Ops.pinned262d (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2632 0x2634 [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x2632) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned2632 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2634 0x263a [0x0f, 0x85, 0x3d, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x2634) 5 0x23d)
      (Ops.pinned2634 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x263a 0x263e [0x49, 0x83, 0xc5, 0x0e] rules.alu
      (Cert.alu (i := 0x263a) (.add_r64_imm8 0x49 0xc5 0xe (by decide) (by decide) (by decide)))
      (Ops.pinned263a (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x263e 0x2642 [0x4c, 0x89, 0x6d, 0xc8] rules.storeWord
      (Cert.storeWord (i := 0x263e) 0x4c 5 (.base 5 (.d8 0xc8)))
      (Ops.pinned263e (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2642 0x2646 [0x41, 0x83, 0xc4, 0xf2] rules.alu
      (Cert.alu (i := 0x2642) (.add_r32_imm8_rex 0x41 0xc4 0xf2 (by decide) (by decide) (by decide)))
      (Ops.pinned2642 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2646 0x264a [0x44, 0x89, 0x65, 0xd0] rules.store
      (Cert.store (i := 0x2646) (.mov_m32_r32 0x44 (by decide) 4 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned2646 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x264a 0x264e [0x48, 0x8b, 0x45, 0xb8] rules.loadWord
      (Cert.loadWord (i := 0x264a) 0x48 0 (.base 5 (.d8 0xb8)))
      (Ops.pinned264a (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x264e 0x2650 [0x8b, 0x10] rules.load
      (Cert.load (i := 0x264e) (.r32Low 2 (.base 0 .none) (by decide) (by decide) (by decide)))
      (Ops.pinned264e (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2650 0x2654 [0x48, 0x8d, 0x7d, 0xc8] rules.move
      (Cert.move (i := 0x2650) (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide)))
      (Ops.pinned2650 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2654 0x2658 [0x48, 0x8b, 0x75, 0xc0] rules.loadWord
      (Cert.loadWord (i := 0x2654) 0x48 6 (.base 5 (.d8 0xc0)))
      (Ops.pinned2654 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2658 0x265d [0xe8, 0xfd, 0x08, 0x00, 0x00] rules.call
      (Cert.call (i := 0x2658) 0x8fd)
      (Ops.pinned2658 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x265d 0x265f [0x85, 0xc0] rules.logic
      (Cert.logic (i := 0x265d) (fun _ => .test_r32_r32 0xc0 (by decide)))
      (Ops.pinned265d (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x265f 0x2665 [0x0f, 0x84, 0x12, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x265f) 4 0x212)
      (Ops.pinned265f (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2665 0x2669 [0x44, 0x8b, 0x7d, 0xd0] rules.load
      (Cert.load (i := 0x2665) (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)))
      (Ops.pinned2665 (σ := Slot.Mem) (by decide))) <|
  SiteRange.join
    (one p 0x2669 0x266c [0x45, 0x85, 0xff] rules.logic
      (Cert.logic (i := 0x2669) (fun _ => .test_r32_r32_rex 0x45 0xff (by decide) (by decide)))
      (Ops.pinned2669 (σ := Slot.Mem) (by decide)))
    (one p 0x266c 0x2670 [0x0f, 0x84, 0x05, 0x02, 0x00, 0x00] rules.jump
      (Cert.branch (i := 0x266c) 4 0x205)
      (Ops.pinned266c (σ := Slot.Mem) (by decide)))

theorem sitesOfTransport (rules : Families) : Sites := by
  intro r k t p _
  exact
    SiteRange.join (range23aa rules p) <|
    SiteRange.join (range23e9 rules p) <|
    SiteRange.join (range2412 rules p) <|
    SiteRange.join (range2455 rules p) <|
    SiteRange.join (range2488 rules p) <|
    SiteRange.join (range24d1 rules p) <|
    SiteRange.join (range251f rules p) <|
    SiteRange.join (range255d rules p) <|
    SiteRange.join (range259f rules p) <|
    SiteRange.join (range25e9 rules p)
    (range262d rules p)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC239d
