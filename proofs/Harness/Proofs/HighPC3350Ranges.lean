import Harness.Proofs.HighPC3350Forms
import Harness.Proofs.HighPC3350Spec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3350

variable {r : KernelRun} {k t : Nat}

private theorem from3352 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3352 0x337f := by
  have h3352 := interval p 0x3352 0x3356 [0x48,0x8b,0x55,0xd0]
    (readWord 0x48 2 (.base 5 (.d8 0xd0))) rules.readWord
  have h3356 := interval p 0x3356 0x3359 [0x48,0xff,0xc2]
    (increment (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide))) rules.alu
  have h3359 := interval p 0x3359 0x335d [0x48,0x89,0x55,0xc0]
    (writeWord 0x48 2 (.base 5 (.d8 0xc0))) rules.writeWord
  have h335d := interval p 0x335d 0x3360 [0x40,0x8a,0x30]
    (readByte 0x40 6 (.base 0 .none)) rules.readByte
  have h3360 := interval p 0x3360 0x3364 [0x40,0x0f,0xb6,0xfe]
    (move (.movzx_r32_r8_rex 0x40 (by decide) 0xfe (by decide))) rules.move
  have h3364 := interval p 0x3364 0x3366 [0x31,0xd2]
    (logic (fun _ => .xor_r32_r32 0xd2 (by decide))) rules.logic
  have h3366 := interval p 0x3366 0x3369 [0x83,0xff,0x65]
    (alu (.cmp_r32_imm8 0xff 0x65 (by decide) (by decide))) rules.alu
  have h3369 := interval p 0x3369 0x336b [0x7e,0x14] (jcc8 14 0x14) rules.branch
  have h336b := interval p 0x336b 0x336e [0x83,0xff,0x73]
    (alu (.cmp_r32_imm8 0xff 0x73 (by decide) (by decide))) rules.alu
  have h336e := interval p 0x336e 0x3370 [0x7f,0x3b] (jcc8 15 0x3b) rules.branch
  have h3370 := interval p 0x3370 0x3373 [0x83,0xff,0x66]
    (alu (.cmp_r32_imm8 0xff 0x66 (by decide) (by decide))) rules.alu
  have h3373 := interval p 0x3373 0x3375 [0x74,0x55] (jcc8 4 0x55) rules.branch
  have h3375 := interval p 0x3375 0x3378 [0x83,0xff,0x6e]
    (alu (.cmp_r32_imm8 0xff 0x6e (by decide) (by decide))) rules.alu
  have h3378 := interval p 0x3378 0x337a [0x74,0x50] (jcc8 4 0x50) rules.branch
  have h337a := interval p 0x337a 0x337f [0xe9,0x15,0x01,0x00,0x00] (jmp32 0x115) rules.branch
  exact ((h3352.join h3356).join (h3359.join h335d))
    |>.join ((h3360.join h3364).join (h3366.join h3369))
    |>.join ((h336b.join h336e).join (h3370.join h3373))
    |>.join (h3375.join (h3378.join h337a))

private theorem from337f (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x337f 0x33ab := by
  have h337f := interval p 0x337f 0x3382 [0x83,0xff,0x22]
    (alu (.cmp_r32_imm8 0xff 0x22 (by decide) (by decide))) rules.alu
  have h3382 := interval p 0x3382 0x3388 [0x0f,0x84,0xbc,0x00,0x00,0x00]
    (jcc32 4 0xbc) rules.branch
  have h3388 := interval p 0x3388 0x338b [0x83,0xff,0x2d]
    (alu (.cmp_r32_imm8 0xff 0x2d (by decide) (by decide))) rules.alu
  have h338b := interval p 0x338b 0x3391 [0x0f,0x84,0xfa,0x00,0x00,0x00]
    (jcc32 4 0xfa) rules.branch
  have h3391 := interval p 0x3391 0x3394 [0x83,0xff,0x5b]
    (alu (.cmp_r32_imm8 0xff 0x5b (by decide) (by decide))) rules.alu
  have h3394 := interval p 0x3394 0x339a [0x0f,0x85,0xfa,0x00,0x00,0x00]
    (jcc32 5 0xfa) rules.branch
  have h339a := interval p 0x339a 0x339d [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h339d := interval p 0x339d 0x33a1 [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h33a1 := interval p 0x33a1 0x33a6 [0xbf,0x02,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xbf (by decide) 0x2)) rules.move
  have h33a6 := interval p 0x33a6 0x33ab [0xe9,0x57,0x02,0x00,0x00] (jmp32 0x257) rules.branch
  exact ((h337f.join h3382).join (h3388.join h338b))
    |>.join ((h3391.join h3394).join (h339a.join h339d))
    |>.join (h33a1.join h33a6)

private theorem from33ab (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x33ab 0x33ef := by
  have h33ab := interval p 0x33ab 0x33ae [0x83,0xff,0x74]
    (alu (.cmp_r32_imm8 0xff 0x74 (by decide) (by decide))) rules.alu
  have h33ae := interval p 0x33ae 0x33b0 [0x74,0x1a] (jcc8 4 0x1a) rules.branch
  have h33b0 := interval p 0x33b0 0x33b3 [0x83,0xff,0x7b]
    (alu (.cmp_r32_imm8 0xff 0x7b (by decide) (by decide))) rules.alu
  have h33b3 := interval p 0x33b3 0x33b9 [0x0f,0x85,0xdb,0x00,0x00,0x00]
    (jcc32 5 0xdb) rules.branch
  have h33b9 := interval p 0x33b9 0x33bc [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h33bc := interval p 0x33bc 0x33c0 [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h33c0 := interval p 0x33c0 0x33c5 [0xbf,0x01,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xbf (by decide) 0x1)) rules.move
  have h33c5 := interval p 0x33c5 0x33ca [0xe9,0x38,0x02,0x00,0x00] (jmp32 0x238) rules.branch
  have h33ca := interval p 0x33ca 0x33ce [0x40,0x80,0xfe,0x74]
    (alu (.cmp_r8_imm8_rex 0x40 0xfe 0x74 (by decide) (by decide) (by decide))) rules.alu
  have h33ce := interval p 0x33ce 0x33d5 [0x48,0x8d,0x15,0x31,0x3c,0x02,0x00]
    (move
        (.lea_r64 0x48 (by decide) 2 (.rip 0x23c31) (by decide) (by decide) (by decide))) rules.move
  have h33d5 := interval p 0x33d5 0x33dc [0x48,0x8d,0x3d,0x7e,0x40,0x02,0x00]
    (move
        (.lea_r64 0x48 (by decide) 7 (.rip 0x2407e) (by decide) (by decide) (by decide))) rules.move
  have h33dc := interval p 0x33dc 0x33e0 [0x48,0x0f,0x44,0xd7]
    (choose 4 (.cmov64 0x48 0xd7 (by decide) (by decide))) rules.choose
  have h33e0 := interval p 0x33e0 0x33e4 [0x40,0x80,0xfe,0x6e]
    (alu (.cmp_r8_imm8_rex 0x40 0xfe 0x6e (by decide) (by decide) (by decide))) rules.alu
  have h33e4 := interval p 0x33e4 0x33eb [0x48,0x8d,0x3d,0x95,0x3e,0x02,0x00]
    (move
        (.lea_r64 0x48 (by decide) 7 (.rip 0x23e95) (by decide) (by decide) (by decide))) rules.move
  have h33eb := interval p 0x33eb 0x33ef [0x48,0x0f,0x44,0xd7]
    (choose 4 (.cmov64 0x48 0xd7 (by decide) (by decide))) rules.choose
  exact ((h33ab.join h33ae).join (h33b0.join h33b3))
    |>.join ((h33b9.join h33bc).join (h33c0.join h33c5))
    |>.join ((h33ca.join h33ce).join (h33d5.join h33dc))
    |>.join (h33e0.join (h33e4.join h33eb))

private theorem from33ef (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x33ef 0x3426 := by
  have h33ef := interval p 0x33ef 0x33f2 [0x40,0x8a,0x3a]
    (readByte 0x40 7 (.base 2 .none)) rules.readByte
  have h33f2 := interval p 0x33f2 0x33f5 [0x40,0x84,0xff]
    (logic (fun _ => .test_r8_r8_rex 0x40 0xff (by decide) (by decide))) rules.logic
  have h33f5 := interval p 0x33f5 0x33f7 [0x74,0x2f] (jcc8 4 0x2f) rules.branch
  have h33f7 := interval p 0x33f7 0x33fa [0x48,0xff,0xc2]
    (increment (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide))) rules.alu
  have h33fa := interval p 0x33fa 0x33fd [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h33fd := interval p 0x33fd 0x3403 [0x0f,0x84,0xa3,0x0b,0x00,0x00]
    (jcc32 4 0xba3) rules.branch
  have h3403 := interval p 0x3403 0x3407 [0x40,0x0f,0xbe,0xff]
    (move (.movsx_r32_r8_rex 0x40 (by decide) 0xff (by decide))) rules.move
  have h3407 := interval p 0x3407 0x340b [0x44,0x0f,0xb6,0x00]
    (extendByte 0 (.base 0 .none)
        (.rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide))) rules.extendByte
  have h340b := interval p 0x340b 0x340e [0x41,0x39,0xf8]
    (alu (.cmp_r32_r32_rex 0x41 0xf8 (by decide) (by decide))) rules.alu
  have h340e := interval p 0x340e 0x3414 [0x0f,0x85,0x92,0x0b,0x00,0x00]
    (jcc32 5 0xb92) rules.branch
  have h3414 := interval p 0x3414 0x3417 [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h3417 := interval p 0x3417 0x341b [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h341b := interval p 0x341b 0x341e [0x40,0x8a,0x3a]
    (readByte 0x40 7 (.base 2 .none)) rules.readByte
  have h341e := interval p 0x341e 0x3421 [0x48,0xff,0xc2]
    (increment (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide))) rules.alu
  have h3421 := interval p 0x3421 0x3424 [0x40,0x84,0xff]
    (logic (fun _ => .test_r8_r8_rex 0x40 0xff (by decide) (by decide))) rules.logic
  have h3424 := interval p 0x3424 0x3426 [0x75,0xd4] (jcc8 5 0xd4) rules.branch
  exact ((h33ef.join h33f2).join (h33f5.join h33f7))
    |>.join ((h33fa.join h33fd).join (h3403.join h3407))
    |>.join ((h340b.join h340e).join (h3414.join h3417))
    |>.join ((h341b.join h341e).join (h3421.join h3424))

private theorem from3426 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3426 0x3444 := by
  have h3426 := interval p 0x3426 0x3428 [0x31,0xff]
    (logic (fun _ => .xor_r32_r32 0xff (by decide))) rules.logic
  have h3428 := interval p 0x3428 0x342c [0x40,0x80,0xfe,0x74]
    (alu (.cmp_r8_imm8_rex 0x40 0xfe 0x74 (by decide) (by decide) (by decide))) rules.alu
  have h342c := interval p 0x342c 0x3430 [0x40,0x0f,0x94,0xc7]
    (choose 4 (.set8Rex 0x40 0xc7 (by decide) (by decide))) rules.choose
  have h3430 := interval p 0x3430 0x3433 [0x83,0xc7,0x07]
    (alu (.add_r32_imm8 0xc7 0x7 (by decide) (by decide))) rules.alu
  have h3433 := interval p 0x3433 0x3437 [0x40,0x80,0xfe,0x6e]
    (alu (.cmp_r8_imm8_rex 0x40 0xfe 0x6e (by decide) (by decide) (by decide))) rules.alu
  have h3437 := interval p 0x3437 0x343c [0xba,0x04,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xba (by decide) 0x4)) rules.move
  have h343c := interval p 0x343c 0x343f [0x0f,0x44,0xfa]
    (choose 4 (.cmov32 0xfa (by decide))) rules.choose
  have h343f := interval p 0x343f 0x3444 [0xe9,0xbe,0x01,0x00,0x00] (jmp32 0x1be) rules.branch
  exact ((h3426.join h3428).join (h342c.join h3430))
    |>.join ((h3433.join h3437).join (h343c.join h343f))

private theorem from3444 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3444 0x3476 := by
  have h3444 := interval p 0x3444 0x3448 [0x4b,0x8d,0x34,0xba]
    (move
        (.lea_r64 0x4b (by decide) 6 (.sib 10 (some 15) 2 .none) (by decide) (by decide) (by decide))) rules.move
  have h3448 := interval p 0x3448 0x344c [0x48,0x83,0xc6,0x0c]
    (alu (.add_r64_imm8 0x48 0xc6 0xc (by decide) (by decide) (by decide))) rules.alu
  have h344c := interval p 0x344c 0x3450 [0x48,0x8d,0x7d,0xa0]
    (move
        (.lea_r64 0x48 (by decide) 7 (.base 5 (.d8 0xa0)) (by decide) (by decide) (by decide))) rules.move
  have h3450 := interval p 0x3450 0x3454 [0x4c,0x89,0x5d,0x98]
    (writeWord 0x4c 3 (.base 5 (.d8 0x98))) rules.writeWord
  have h3454 := interval p 0x3454 0x3457 [0x49,0x89,0xcc]
    (move (.mov_r64_r64 0x49 0xcc (by decide) (by decide))) rules.move
  have h3457 := interval p 0x3457 0x345b [0x4c,0x89,0x6d,0xc8]
    (writeWord 0x4c 5 (.base 5 (.d8 0xc8))) rules.writeWord
  have h345b := interval p 0x345b 0x345e [0x4d,0x89,0xd5]
    (move (.mov_r64_r64 0x4d 0xd5 (by decide) (by decide))) rules.move
  have h345e := interval p 0x345e 0x3463 [0xe8,0x3f,0x0c,0x00,0x00] callQuoted rules.call
  have h3463 := interval p 0x3463 0x3466 [0x4d,0x89,0xea]
    (move (.mov_r64_r64 0x4d 0xea (by decide) (by decide))) rules.move
  have h3466 := interval p 0x3466 0x346a [0x4c,0x8b,0x6d,0xc8]
    (readWord 0x4c 5 (.base 5 (.d8 0xc8))) rules.readWord
  have h346a := interval p 0x346a 0x346e [0x4c,0x8b,0x5d,0x98]
    (readWord 0x4c 3 (.base 5 (.d8 0x98))) rules.readWord
  have h346e := interval p 0x346e 0x3470 [0x85,0xc0]
    (logic (fun _ => .test_r32_r32 0xc0 (by decide))) rules.logic
  have h3470 := interval p 0x3470 0x3476 [0x0f,0x84,0x30,0x0b,0x00,0x00]
    (jcc32 4 0xb30) rules.branch
  exact ((h3444.join h3448).join (h344c.join h3450))
    |>.join ((h3454.join h3457).join (h345b.join h345e))
    |>.join ((h3463.join h3466).join (h346a.join h346e))
    |>.join h3470

private theorem from3476 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3476 0x34b2 := by
  have h3476 := interval p 0x3476 0x3479 [0x4c,0x89,0xe1]
    (move (.mov_r64_r64 0x4c 0xe1 (by decide) (by decide))) rules.move
  have h3479 := interval p 0x3479 0x347d [0x48,0x8b,0x45,0xa8]
    (readWord 0x48 0 (.base 5 (.d8 0xa8))) rules.readWord
  have h347d := interval p 0x347d 0x3481 [0x4c,0x8b,0x4d,0xb0]
    (readWord 0x4c 1 (.base 5 (.d8 0xb0))) rules.readWord
  have h3481 := interval p 0x3481 0x3486 [0xbf,0x03,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xbf (by decide) 0x3)) rules.move
  have h3486 := interval p 0x3486 0x348b [0xe9,0x77,0x01,0x00,0x00] (jmp32 0x177) rules.branch
  have h348b := interval p 0x348b 0x348e [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h348e := interval p 0x348e 0x3492 [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h3492 := interval p 0x3492 0x3494 [0xb2,0x01]
    (move (.mov_r8_imm8 0xb2 (by decide) 0x1)) rules.move
  have h3494 := interval p 0x3494 0x3497 [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h3497 := interval p 0x3497 0x3499 [0x74,0x19] (jcc8 4 0x19) rules.branch
  have h3499 := interval p 0x3499 0x349c [0x80,0x38,0x30]
    (compareByte (.base 0 .none) 0x30) rules.compareByte
  have h349c := interval p 0x349c 0x349e [0x75,0x14] (jcc8 5 0x14) rules.branch
  have h349e := interval p 0x349e 0x34a1 [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h34a1 := interval p 0x34a1 0x34a5 [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h34a5 := interval p 0x34a5 0x34aa [0xbe,0x01,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xbe (by decide) 0x1)) rules.move
  have h34aa := interval p 0x34aa 0x34ad [0x45,0x31,0xc0]
    (logic (fun _ => .xor_r32_r32_rex 0x45 0xc0 (by decide) (by decide))) rules.logic
  have h34ad := interval p 0x34ad 0x34b0 [0x48,0x89,0xc7]
    (move (.mov_r64_r64 0x48 0xc7 (by decide) (by decide))) rules.move
  have h34b0 := interval p 0x34b0 0x34b2 [0xeb,0x38] (jmp8 0x38) rules.branch
  exact ((h3476.join h3479).join (h347d.join h3481))
    |>.join ((h3486.join h348b).join (h348e.join h3492))
    |>.join ((h3494.join h3497).join (h3499.join h349c))
    |>.join ((h349e.join h34a1).join (h34a5.join h34aa))
    |>.join (h34ad.join h34b0)

private theorem from34b2 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x34b2 0x34ea := by
  have h34b2 := interval p 0x34b2 0x34b5 [0x48,0x89,0xc7]
    (move (.mov_r64_r64 0x48 0xc7 (by decide) (by decide))) rules.move
  have h34b5 := interval p 0x34b5 0x34b8 [0x48,0x89,0xc6]
    (move (.mov_r64_r64 0x48 0xc6 (by decide) (by decide))) rules.move
  have h34b8 := interval p 0x34b8 0x34bb [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h34bb := interval p 0x34bb 0x34bd [0x73,0x22] (jcc8 3 0x22) rules.branch
  have h34bd := interval p 0x34bd 0x34c0 [0x48,0x89,0xc7]
    (move (.mov_r64_r64 0x48 0xc7 (by decide) (by decide))) rules.move
  have h34c0 := interval p 0x34c0 0x34c3 [0x40,0x8a,0x37]
    (readByte 0x40 6 (.base 7 .none)) rules.readByte
  have h34c3 := interval p 0x34c3 0x34c7 [0x40,0x80,0xc6,0xd0]
    (alu (.add_r8_imm8_rex 0x40 0xc6 0xd0 (by decide) (by decide) (by decide))) rules.alu
  have h34c7 := interval p 0x34c7 0x34cb [0x40,0x80,0xfe,0x09]
    (alu (.cmp_r8_imm8_rex 0x40 0xfe 0x9 (by decide) (by decide) (by decide))) rules.alu
  have h34cb := interval p 0x34cb 0x34cd [0x77,0x0f] (jcc8 7 0xf) rules.branch
  have h34cd := interval p 0x34cd 0x34d0 [0x48,0xff,0xc7]
    (increment (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide))) rules.alu
  have h34d0 := interval p 0x34d0 0x34d4 [0x48,0x89,0x7d,0xa8]
    (writeWord 0x48 7 (.base 5 (.d8 0xa8))) rules.writeWord
  have h34d4 := interval p 0x34d4 0x34d7 [0x4c,0x39,0xcf]
    (alu (.cmp_r64_r64 0x4c 0xcf (by decide) (by decide))) rules.alu
  have h34d7 := interval p 0x34d7 0x34d9 [0x75,0xe7] (jcc8 5 0xe7) rules.branch
  have h34d9 := interval p 0x34d9 0x34dc [0x4c,0x89,0xcf]
    (move (.mov_r64_r64 0x4c 0xcf (by decide) (by decide))) rules.move
  have h34dc := interval p 0x34dc 0x34df [0x48,0x89,0xfe]
    (move (.mov_r64_r64 0x48 0xfe (by decide) (by decide))) rules.move
  have h34df := interval p 0x34df 0x34e2 [0x41,0xb0,0x01]
    (move (.mov_r8_imm8_rex 0x41 (by decide) 0xb0 (by decide) 0x1)) rules.move
  have h34e2 := interval p 0x34e2 0x34e4 [0x29,0xc6]
    (alu (.sub_r32_r32 0xc6 (by decide))) rules.alu
  have h34e4 := interval p 0x34e4 0x34ea [0x0f,0x84,0xbc,0x0a,0x00,0x00]
    (jcc32 4 0xabc) rules.branch
  exact ((h34b2.join h34b5).join (h34b8.join h34bb))
    |>.join ((h34bd.join h34c0).join (h34c3.join h34c7))
    |>.join ((h34cb.join h34cd).join (h34d0.join h34d4))
    |>.join ((h34d7.join h34d9).join (h34dc.join h34df))
    |>.join (h34e2.join h34e4)

private theorem from34ea (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x34ea 0x3518 := by
  have h34ea := interval p 0x34ea 0x34ed [0x4c,0x89,0xc8]
    (move (.mov_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.move
  have h34ed := interval p 0x34ed 0x34f0 [0x4c,0x39,0xcf]
    (alu (.cmp_r64_r64 0x4c 0xcf (by decide) (by decide))) rules.alu
  have h34f0 := interval p 0x34f0 0x34f6 [0x0f,0x84,0xc9,0x00,0x00,0x00]
    (jcc32 4 0xc9) rules.branch
  have h34f6 := interval p 0x34f6 0x34f9 [0x44,0x8a,0x27]
    (readByte 0x44 4 (.base 7 .none)) rules.readByte
  have h34f9 := interval p 0x34f9 0x34fd [0x41,0x80,0xfc,0x2e]
    (alu (.cmp_r8_imm8_rex 0x41 0xfc 0x2e (by decide) (by decide) (by decide))) rules.alu
  have h34fd := interval p 0x34fd 0x34ff [0x75,0x52] (jcc8 5 0x52) rules.branch
  have h34ff := interval p 0x34ff 0x3502 [0x48,0xff,0xc7]
    (increment (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide))) rules.alu
  have h3502 := interval p 0x3502 0x3506 [0x48,0x89,0x7d,0xa8]
    (writeWord 0x48 7 (.base 5 (.d8 0xa8))) rules.writeWord
  have h3506 := interval p 0x3506 0x3509 [0x48,0x89,0xf8]
    (move (.mov_r64_r64 0x48 0xf8 (by decide) (by decide))) rules.move
  have h3509 := interval p 0x3509 0x350c [0x4c,0x39,0xcf]
    (alu (.cmp_r64_r64 0x4c 0xcf (by decide) (by decide))) rules.alu
  have h350c := interval p 0x350c 0x350e [0x73,0x2d] (jcc8 3 0x2d) rules.branch
  have h350e := interval p 0x350e 0x3512 [0x4c,0x89,0x6d,0xc8]
    (writeWord 0x4c 5 (.base 5 (.d8 0xc8))) rules.writeWord
  have h3512 := interval p 0x3512 0x3515 [0x4d,0x89,0xd5]
    (move (.mov_r64_r64 0x4d 0xd5 (by decide) (by decide))) rules.move
  have h3515 := interval p 0x3515 0x3518 [0x48,0x89,0xf8]
    (move (.mov_r64_r64 0x48 0xf8 (by decide) (by decide))) rules.move
  exact ((h34ea.join h34ed).join (h34f0.join h34f6))
    |>.join ((h34f9.join h34fd).join (h34ff.join h3502))
    |>.join ((h3506.join h3509).join (h350c.join h350e))
    |>.join (h3512.join h3515)

private theorem from3518 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3518 0x3543 := by
  have h3518 := interval p 0x3518 0x351b [0x44,0x8a,0x10]
    (readByte 0x44 2 (.base 0 .none)) rules.readByte
  have h351b := interval p 0x351b 0x351f [0x41,0x80,0xc2,0xd0]
    (alu (.add_r8_imm8_rex 0x41 0xc2 0xd0 (by decide) (by decide) (by decide))) rules.alu
  have h351f := interval p 0x351f 0x3523 [0x41,0x80,0xfa,0x09]
    (alu (.cmp_r8_imm8_rex 0x41 0xfa 0x9 (by decide) (by decide) (by decide))) rules.alu
  have h3523 := interval p 0x3523 0x3525 [0x77,0x0f] (jcc8 7 0xf) rules.branch
  have h3525 := interval p 0x3525 0x3528 [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h3528 := interval p 0x3528 0x352c [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h352c := interval p 0x352c 0x352f [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h352f := interval p 0x352f 0x3531 [0x75,0xe7] (jcc8 5 0xe7) rules.branch
  have h3531 := interval p 0x3531 0x3534 [0x4c,0x89,0xc8]
    (move (.mov_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.move
  have h3534 := interval p 0x3534 0x3537 [0x4d,0x89,0xea]
    (move (.mov_r64_r64 0x4d 0xea (by decide) (by decide))) rules.move
  have h3537 := interval p 0x3537 0x353b [0x4c,0x8b,0x6d,0xc8]
    (readWord 0x4c 5 (.base 5 (.d8 0xc8))) rules.readWord
  have h353b := interval p 0x353b 0x353d [0x39,0xf8]
    (alu (.cmp_r32_r32 0xf8 (by decide))) rules.alu
  have h353d := interval p 0x353d 0x3543 [0x0f,0x84,0x63,0x0a,0x00,0x00]
    (jcc32 4 0xa63) rules.branch
  exact ((h3518.join h351b).join (h351f.join h3523))
    |>.join ((h3525.join h3528).join (h352c.join h352f))
    |>.join ((h3531.join h3534).join (h3537.join h353b))
    |>.join h353d

private theorem from3543 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3543 0x357d := by
  have h3543 := interval p 0x3543 0x3546 [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h3546 := interval p 0x3546 0x354c [0x0f,0x84,0x92,0x00,0x00,0x00]
    (jcc32 4 0x92) rules.branch
  have h354c := interval p 0x354c 0x354f [0x40,0x8a,0x38]
    (readByte 0x40 7 (.base 0 .none)) rules.readByte
  have h354f := interval p 0x354f 0x3551 [0xeb,0x06] (jmp8 0x6) rules.branch
  have h3551 := interval p 0x3551 0x3554 [0x48,0x89,0xf8]
    (move (.mov_r64_r64 0x48 0xf8 (by decide) (by decide))) rules.move
  have h3554 := interval p 0x3554 0x3557 [0x44,0x89,0xe7]
    (move (.mov_r32_r32_rex 0x44 0xe7 (by decide) (by decide))) rules.move
  have h3557 := interval p 0x3557 0x355b [0x40,0x0f,0xb6,0xff]
    (move (.movzx_r32_r8_rex 0x40 (by decide) 0xff (by decide))) rules.move
  have h355b := interval p 0x355b 0x355e [0x83,0xcf,0x20]
    (logic (fun _ => .or_r32_imm8 0xcf 0x20 (by decide) (by decide))) rules.logic
  have h355e := interval p 0x355e 0x3561 [0x83,0xff,0x65]
    (alu (.cmp_r32_imm8 0xff 0x65 (by decide) (by decide))) rules.alu
  have h3561 := interval p 0x3561 0x3563 [0x75,0x51] (jcc8 5 0x51) rules.branch
  have h3563 := interval p 0x3563 0x3567 [0x48,0x8d,0x50,0x01]
    (move
        (.lea_r64 0x48 (by decide) 2 (.base 0 (.d8 1)) (by decide) (by decide) (by decide))) rules.move
  have h3567 := interval p 0x3567 0x356b [0x48,0x89,0x55,0xa8]
    (writeWord 0x48 2 (.base 5 (.d8 0xa8))) rules.writeWord
  have h356b := interval p 0x356b 0x356e [0x4c,0x39,0xca]
    (alu (.cmp_r64_r64 0x4c 0xca (by decide) (by decide))) rules.alu
  have h356e := interval p 0x356e 0x3570 [0x74,0x66] (jcc8 4 0x66) rules.branch
  have h3570 := interval p 0x3570 0x3573 [0x0f,0xb6,0x32]
    (extendByte 6 (.base 2 .none) (.plain 0xb6 1 (by decide) (by decide) (by decide))) rules.extendByte
  have h3573 := interval p 0x3573 0x3576 [0x83,0xfe,0x2d]
    (alu (.cmp_r32_imm8 0xfe 0x2d (by decide) (by decide))) rules.alu
  have h3576 := interval p 0x3576 0x3578 [0x74,0x05] (jcc8 4 0x5) rules.branch
  have h3578 := interval p 0x3578 0x357b [0x83,0xfe,0x2b]
    (alu (.cmp_r32_imm8 0xfe 0x2b (by decide) (by decide))) rules.alu
  have h357b := interval p 0x357b 0x357d [0x75,0x0b] (jcc8 5 0xb) rules.branch
  exact ((h3543.join h3546).join (h354c.join h354f))
    |>.join ((h3551.join h3554).join (h3557.join h355b))
    |>.join ((h355e.join h3561).join (h3563.join h3567))
    |>.join ((h356b.join h356e).join (h3570.join h3573))
    |>.join (h3576.join (h3578.join h357b))

private theorem from357d (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x357d 0x35b4 := by
  have h357d := interval p 0x357d 0x3581 [0x48,0x83,0xc0,0x02]
    (alu (.add_r64_imm8 0x48 0xc0 0x2 (by decide) (by decide) (by decide))) rules.alu
  have h3581 := interval p 0x3581 0x3585 [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h3585 := interval p 0x3585 0x3588 [0x48,0x89,0xc2]
    (move (.mov_r64_r64 0x48 0xc2 (by decide) (by decide))) rules.move
  have h3588 := interval p 0x3588 0x358b [0x4c,0x39,0xca]
    (alu (.cmp_r64_r64 0x4c 0xca (by decide) (by decide))) rules.alu
  have h358b := interval p 0x358b 0x358d [0x73,0x62] (jcc8 3 0x62) rules.branch
  have h358d := interval p 0x358d 0x3590 [0x48,0x89,0xd7]
    (move (.mov_r64_r64 0x48 0xd7 (by decide) (by decide))) rules.move
  have h3590 := interval p 0x3590 0x3593 [0x40,0x8a,0x37]
    (readByte 0x40 6 (.base 7 .none)) rules.readByte
  have h3593 := interval p 0x3593 0x3597 [0x40,0x80,0xc6,0xd0]
    (alu (.add_r8_imm8_rex 0x40 0xc6 0xd0 (by decide) (by decide) (by decide))) rules.alu
  have h3597 := interval p 0x3597 0x359b [0x40,0x80,0xfe,0x09]
    (alu (.cmp_r8_imm8_rex 0x40 0xfe 0x9 (by decide) (by decide) (by decide))) rules.alu
  have h359b := interval p 0x359b 0x359d [0x77,0x0f] (jcc8 7 0xf) rules.branch
  have h359d := interval p 0x359d 0x35a0 [0x48,0xff,0xc7]
    (increment (.inc_r64 0x48 0xc7 (by decide) (by decide) (by decide))) rules.alu
  have h35a0 := interval p 0x35a0 0x35a4 [0x48,0x89,0x7d,0xa8]
    (writeWord 0x48 7 (.base 5 (.d8 0xa8))) rules.writeWord
  have h35a4 := interval p 0x35a4 0x35a7 [0x4c,0x39,0xcf]
    (alu (.cmp_r64_r64 0x4c 0xcf (by decide) (by decide))) rules.alu
  have h35a7 := interval p 0x35a7 0x35a9 [0x75,0xe7] (jcc8 5 0xe7) rules.branch
  have h35a9 := interval p 0x35a9 0x35ac [0x4c,0x89,0xcf]
    (move (.mov_r64_r64 0x4c 0xcf (by decide) (by decide))) rules.move
  have h35ac := interval p 0x35ac 0x35af [0x48,0x89,0xd6]
    (move (.mov_r64_r64 0x48 0xd6 (by decide) (by decide))) rules.move
  have h35af := interval p 0x35af 0x35b2 [0x48,0x89,0xfa]
    (move (.mov_r64_r64 0x48 0xfa (by decide) (by decide))) rules.move
  have h35b2 := interval p 0x35b2 0x35b4 [0xeb,0x3e] (jmp8 0x3e) rules.branch
  exact ((h357d.join h3581).join (h3585.join h3588))
    |>.join ((h358b.join h358d).join (h3590.join h3593))
    |>.join ((h3597.join h359b).join (h359d.join h35a0))
    |>.join ((h35a4.join h35a7).join (h35a9.join h35ac))
    |>.join (h35af.join h35b2)

private theorem from35b4 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x35b4 0x35de := by
  have h35b4 := interval p 0x35b4 0x35b9 [0xbf,0x06,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xbf (by decide) 0x6)) rules.move
  have h35b9 := interval p 0x35b9 0x35bd [0x41,0x80,0xfc,0x2e]
    (alu (.cmp_r8_imm8_rex 0x41 0xfc 0x2e (by decide) (by decide) (by decide))) rules.alu
  have h35bd := interval p 0x35bd 0x35bf [0x74,0x43] (jcc8 4 0x43) rules.branch
  have h35bf := interval p 0x35bf 0x35c5 [0x81,0xfe,0xcc,0x10,0x00,0x00]
    (alu (.cmp_r32_imm32 0xfe 0x10cc (by decide) (by decide))) rules.alu
  have h35c5 := interval p 0x35c5 0x35cb [0x0f,0x87,0xdb,0x09,0x00,0x00]
    (jcc32 7 0x9db) rules.branch
  have h35cb := interval p 0x35cb 0x35ce [0x44,0x20,0xc2]
    (logic (fun _ => .and_r8_r8_rex 0x44 0xc2 (by decide) (by decide))) rules.logic
  have h35ce := interval p 0x35ce 0x35d1 [0x0f,0xb6,0xfa]
    (move (.movzx_r32_r8 0xfa (by decide) (by decide))) rules.move
  have h35d1 := interval p 0x35d1 0x35d4 [0x83,0xc7,0x05]
    (alu (.add_r32_imm8 0xc7 0x5 (by decide) (by decide))) rules.alu
  have h35d4 := interval p 0x35d4 0x35d6 [0xeb,0x2c] (jmp8 0x2c) rules.branch
  have h35d6 := interval p 0x35d6 0x35d9 [0x4c,0x89,0xca]
    (move (.mov_r64_r64 0x4c 0xca (by decide) (by decide))) rules.move
  have h35d9 := interval p 0x35d9 0x35dc [0x4c,0x89,0xce]
    (move (.mov_r64_r64 0x4c 0xce (by decide) (by decide))) rules.move
  have h35dc := interval p 0x35dc 0x35de [0xeb,0x14] (jmp8 0x14) rules.branch
  exact ((h35b4.join h35b9).join (h35bd.join h35bf))
    |>.join ((h35c5.join h35cb).join (h35ce.join h35d1))
    |>.join ((h35d4.join h35d6).join (h35d9.join h35dc))

private theorem from35de (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x35de 0x3602 := by
  have h35de := interval p 0x35de 0x35e6 [0x43,0xc7,0x04,0xba,0x06,0x00,0x00,0x00]
    (writeDword (.sib 10 (some 15) 2 .none)
        (.mov_m32_imm32_rex 0x43 (by decide) (.sib 10 (some 15) 2 .none)
          (by decide) (by decide) (by decide) 0x6)) rules.writeDword
  have h35e6 := interval p 0x35e6 0x35e9 [0x4c,0x89,0xc8]
    (move (.mov_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.move
  have h35e9 := interval p 0x35e9 0x35ed [0x4c,0x8b,0x45,0xb8]
    (readWord 0x4c 0 (.base 5 (.d8 0xb8))) rules.readWord
  have h35ed := interval p 0x35ed 0x35ef [0xeb,0x6d] (jmp8 0x6d) rules.branch
  have h35ef := interval p 0x35ef 0x35f2 [0x48,0x89,0xd6]
    (move (.mov_r64_r64 0x48 0xd6 (by decide) (by decide))) rules.move
  have h35f2 := interval p 0x35f2 0x35f7 [0xbf,0x06,0x00,0x00,0x00]
    (move (.mov_r32_imm32 0xbf (by decide) 0x6)) rules.move
  have h35f7 := interval p 0x35f7 0x35fa [0x48,0x89,0xd0]
    (move (.mov_r64_r64 0x48 0xd0 (by decide) (by decide))) rules.move
  have h35fa := interval p 0x35fa 0x35fc [0x39,0xf2]
    (alu (.cmp_r32_r32 0xf2 (by decide))) rules.alu
  have h35fc := interval p 0x35fc 0x3602 [0x0f,0x84,0xa4,0x09,0x00,0x00]
    (jcc32 4 0x9a4) rules.branch
  exact ((h35de.join h35e6).join (h35e9.join h35ed))
    |>.join ((h35ef.join h35f2).join (h35f7.join h35fa))
    |>.join h35fc

private theorem from3602 (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x3602 0x362a := by
  have h3602 := interval p 0x3602 0x3606 [0x43,0x89,0x3c,0xba]
    (writeDword (.sib 10 (some 15) 2 .none)
        (.mov_m32_r32 0x43 (by decide) 7 (.sib 10 (some 15) 2 .none)
          (by decide) (by decide) (by decide))) rules.writeDword
  have h3606 := interval p 0x3606 0x3609 [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h3609 := interval p 0x3609 0x360b [0x73,0x1f] (jcc8 3 0x1f) rules.branch
  have h360b := interval p 0x360b 0x360e [0x0f,0xb6,0x10]
    (extendByte 2 (.base 0 .none) (.plain 0xb6 1 (by decide) (by decide) (by decide))) rules.extendByte
  have h360e := interval p 0x360e 0x3615 [0x48,0x8d,0x35,0xdb,0x5b,0x02,0x00]
    (move
        (.lea_r64 0x48 (by decide) 6 (.rip 0x25bdb) (by decide) (by decide) (by decide))) rules.move
  have h3615 := interval p 0x3615 0x3619 [0x80,0x3c,0x32,0x00]
    (compareByte (.sib 2 (some 6) 0 .none) 0x0) rules.compareByte
  have h3619 := interval p 0x3619 0x361b [0x74,0x0f] (jcc8 4 0xf) rules.branch
  have h361b := interval p 0x361b 0x361e [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h361e := interval p 0x361e 0x3622 [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h3622 := interval p 0x3622 0x3625 [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h3625 := interval p 0x3625 0x3627 [0x75,0xe4] (jcc8 5 0xe4) rules.branch
  have h3627 := interval p 0x3627 0x362a [0x4c,0x89,0xc8]
    (move (.mov_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.move
  exact ((h3602.join h3606).join (h3609.join h360b))
    |>.join ((h360e.join h3615).join (h3619.join h361b))
    |>.join ((h361e.join h3622).join (h3625.join h3627))

private theorem from362a (p : Horizon r k t) (rules : Rules) :
    SiteRange r t 0x362a 0x3660 := by
  have h362a := interval p 0x362a 0x362d [0x83,0xff,0x02]
    (alu (.cmp_r32_imm8 0xff 0x2 (by decide) (by decide))) rules.alu
  have h362d := interval p 0x362d 0x3631 [0x4c,0x8b,0x45,0xb8]
    (readWord 0x4c 0 (.base 5 (.d8 0xb8))) rules.readWord
  have h3631 := interval p 0x3631 0x3633 [0x77,0x29] (jcc8 7 0x29) rules.branch
  have h3633 := interval p 0x3633 0x3636 [0x4c,0x39,0xc8]
    (alu (.cmp_r64_r64 0x4c 0xc8 (by decide) (by decide))) rules.alu
  have h3636 := interval p 0x3636 0x363c [0x0f,0x84,0xd3,0x00,0x00,0x00]
    (jcc32 4 0xd3) rules.branch
  have h363c := interval p 0x363c 0x363e [0x31,0xd2]
    (logic (fun _ => .xor_r32_r32 0xd2 (by decide))) rules.logic
  have h363e := interval p 0x363e 0x3641 [0x83,0xff,0x01]
    (alu (.cmp_r32_imm8 0xff 0x1 (by decide) (by decide))) rules.alu
  have h3641 := interval p 0x3641 0x3644 [0x0f,0x94,0xc2]
    (choose 4 (.set8 0xc2 (by decide) (by decide))) rules.choose
  have h3644 := interval p 0x3644 0x3647 [0xc1,0xe2,0x05] shift rules.logic
  have h3647 := interval p 0x3647 0x364a [0x83,0xca,0x5d]
    (logic (fun _ => .or_r32_imm8 0xca 0x5d (by decide) (by decide))) rules.logic
  have h364a := interval p 0x364a 0x364d [0x0f,0xb6,0x30]
    (extendByte 6 (.base 0 .none) (.plain 0xb6 1 (by decide) (by decide) (by decide))) rules.extendByte
  have h364d := interval p 0x364d 0x364f [0x39,0xf2]
    (alu (.cmp_r32_r32 0xf2 (by decide))) rules.alu
  have h364f := interval p 0x364f 0x3655 [0x0f,0x85,0xba,0x00,0x00,0x00]
    (jcc32 5 0xba) rules.branch
  have h3655 := interval p 0x3655 0x3658 [0x48,0xff,0xc0]
    (increment (.inc_r64 0x48 0xc0 (by decide) (by decide) (by decide))) rules.alu
  have h3658 := interval p 0x3658 0x365c [0x48,0x89,0x45,0xa8]
    (writeWord 0x48 0 (.base 5 (.d8 0xa8))) rules.writeWord
  have h365c := interval p 0x365c 0x3660 [0x48,0x8b,0x55,0xc0]
    (readWord 0x48 2 (.base 5 (.d8 0xc0))) rules.readWord
  exact ((h362a.join h362d).join (h3631.join h3633))
    |>.join ((h3636.join h363c).join (h363e.join h3641))
    |>.join ((h3644.join h3647).join (h364a.join h364d))
    |>.join ((h364f.join h3655).join (h3658.join h365c))

theorem ofRules (rules : Rules) : Sites := by
  intro r k t p _
  have prefixBytes : SiteRange r t 0x3350 0x3352 := SiteRange.empty (by decide +kernel)
  exact prefixBytes.join <|
    (((from3352 p rules).join (from337f p rules)).join ((from33ab p rules).join (from33ef p rules)))
      |>.join (((from3426 p rules).join (from3444 p rules)).join ((from3476 p rules).join (from34b2 p rules)))
      |>.join (((from34ea p rules).join (from3518 p rules)).join ((from3543 p rules).join (from357d p rules)))
      |>.join (((from35b4 p rules).join (from35de p rules)).join ((from3602 p rules).join (from362a p rules)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3350
