import Kernel.Proofs.SysTransitionTree
import Kernel.Proofs.SysTransitionTails

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def handler : Nat → Addr
  | 0 => 0x202520
  | 1 => 0x202720
  | 2 => 0x2028c0
  | 3 => 0x2029c0
  | 4 => 0x203c70
  | 5 => 0x202ac0
  | 6 => 0x202b30
  | 7 => 0x202c00
  | 8 => 0x204250
  | 9 => 0x204250
  | 10 => 0x204310
  | 11 => 0x2043b0
  | 12 => 0x2045f0
  | 13 => 0x2047c0
  | 14 => 0x204960
  | 15 => 0x204ab0
  | 16 => 0x204d20
  | 17 => 0x204e80
  | 18 => 0x201090
  | 19 => 0x201190
  | 20 => 0x201340
  | 21 => 0x2013a0
  | 22 => 0x2013f0
  | 23 => 0x201980
  | 24 => 0x201c50
  | 25 => 0x201d60
  | 26 => 0x201d80
  | 27 => 0x202cc0
  | 28 => 0x202df0
  | 29 => 0x202ec0
  | 30 => 0x208680
  | 31 => 0x201e50
  | 32 => 0x206da0
  | 33 => 0x206bc0
  | 34 => 0x2094b0
  | 35 => 0x200a30
  | 36 => 0x200a30
  | _ => 0x208298

def popSite (n : Nat) : Addr :=
  match n with
  | 19 => 0x208452
  | 34 => 0x2084d4
  | 35 => 0x2084fe
  | 36 => 0x2084fe
  | _ => landing n

theorem tail2084da : TailCall 0x2084da 0x202520 :=
  tail_call ip2084da ip2084db (by decide) (by decide +kernel) (by decide)

theorem tail2082d4 : TailCall 0x2082d4 0x202720 :=
  tail_call ip2082d4 ip2082d5 (by decide) (by decide +kernel) (by decide)

theorem tail2083b2 : TailCall 0x2083b2 0x2028c0 :=
  tail_call ip2083b2 ip2083b3 (by decide) (by decide +kernel) (by decide)

theorem tail208476 : TailCall 0x208476 0x2029c0 :=
  tail_call ip208476 ip208477 (by decide) (by decide +kernel) (by decide)

theorem tail208354 : TailCall 0x208354 0x203c70 :=
  tail_call ip208354 ip208355 (by decide) (by decide +kernel) (by decide)

theorem tail20845e : TailCall 0x20845e 0x202ac0 :=
  tail_call ip20845e ip20845f (by decide) (by decide +kernel) (by decide)

theorem tail2083f8 : TailCall 0x2083f8 0x202b30 :=
  tail_call ip2083f8 ip2083f9 (by decide) (by decide +kernel) (by decide)

theorem tail2084e0 : TailCall 0x2084e0 0x202c00 :=
  tail_call ip2084e0 ip2084e1 (by decide) (by decide +kernel) (by decide)

theorem tail20843e : TailCall 0x20843e 0x204250 :=
  tail_call ip20843e ip20843f (by decide) (by decide +kernel) (by decide)

theorem tail20831a : TailCall 0x20831a 0x204310 :=
  tail_call ip20831a ip20831b (by decide) (by decide +kernel) (by decide)

theorem tail2083d2 : TailCall 0x2083d2 0x2043b0 :=
  tail_call ip2083d2 ip2083d3 (by decide) (by decide +kernel) (by decide)

theorem tail208482 : TailCall 0x208482 0x2045f0 :=
  tail_call ip208482 ip208483 (by decide) (by decide +kernel) (by decide)

theorem tail208388 : TailCall 0x208388 0x2047c0 :=
  tail_call ip208388 ip208389 (by decide) (by decide +kernel) (by decide)

theorem tail20846a : TailCall 0x20846a 0x204960 :=
  tail_call ip20846a ip20846b (by decide) (by decide +kernel) (by decide)

theorem tail20842c : TailCall 0x20842c 0x204ab0 :=
  tail_call ip20842c ip20842d (by decide) (by decide +kernel) (by decide)

theorem tail2084ec : TailCall 0x2084ec 0x204d20 :=
  tail_call ip2084ec ip2084ed (by decide) (by decide +kernel) (by decide)

theorem tail2084f8 : TailCall 0x2084f8 0x204e80 :=
  tail_call ip2084f8 ip2084f9 (by decide) (by decide +kernel) (by decide)

theorem tail2082fa : TailCall 0x2082fa 0x201090 :=
  tail_call ip2082fa ip2082fb (by decide) (by decide +kernel) (by decide)

theorem tail208452 : TailCall 0x208452 0x201190 :=
  tail_call ip208452 ip208453 (by decide) (by decide +kernel) (by decide)

theorem tail2083c2 : TailCall 0x2083c2 0x201340 :=
  tail_call ip2083c2 ip2083c3 (by decide) (by decide +kernel) (by decide)

theorem tail20847c : TailCall 0x20847c 0x2013a0 :=
  tail_call ip20847c ip20847d (by decide) (by decide +kernel) (by decide)

theorem tail20836e : TailCall 0x20836e 0x2013f0 :=
  tail_call ip20836e ip20836f (by decide) (by decide +kernel) (by decide)

theorem tail208464 : TailCall 0x208464 0x201980 :=
  tail_call ip208464 ip208465 (by decide) (by decide +kernel) (by decide)

theorem tail208412 : TailCall 0x208412 0x201c50 :=
  tail_call ip208412 ip208413 (by decide) (by decide +kernel) (by decide)

theorem tail2084e6 : TailCall 0x2084e6 0x201d60 :=
  tail_call ip2084e6 ip2084e7 (by decide) (by decide +kernel) (by decide)

theorem tail2084f2 : TailCall 0x2084f2 0x201d80 :=
  tail_call ip2084f2 ip2084f3 (by decide) (by decide +kernel) (by decide)

theorem tail20833a : TailCall 0x20833a 0x202cc0 :=
  tail_call ip20833a ip20833b (by decide) (by decide +kernel) (by decide)

theorem tail208458 : TailCall 0x208458 0x202df0 :=
  tail_call ip208458 ip208459 (by decide) (by decide +kernel) (by decide)

theorem tail2083e2 : TailCall 0x2083e2 0x202ec0 :=
  tail_call ip2083e2 ip2083e3 (by decide) (by decide +kernel) (by decide)

theorem tail208488 : TailCall 0x208488 0x208680 :=
  tail_call ip208488 ip208489 (by decide) (by decide +kernel) (by decide)

theorem tail2083a2 : TailCall 0x2083a2 0x201e50 :=
  tail_call ip2083a2 ip2083a3 (by decide) (by decide +kernel) (by decide)

theorem tail208470 : TailCall 0x208470 0x206da0 :=
  tail_call ip208470 ip208471 (by decide) (by decide +kernel) (by decide)

theorem tail208438 : TailCall 0x208438 0x206bc0 :=
  tail_call ip208438 ip208439 (by decide) (by decide +kernel) (by decide)

theorem tail2084d4 : TailCall 0x2084d4 0x2094b0 :=
  tail_call ip2084d4 ip2084d5 (by decide) (by decide +kernel) (by decide)

theorem tail2084fe : TailCall 0x2084fe 0x200a30 :=
  tail_call ip2084fe ip2084ff (by decide) (by decide +kernel) (by decide)

theorem to_handler (n : Nat) (bound : n < 37) :
    TailCall (popSite n) (handler n) := by
  by_cases h0 : n = 0
  · subst n; exact tail2084da
  by_cases h1 : n = 1
  · subst n; exact tail2082d4
  by_cases h2 : n = 2
  · subst n; exact tail2083b2
  by_cases h3 : n = 3
  · subst n; exact tail208476
  by_cases h4 : n = 4
  · subst n; exact tail208354
  by_cases h5 : n = 5
  · subst n; exact tail20845e
  by_cases h6 : n = 6
  · subst n; exact tail2083f8
  by_cases h7 : n = 7
  · subst n; exact tail2084e0
  by_cases h8 : n = 8
  · subst n; exact tail20843e
  by_cases h9 : n = 9
  · subst n; exact tail20843e
  by_cases h10 : n = 10
  · subst n; exact tail20831a
  by_cases h11 : n = 11
  · subst n; exact tail2083d2
  by_cases h12 : n = 12
  · subst n; exact tail208482
  by_cases h13 : n = 13
  · subst n; exact tail208388
  by_cases h14 : n = 14
  · subst n; exact tail20846a
  by_cases h15 : n = 15
  · subst n; exact tail20842c
  by_cases h16 : n = 16
  · subst n; exact tail2084ec
  by_cases h17 : n = 17
  · subst n; exact tail2084f8
  by_cases h18 : n = 18
  · subst n; exact tail2082fa
  by_cases h19 : n = 19
  · subst n; exact tail208452
  by_cases h20 : n = 20
  · subst n; exact tail2083c2
  by_cases h21 : n = 21
  · subst n; exact tail20847c
  by_cases h22 : n = 22
  · subst n; exact tail20836e
  by_cases h23 : n = 23
  · subst n; exact tail208464
  by_cases h24 : n = 24
  · subst n; exact tail208412
  by_cases h25 : n = 25
  · subst n; exact tail2084e6
  by_cases h26 : n = 26
  · subst n; exact tail2084f2
  by_cases h27 : n = 27
  · subst n; exact tail20833a
  by_cases h28 : n = 28
  · subst n; exact tail208458
  by_cases h29 : n = 29
  · subst n; exact tail2083e2
  by_cases h30 : n = 30
  · subst n; exact tail208488
  by_cases h31 : n = 31
  · subst n; exact tail2083a2
  by_cases h32 : n = 32
  · subst n; exact tail208470
  by_cases h33 : n = 33
  · subst n; exact tail208438
  by_cases h34 : n = 34
  · subst n; exact tail2084d4
  by_cases h35 : n = 35
  · subst n; exact tail2084fe
  by_cases h36 : n = 36
  · subst n; exact tail2084fe
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
