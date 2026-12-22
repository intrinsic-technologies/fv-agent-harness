import Kernel.Proofs.SysTransitionBranches
import Kernel.Proofs.SysTransitionSites208280
import Kernel.Proofs.SysTransitionSites2082ea
import Kernel.Proofs.SysTransitionSites20835e
import Kernel.Proofs.SysTransitionSites2083d3
import Kernel.Proofs.SysTransitionSites20843f
import Kernel.Proofs.SysTransitionSites2084d2

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def landing : Nat → Addr
  | 0 => 0x2084da
  | 1 => 0x2082d4
  | 2 => 0x2083b2
  | 3 => 0x208476
  | 4 => 0x208354
  | 5 => 0x20845e
  | 6 => 0x2083f8
  | 7 => 0x2084e0
  | 8 => 0x20843e
  | 9 => 0x20843e
  | 10 => 0x20831a
  | 11 => 0x2083d2
  | 12 => 0x208482
  | 13 => 0x208388
  | 14 => 0x20846a
  | 15 => 0x20842c
  | 16 => 0x2084ec
  | 17 => 0x2084f8
  | 18 => 0x2082fa
  | 19 => 0x208444
  | 20 => 0x2083c2
  | 21 => 0x20847c
  | 22 => 0x20836e
  | 23 => 0x208464
  | 24 => 0x208412
  | 25 => 0x2084e6
  | 26 => 0x2084f2
  | 27 => 0x20833a
  | 28 => 0x208458
  | 29 => 0x2083e2
  | 30 => 0x208488
  | 31 => 0x2083a2
  | 32 => 0x208470
  | 33 => 0x208438
  | 34 => 0x20848e
  | 35 => 0x20848e
  | 36 => 0x20848e
  | _ => 0x208298

theorem routeRead : Route 0x2082af 0x2084da 0 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 0) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 0) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x2082c1) (r := 0) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083a8) (fall := 0x2082cb) (c := 0x2082cb) (r := 0) ip2082c1 ip2082c5 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := test_near (taken := 0x2084da) (fall := 0x2082d4) (c := 0x2084da) (r := 0) ip2082cb ip2082ce (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeWrite : Route 0x2082af 0x2082d4 1 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 1) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 1) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x2082c1) (r := 1) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083a8) (fall := 0x2082cb) (c := 0x2082cb) (r := 1) ip2082c1 ip2082c5 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := test_near (taken := 0x2084da) (fall := 0x2082d4) (c := 0x2082d4) (r := 1) ip2082cb ip2082ce (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeReadv : Route 0x2082af 0x2083b2 2 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 2) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 2) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x2082c1) (r := 2) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083a8) (fall := 0x2082cb) (c := 0x2083a8) (r := 2) ip2082c1 ip2082c5 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208476) (fall := 0x2083b2) (c := 0x2083b2) (r := 2) ip2083a8 ip2083ac (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeWritev : Route 0x2082af 0x208476 3 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 3) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 3) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x2082c1) (r := 3) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083a8) (fall := 0x2082cb) (c := 0x2083a8) (r := 3) ip2082c1 ip2082c5 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208476) (fall := 0x2083b2) (c := 0x208476) (r := 3) ip2083a8 ip2083ac (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeOpen : Route 0x2082af 0x208354 4 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 4) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 4) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x208340) (r := 4) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083e8) (fall := 0x20834a) (c := 0x20834a) (r := 4) ip208340 ip208344 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20845e) (fall := 0x208354) (c := 0x208354) (r := 4) ip20834a ip20834e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeClose : Route 0x2082af 0x20845e 5 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 5) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 5) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x208340) (r := 5) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083e8) (fall := 0x20834a) (c := 0x20834a) (r := 5) ip208340 ip208344 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20845e) (fall := 0x208354) (c := 0x20845e) (r := 5) ip20834a ip20834e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeLseek : Route 0x2082af 0x2083f8 6 12 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 6) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 6) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x208340) (r := 6) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083e8) (fall := 0x20834a) (c := 0x2083e8) (r := 6) ip208340 ip208344 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084e0) (fall := 0x2083f2) (c := 0x2083f2) (r := 6) ip2083e8 ip2083ec (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e5 := compare_short (taken := 0x20843e) (fall := 0x2083f8) (c := 0x2083f8) (r := 6) ip2083f2 ip2083f6 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)

theorem routeFstat : Route 0x2082af 0x2084e0 7 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 7) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 7) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x208340) (r := 7) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083e8) (fall := 0x20834a) (c := 0x2083e8) (r := 7) ip208340 ip208344 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084e0) (fall := 0x2083f2) (c := 0x2084e0) (r := 7) ip2083e8 ip2083ec (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeStat : Route 0x2082af 0x20843e 8 12 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 8) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x2082bb) (r := 8) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208340) (fall := 0x2082c1) (c := 0x208340) (r := 8) ip2082bb ip2082bf (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083e8) (fall := 0x20834a) (c := 0x2083e8) (r := 8) ip208340 ip208344 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084e0) (fall := 0x2083f2) (c := 0x2083f2) (r := 8) ip2083e8 ip2083ec (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e5 := compare_short (taken := 0x20843e) (fall := 0x2083f8) (c := 0x20843e) (r := 8) ip2083f2 ip2083f6 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)

theorem routeLstat : Route 0x2082af 0x20843e 9 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 9) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 9) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208306) (r := 9) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083c8) (fall := 0x208310) (c := 0x208310) (r := 9) ip208306 ip20830a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20843e) (fall := 0x20831a) (c := 0x20843e) (r := 9) ip208310 ip208314 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeChmod : Route 0x2082af 0x20831a 10 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 10) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 10) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208306) (r := 10) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083c8) (fall := 0x208310) (c := 0x208310) (r := 10) ip208306 ip20830a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20843e) (fall := 0x20831a) (c := 0x20831a) (r := 10) ip208310 ip208314 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeGetdents64 : Route 0x2082af 0x2083d2 11 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 11) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 11) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208306) (r := 11) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083c8) (fall := 0x208310) (c := 0x2083c8) (r := 11) ip208306 ip20830a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208482) (fall := 0x2083d2) (c := 0x2083d2) (r := 11) ip2083c8 ip2083cc (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeMkdir : Route 0x2082af 0x208482 12 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 12) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 12) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208306) (r := 12) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083c8) (fall := 0x208310) (c := 0x2083c8) (r := 12) ip208306 ip20830a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208482) (fall := 0x2083d2) (c := 0x208482) (r := 12) ip2083c8 ip2083cc (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeRmdir : Route 0x2082af 0x208388 13 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 13) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 13) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208374) (r := 13) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208418) (fall := 0x20837e) (c := 0x20837e) (r := 13) ip208374 ip208378 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20846a) (fall := 0x208388) (c := 0x208388) (r := 13) ip20837e ip208382 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeUnlink : Route 0x2082af 0x20846a 14 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 14) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 14) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208374) (r := 14) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208418) (fall := 0x20837e) (c := 0x20837e) (r := 14) ip208374 ip208378 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20846a) (fall := 0x208388) (c := 0x20846a) (r := 14) ip20837e ip208382 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeRename : Route 0x2082af 0x20842c 15 12 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 15) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 15) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208374) (r := 15) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208418) (fall := 0x20837e) (c := 0x208418) (r := 15) ip208374 ip208378 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084ec) (fall := 0x208422) (c := 0x208422) (r := 15) ip208418 ip20841c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e5 := compare_near (taken := 0x2084f8) (fall := 0x20842c) (c := 0x20842c) (r := 15) ip208422 ip208426 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)

theorem routeChdir : Route 0x2082af 0x2084ec 16 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 16) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 16) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208374) (r := 16) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208418) (fall := 0x20837e) (c := 0x208418) (r := 16) ip208374 ip208378 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084ec) (fall := 0x208422) (c := 0x2084ec) (r := 16) ip208418 ip20841c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeGetcwd : Route 0x2082af 0x2084f8 17 12 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082b5) (r := 17) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208300) (fall := 0x2082bb) (c := 0x208300) (r := 17) ip2082b5 ip2082b9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x208374) (fall := 0x208306) (c := 0x208374) (r := 17) ip208300 ip208304 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208418) (fall := 0x20837e) (c := 0x208418) (r := 17) ip208374 ip208378 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084ec) (fall := 0x208422) (c := 0x208422) (r := 17) ip208418 ip20841c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e5 := compare_near (taken := 0x2084f8) (fall := 0x20842c) (c := 0x2084f8) (r := 17) ip208422 ip208426 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)

theorem routeBrk : Route 0x2082af 0x2082fa 18 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 18) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 18) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x2082e6) (r := 18) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083b8) (fall := 0x2082f0) (c := 0x2082f0) (r := 18) ip2082e6 ip2082ea (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208444) (fall := 0x2082fa) (c := 0x2082fa) (r := 18) ip2082f0 ip2082f4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeMmap : Route 0x2082af 0x208444 19 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 19) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 19) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x2082e6) (r := 19) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083b8) (fall := 0x2082f0) (c := 0x2082f0) (r := 19) ip2082e6 ip2082ea (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208444) (fall := 0x2082fa) (c := 0x208444) (r := 19) ip2082f0 ip2082f4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeMunmap : Route 0x2082af 0x2083c2 20 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 20) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 20) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x2082e6) (r := 20) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083b8) (fall := 0x2082f0) (c := 0x2083b8) (r := 20) ip2082e6 ip2082ea (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20847c) (fall := 0x2083c2) (c := 0x2083c2) (r := 20) ip2083b8 ip2083bc (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeArchPrctl : Route 0x2082af 0x20847c 21 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 21) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 21) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x2082e6) (r := 21) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083b8) (fall := 0x2082f0) (c := 0x2083b8) (r := 21) ip2082e6 ip2082ea (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x20847c) (fall := 0x2083c2) (c := 0x20847c) (r := 21) ip2083b8 ip2083bc (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeFork : Route 0x2082af 0x20836e 22 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 22) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 22) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x20835a) (r := 22) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083fe) (fall := 0x208364) (c := 0x208364) (r := 22) ip20835a ip20835e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208464) (fall := 0x20836e) (c := 0x20836e) (r := 22) ip208364 ip208368 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeExecve : Route 0x2082af 0x208464 23 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 23) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 23) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x20835a) (r := 23) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083fe) (fall := 0x208364) (c := 0x208364) (r := 23) ip20835a ip20835e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208464) (fall := 0x20836e) (c := 0x208464) (r := 23) ip208364 ip208368 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeWait4 : Route 0x2082af 0x208412 24 12 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 24) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 24) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x20835a) (r := 24) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083fe) (fall := 0x208364) (c := 0x2083fe) (r := 24) ip20835a ip20835e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084e6) (fall := 0x208408) (c := 0x208408) (r := 24) ip2083fe ip208402 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e5 := compare_near (taken := 0x2084f2) (fall := 0x208412) (c := 0x208412) (r := 24) ip208408 ip20840c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)

theorem routeExitGroup : Route 0x2082af 0x2084e6 25 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 25) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 25) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x20835a) (r := 25) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083fe) (fall := 0x208364) (c := 0x2083fe) (r := 25) ip20835a ip20835e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084e6) (fall := 0x208408) (c := 0x2084e6) (r := 25) ip2083fe ip208402 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeKill : Route 0x2082af 0x2084f2 26 12 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 26) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x2082e0) (r := 26) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20835a) (fall := 0x2082e6) (c := 0x20835a) (r := 26) ip2082e0 ip2082e4 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083fe) (fall := 0x208364) (c := 0x2083fe) (r := 26) ip20835a ip20835e (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x2084e6) (fall := 0x208408) (c := 0x208408) (r := 26) ip2083fe ip208402 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e5 := compare_near (taken := 0x2084f2) (fall := 0x208412) (c := 0x2084f2) (r := 26) ip208408 ip20840c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5)

theorem routePipe2 : Route 0x2082af 0x20833a 27 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 27) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 27) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x208326) (r := 27) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083d8) (fall := 0x208330) (c := 0x208330) (r := 27) ip208326 ip20832a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208458) (fall := 0x20833a) (c := 0x20833a) (r := 27) ip208330 ip208334 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeDup2 : Route 0x2082af 0x208458 28 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 28) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 28) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x208326) (r := 28) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083d8) (fall := 0x208330) (c := 0x208330) (r := 28) ip208326 ip20832a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208458) (fall := 0x20833a) (c := 0x208458) (r := 28) ip208330 ip208334 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeFcntl : Route 0x2082af 0x2083e2 29 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 29) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 29) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x208326) (r := 29) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083d8) (fall := 0x208330) (c := 0x2083d8) (r := 29) ip208326 ip20832a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208488) (fall := 0x2083e2) (c := 0x2083e2) (r := 29) ip2083d8 ip2083dc (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routePoll : Route 0x2082af 0x208488 30 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 30) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 30) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x208326) (r := 30) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x2083d8) (fall := 0x208330) (c := 0x2083d8) (r := 30) ip208326 ip20832a (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208488) (fall := 0x2083e2) (c := 0x208488) (r := 30) ip2083d8 ip2083dc (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeGetpid : Route 0x2082af 0x2083a2 31 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 31) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 31) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x20838e) (r := 31) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208432) (fall := 0x208398) (c := 0x208398) (r := 31) ip20838e ip208392 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208470) (fall := 0x2083a2) (c := 0x2083a2) (r := 31) ip208398 ip20839c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeClockGettime : Route 0x2082af 0x208470 32 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 32) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 32) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x20838e) (r := 32) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208432) (fall := 0x208398) (c := 0x208398) (r := 32) ip20838e ip208392 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_near (taken := 0x208470) (fall := 0x2083a2) (c := 0x208470) (r := 32) ip208398 ip20839c (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeGetrandom : Route 0x2082af 0x208438 33 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 33) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 33) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x20838e) (r := 33) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208432) (fall := 0x208398) (c := 0x208432) (r := 33) ip20838e ip208392 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_short (taken := 0x20848e) (fall := 0x208438) (c := 0x208438) (r := 33) ip208432 ip208436 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeNetTx : Route 0x2082af 0x20848e 34 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 34) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 34) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x20838e) (r := 34) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208432) (fall := 0x208398) (c := 0x208432) (r := 34) ip20838e ip208392 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_short (taken := 0x20848e) (fall := 0x208438) (c := 0x20848e) (r := 34) ip208432 ip208436 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeNetRx : Route 0x2082af 0x20848e 35 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 35) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 35) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x20838e) (r := 35) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208432) (fall := 0x208398) (c := 0x208432) (r := 35) ip20838e ip208392 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_short (taken := 0x20848e) (fall := 0x208438) (c := 0x20848e) (r := 35) ip208432 ip208436 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routeReadApiToken : Route 0x2082af 0x20848e 36 10 := by
  have e0 := compare_short (taken := 0x2082da) (fall := 0x2082b5) (c := 0x2082da) (r := 36) ip2082af ip2082b3 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e1 := compare_short (taken := 0x208320) (fall := 0x2082e0) (c := 0x208320) (r := 36) ip2082da ip2082de (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e2 := compare_short (taken := 0x20838e) (fall := 0x208326) (c := 0x20838e) (r := 36) ip208320 ip208324 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e3 := compare_near (taken := 0x208432) (fall := 0x208398) (c := 0x208432) (r := 36) ip20838e ip208392 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have e4 := compare_short (taken := 0x20848e) (fall := 0x208438) (c := 0x20848e) (r := 36) ip208432 ip208436 (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4)

theorem routed (n : Nat) (bound : n < 37) :
    ∃ cost, Route 0x2082af (landing n) (BitVec.ofNat 64 n) cost := by
  by_cases h0 : n = 0
  · subst n; exact ⟨10,routeRead⟩
  by_cases h1 : n = 1
  · subst n; exact ⟨10,routeWrite⟩
  by_cases h2 : n = 2
  · subst n; exact ⟨10,routeReadv⟩
  by_cases h3 : n = 3
  · subst n; exact ⟨10,routeWritev⟩
  by_cases h4 : n = 4
  · subst n; exact ⟨10,routeOpen⟩
  by_cases h5 : n = 5
  · subst n; exact ⟨10,routeClose⟩
  by_cases h6 : n = 6
  · subst n; exact ⟨12,routeLseek⟩
  by_cases h7 : n = 7
  · subst n; exact ⟨10,routeFstat⟩
  by_cases h8 : n = 8
  · subst n; exact ⟨12,routeStat⟩
  by_cases h9 : n = 9
  · subst n; exact ⟨10,routeLstat⟩
  by_cases h10 : n = 10
  · subst n; exact ⟨10,routeChmod⟩
  by_cases h11 : n = 11
  · subst n; exact ⟨10,routeGetdents64⟩
  by_cases h12 : n = 12
  · subst n; exact ⟨10,routeMkdir⟩
  by_cases h13 : n = 13
  · subst n; exact ⟨10,routeRmdir⟩
  by_cases h14 : n = 14
  · subst n; exact ⟨10,routeUnlink⟩
  by_cases h15 : n = 15
  · subst n; exact ⟨12,routeRename⟩
  by_cases h16 : n = 16
  · subst n; exact ⟨10,routeChdir⟩
  by_cases h17 : n = 17
  · subst n; exact ⟨12,routeGetcwd⟩
  by_cases h18 : n = 18
  · subst n; exact ⟨10,routeBrk⟩
  by_cases h19 : n = 19
  · subst n; exact ⟨10,routeMmap⟩
  by_cases h20 : n = 20
  · subst n; exact ⟨10,routeMunmap⟩
  by_cases h21 : n = 21
  · subst n; exact ⟨10,routeArchPrctl⟩
  by_cases h22 : n = 22
  · subst n; exact ⟨10,routeFork⟩
  by_cases h23 : n = 23
  · subst n; exact ⟨10,routeExecve⟩
  by_cases h24 : n = 24
  · subst n; exact ⟨12,routeWait4⟩
  by_cases h25 : n = 25
  · subst n; exact ⟨10,routeExitGroup⟩
  by_cases h26 : n = 26
  · subst n; exact ⟨12,routeKill⟩
  by_cases h27 : n = 27
  · subst n; exact ⟨10,routePipe2⟩
  by_cases h28 : n = 28
  · subst n; exact ⟨10,routeDup2⟩
  by_cases h29 : n = 29
  · subst n; exact ⟨10,routeFcntl⟩
  by_cases h30 : n = 30
  · subst n; exact ⟨10,routePoll⟩
  by_cases h31 : n = 31
  · subst n; exact ⟨10,routeGetpid⟩
  by_cases h32 : n = 32
  · subst n; exact ⟨10,routeClockGettime⟩
  by_cases h33 : n = 33
  · subst n; exact ⟨10,routeGetrandom⟩
  by_cases h34 : n = 34
  · subst n; exact ⟨10,routeNetTx⟩
  by_cases h35 : n = 35
  · subst n; exact ⟨10,routeNetRx⟩
  by_cases h36 : n = 36
  · subst n; exact ⟨10,routeReadApiToken⟩
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
