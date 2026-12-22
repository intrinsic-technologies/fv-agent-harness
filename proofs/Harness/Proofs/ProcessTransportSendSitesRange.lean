import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure SenderEntrySites (r : KernelRun) (t : Nat) : Prop where
  at3f4 : ExecutesSite r t 0x3f4
  at3f5 : ExecutesSite r t 0x3f5
  at3f8 : ExecutesSite r t 0x3f8
  at3fa : ExecutesSite r t 0x3fa
  at3fc : ExecutesSite r t 0x3fc
  at3fe : ExecutesSite r t 0x3fe
  at400 : ExecutesSite r t 0x400
  at401 : ExecutesSite r t 0x401
  at405 : ExecutesSite r t 0x405
  at407 : ExecutesSite r t 0x407
  at40a : ExecutesSite r t 0x40a
  at40e : ExecutesSite r t 0x40e
  at412 : ExecutesSite r t 0x412
  at419 : ExecutesSite r t 0x419
  at41b : ExecutesSite r t 0x41b
  at422 : ExecutesSite r t 0x422
  at429 : ExecutesSite r t 0x429
  at433 : ExecutesSite r t 0x433
  at438 : ExecutesSite r t 0x438
  at43d : ExecutesSite r t 0x43d
  at440 : ExecutesSite r t 0x440
  at443 : ExecutesSite r t 0x443
  at447 : ExecutesSite r t 0x447
  at44b : ExecutesSite r t 0x44b
  at44f : ExecutesSite r t 0x44f
  at454 : ExecutesSite r t 0x454
  at458 : ExecutesSite r t 0x458
  at45c : ExecutesSite r t 0x45c
  at461 : ExecutesSite r t 0x461
  at468 : ExecutesSite r t 0x468
  at46f : ExecutesSite r t 0x46f
  at474 : ExecutesSite r t 0x474
  at477 : ExecutesSite r t 0x477
  at47c : ExecutesSite r t 0x47c
  at483 : ExecutesSite r t 0x483

theorem SenderEntrySites.range {r : KernelRun} {t : Nat} (h : SenderEntrySites r t) :
    SiteRange r t 0x3f4 0x48a :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3f5) (h.at3f4) (by decide +kernel))
    (SiteRange.one (b := 0x3f8) (h.at3f5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x3fa) (h.at3f8) (by decide +kernel))
    (SiteRange.one (b := 0x3fc) (h.at3fa) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3fe) (h.at3fc) (by decide +kernel))
    (SiteRange.one (b := 0x400) (h.at3fe) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x401) (h.at400) (by decide +kernel))
    (SiteRange.one (b := 0x405) (h.at401) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x407) (h.at405) (by decide +kernel))
    (SiteRange.one (b := 0x40a) (h.at407) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x40e) (h.at40a) (by decide +kernel))
    (SiteRange.one (b := 0x412) (h.at40e) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x419) (h.at412) (by decide +kernel))
    (SiteRange.one (b := 0x41b) (h.at419) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x422) (h.at41b) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x429) (h.at422) (by decide +kernel))
    (SiteRange.one (b := 0x433) (h.at429) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x438) (h.at433) (by decide +kernel))
    (SiteRange.one (b := 0x43d) (h.at438) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x440) (h.at43d) (by decide +kernel))
    (SiteRange.one (b := 0x443) (h.at440) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x447) (h.at443) (by decide +kernel))
    (SiteRange.one (b := 0x44b) (h.at447) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x44f) (h.at44b) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x454) (h.at44f) (by decide +kernel))
    (SiteRange.one (b := 0x458) (h.at454) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x45c) (h.at458) (by decide +kernel))
    (SiteRange.one (b := 0x461) (h.at45c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x468) (h.at461) (by decide +kernel))
    (SiteRange.one (b := 0x46f) (h.at468) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x474) (h.at46f) (by decide +kernel))
    (SiteRange.one (b := 0x477) (h.at474) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x47c) (h.at477) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x483) (h.at47c) (by decide +kernel))
    (SiteRange.one (b := 0x48a) (h.at483) (by decide +kernel))))))))

structure SenderHeaderSites (r : KernelRun) (t : Nat) : Prop where
  at48a : ExecutesSite r t 0x48a
  at48f : ExecutesSite r t 0x48f
  at494 : ExecutesSite r t 0x494
  at49e : ExecutesSite r t 0x49e
  at4a3 : ExecutesSite r t 0x4a3
  at4a9 : ExecutesSite r t 0x4a9
  at4af : ExecutesSite r t 0x4af
  at4b6 : ExecutesSite r t 0x4b6
  at4bc : ExecutesSite r t 0x4bc
  at4c2 : ExecutesSite r t 0x4c2
  at4cc : ExecutesSite r t 0x4cc
  at4d5 : ExecutesSite r t 0x4d5
  at4dc : ExecutesSite r t 0x4dc
  at4df : ExecutesSite r t 0x4df
  at4e2 : ExecutesSite r t 0x4e2
  at4e5 : ExecutesSite r t 0x4e5
  at4e7 : ExecutesSite r t 0x4e7
  at4ed : ExecutesSite r t 0x4ed
  at4f4 : ExecutesSite r t 0x4f4
  at4f7 : ExecutesSite r t 0x4f7
  at4fa : ExecutesSite r t 0x4fa
  at4fd : ExecutesSite r t 0x4fd
  at4ff : ExecutesSite r t 0x4ff
  at505 : ExecutesSite r t 0x505
  at507 : ExecutesSite r t 0x507
  at50e : ExecutesSite r t 0x50e
  at514 : ExecutesSite r t 0x514
  at518 : ExecutesSite r t 0x518
  at51b : ExecutesSite r t 0x51b
  at51d : ExecutesSite r t 0x51d
  at521 : ExecutesSite r t 0x521
  at525 : ExecutesSite r t 0x525
  at527 : ExecutesSite r t 0x527
  at52d : ExecutesSite r t 0x52d
  at52f : ExecutesSite r t 0x52f

theorem SenderHeaderSites.range {r : KernelRun} {t : Nat} (h : SenderHeaderSites r t) :
    SiteRange r t 0x48a 0x534 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x48f) (h.at48a) (by decide +kernel))
    (SiteRange.one (b := 0x494) (h.at48f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x49e) (h.at494) (by decide +kernel))
    (SiteRange.one (b := 0x4a3) (h.at49e) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x4a9) (h.at4a3) (by decide +kernel))
    (SiteRange.one (b := 0x4af) (h.at4a9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x4b6) (h.at4af) (by decide +kernel))
    (SiteRange.one (b := 0x4bc) (h.at4b6) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x4c2) (h.at4bc) (by decide +kernel))
    (SiteRange.one (b := 0x4cc) (h.at4c2) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x4d5) (h.at4cc) (by decide +kernel))
    (SiteRange.one (b := 0x4dc) (h.at4d5) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x4df) (h.at4dc) (by decide +kernel))
    (SiteRange.one (b := 0x4e2) (h.at4df) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x4e5) (h.at4e2) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x4e7) (h.at4e5) (by decide +kernel))
    (SiteRange.one (b := 0x4ed) (h.at4e7) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x4f4) (h.at4ed) (by decide +kernel))
    (SiteRange.one (b := 0x4f7) (h.at4f4) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x4fa) (h.at4f7) (by decide +kernel))
    (SiteRange.one (b := 0x4fd) (h.at4fa) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x4ff) (h.at4fd) (by decide +kernel))
    (SiteRange.one (b := 0x505) (h.at4ff) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x507) (h.at505) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x50e) (h.at507) (by decide +kernel))
    (SiteRange.one (b := 0x514) (h.at50e) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x518) (h.at514) (by decide +kernel))
    (SiteRange.one (b := 0x51b) (h.at518) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x51d) (h.at51b) (by decide +kernel))
    (SiteRange.one (b := 0x521) (h.at51d) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x525) (h.at521) (by decide +kernel))
    (SiteRange.one (b := 0x527) (h.at525) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x52d) (h.at527) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x52f) (h.at52d) (by decide +kernel))
    (SiteRange.one (b := 0x534) (h.at52f) (by decide +kernel))))))))

structure SenderIpSites (r : KernelRun) (t : Nat) : Prop where
  at534 : ExecutesSite r t 0x534
  at537 : ExecutesSite r t 0x537
  at53b : ExecutesSite r t 0x53b
  at53d : ExecutesSite r t 0x53d
  at540 : ExecutesSite r t 0x540
  at542 : ExecutesSite r t 0x542
  at544 : ExecutesSite r t 0x544
  at546 : ExecutesSite r t 0x546
  at54a : ExecutesSite r t 0x54a
  at551 : ExecutesSite r t 0x551
  at555 : ExecutesSite r t 0x555
  at55c : ExecutesSite r t 0x55c
  at563 : ExecutesSite r t 0x563
  at56a : ExecutesSite r t 0x56a
  at570 : ExecutesSite r t 0x570
  at576 : ExecutesSite r t 0x576
  at579 : ExecutesSite r t 0x579
  at57b : ExecutesSite r t 0x57b
  at57e : ExecutesSite r t 0x57e
  at584 : ExecutesSite r t 0x584
  at586 : ExecutesSite r t 0x586
  at589 : ExecutesSite r t 0x589
  at58f : ExecutesSite r t 0x58f
  at595 : ExecutesSite r t 0x595
  at59b : ExecutesSite r t 0x59b
  at59e : ExecutesSite r t 0x59e
  at5a1 : ExecutesSite r t 0x5a1
  at5a4 : ExecutesSite r t 0x5a4
  at5aa : ExecutesSite r t 0x5aa
  at5ac : ExecutesSite r t 0x5ac
  at5af : ExecutesSite r t 0x5af
  at5b6 : ExecutesSite r t 0x5b6
  at5b8 : ExecutesSite r t 0x5b8
  at5bb : ExecutesSite r t 0x5bb
  at5c2 : ExecutesSite r t 0x5c2

theorem SenderIpSites.range {r : KernelRun} {t : Nat} (h : SenderIpSites r t) :
    SiteRange r t 0x534 0x5c8 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x537) (h.at534) (by decide +kernel))
    (SiteRange.one (b := 0x53b) (h.at537) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x53d) (h.at53b) (by decide +kernel))
    (SiteRange.one (b := 0x540) (h.at53d) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x542) (h.at540) (by decide +kernel))
    (SiteRange.one (b := 0x544) (h.at542) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x546) (h.at544) (by decide +kernel))
    (SiteRange.one (b := 0x54a) (h.at546) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x551) (h.at54a) (by decide +kernel))
    (SiteRange.one (b := 0x555) (h.at551) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x55c) (h.at555) (by decide +kernel))
    (SiteRange.one (b := 0x563) (h.at55c) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x56a) (h.at563) (by decide +kernel))
    (SiteRange.one (b := 0x570) (h.at56a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x576) (h.at570) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x579) (h.at576) (by decide +kernel))
    (SiteRange.one (b := 0x57b) (h.at579) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x57e) (h.at57b) (by decide +kernel))
    (SiteRange.one (b := 0x584) (h.at57e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x586) (h.at584) (by decide +kernel))
    (SiteRange.one (b := 0x589) (h.at586) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x58f) (h.at589) (by decide +kernel))
    (SiteRange.one (b := 0x595) (h.at58f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x59b) (h.at595) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x59e) (h.at59b) (by decide +kernel))
    (SiteRange.one (b := 0x5a1) (h.at59e) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x5a4) (h.at5a1) (by decide +kernel))
    (SiteRange.one (b := 0x5aa) (h.at5a4) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x5ac) (h.at5aa) (by decide +kernel))
    (SiteRange.one (b := 0x5af) (h.at5ac) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x5b6) (h.at5af) (by decide +kernel))
    (SiteRange.one (b := 0x5b8) (h.at5b6) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x5bb) (h.at5b8) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x5c2) (h.at5bb) (by decide +kernel))
    (SiteRange.one (b := 0x5c8) (h.at5c2) (by decide +kernel))))))))

structure SenderTcpSites (r : KernelRun) (t : Nat) : Prop where
  at5c8 : ExecutesSite r t 0x5c8
  at5ce : ExecutesSite r t 0x5ce
  at5d2 : ExecutesSite r t 0x5d2
  at5d5 : ExecutesSite r t 0x5d5
  at5db : ExecutesSite r t 0x5db
  at5e2 : ExecutesSite r t 0x5e2
  at5e7 : ExecutesSite r t 0x5e7
  at5ee : ExecutesSite r t 0x5ee
  at5f3 : ExecutesSite r t 0x5f3
  at5f6 : ExecutesSite r t 0x5f6
  at5fa : ExecutesSite r t 0x5fa
  at600 : ExecutesSite r t 0x600
  at606 : ExecutesSite r t 0x606
  at610 : ExecutesSite r t 0x610
  at612 : ExecutesSite r t 0x612
  at614 : ExecutesSite r t 0x614
  at61e : ExecutesSite r t 0x61e
  at622 : ExecutesSite r t 0x622
  at625 : ExecutesSite r t 0x625
  at627 : ExecutesSite r t 0x627
  at62b : ExecutesSite r t 0x62b
  at62f : ExecutesSite r t 0x62f
  at633 : ExecutesSite r t 0x633
  at637 : ExecutesSite r t 0x637
  at63c : ExecutesSite r t 0x63c
  at640 : ExecutesSite r t 0x640
  at647 : ExecutesSite r t 0x647
  at64e : ExecutesSite r t 0x64e
  at651 : ExecutesSite r t 0x651
  at654 : ExecutesSite r t 0x654
  at657 : ExecutesSite r t 0x657
  at65a : ExecutesSite r t 0x65a
  at65f : ExecutesSite r t 0x65f
  at662 : ExecutesSite r t 0x662
  at665 : ExecutesSite r t 0x665

theorem SenderTcpSites.range {r : KernelRun} {t : Nat} (h : SenderTcpSites r t) :
    SiteRange r t 0x5c8 0x668 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x5ce) (h.at5c8) (by decide +kernel))
    (SiteRange.one (b := 0x5d2) (h.at5ce) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x5d5) (h.at5d2) (by decide +kernel))
    (SiteRange.one (b := 0x5db) (h.at5d5) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x5e2) (h.at5db) (by decide +kernel))
    (SiteRange.one (b := 0x5e7) (h.at5e2) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x5ee) (h.at5e7) (by decide +kernel))
    (SiteRange.one (b := 0x5f3) (h.at5ee) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x5f6) (h.at5f3) (by decide +kernel))
    (SiteRange.one (b := 0x5fa) (h.at5f6) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x600) (h.at5fa) (by decide +kernel))
    (SiteRange.one (b := 0x606) (h.at600) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x610) (h.at606) (by decide +kernel))
    (SiteRange.one (b := 0x612) (h.at610) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x614) (h.at612) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x61e) (h.at614) (by decide +kernel))
    (SiteRange.one (b := 0x622) (h.at61e) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x625) (h.at622) (by decide +kernel))
    (SiteRange.one (b := 0x627) (h.at625) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x62b) (h.at627) (by decide +kernel))
    (SiteRange.one (b := 0x62f) (h.at62b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x633) (h.at62f) (by decide +kernel))
    (SiteRange.one (b := 0x637) (h.at633) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x63c) (h.at637) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x640) (h.at63c) (by decide +kernel))
    (SiteRange.one (b := 0x647) (h.at640) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x64e) (h.at647) (by decide +kernel))
    (SiteRange.one (b := 0x651) (h.at64e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x654) (h.at651) (by decide +kernel))
    (SiteRange.one (b := 0x657) (h.at654) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x65a) (h.at657) (by decide +kernel))
    (SiteRange.one (b := 0x65f) (h.at65a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x662) (h.at65f) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x665) (h.at662) (by decide +kernel))
    (SiteRange.one (b := 0x668) (h.at665) (by decide +kernel))))))))

structure SenderChecksumSites (r : KernelRun) (t : Nat) : Prop where
  at668 : ExecutesSite r t 0x668
  at66a : ExecutesSite r t 0x66a
  at66d : ExecutesSite r t 0x66d
  at670 : ExecutesSite r t 0x670
  at673 : ExecutesSite r t 0x673
  at678 : ExecutesSite r t 0x678
  at67e : ExecutesSite r t 0x67e
  at682 : ExecutesSite r t 0x682
  at685 : ExecutesSite r t 0x685
  at687 : ExecutesSite r t 0x687
  at68b : ExecutesSite r t 0x68b
  at68f : ExecutesSite r t 0x68f
  at692 : ExecutesSite r t 0x692
  at695 : ExecutesSite r t 0x695
  at697 : ExecutesSite r t 0x697
  at69a : ExecutesSite r t 0x69a
  at69c : ExecutesSite r t 0x69c
  at6a2 : ExecutesSite r t 0x6a2
  at6a5 : ExecutesSite r t 0x6a5
  at6a7 : ExecutesSite r t 0x6a7
  at6ac : ExecutesSite r t 0x6ac
  at6ae : ExecutesSite r t 0x6ae
  at6b3 : ExecutesSite r t 0x6b3
  at6b5 : ExecutesSite r t 0x6b5
  at6b8 : ExecutesSite r t 0x6b8
  at6ba : ExecutesSite r t 0x6ba
  at6bc : ExecutesSite r t 0x6bc
  at6be : ExecutesSite r t 0x6be
  at6c0 : ExecutesSite r t 0x6c0
  at6c2 : ExecutesSite r t 0x6c2
  at6c6 : ExecutesSite r t 0x6c6
  at6cd : ExecutesSite r t 0x6cd
  at6cf : ExecutesSite r t 0x6cf
  at6d6 : ExecutesSite r t 0x6d6
  at6d9 : ExecutesSite r t 0x6d9

theorem SenderChecksumSites.range {r : KernelRun} {t : Nat} (h : SenderChecksumSites r t) :
    SiteRange r t 0x668 0x6db :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x66a) (h.at668) (by decide +kernel))
    (SiteRange.one (b := 0x66d) (h.at66a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x670) (h.at66d) (by decide +kernel))
    (SiteRange.one (b := 0x673) (h.at670) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x678) (h.at673) (by decide +kernel))
    (SiteRange.one (b := 0x67e) (h.at678) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x682) (h.at67e) (by decide +kernel))
    (SiteRange.one (b := 0x685) (h.at682) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x687) (h.at685) (by decide +kernel))
    (SiteRange.one (b := 0x68b) (h.at687) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x68f) (h.at68b) (by decide +kernel))
    (SiteRange.one (b := 0x692) (h.at68f) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x695) (h.at692) (by decide +kernel))
    (SiteRange.one (b := 0x697) (h.at695) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x69a) (h.at697) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x69c) (h.at69a) (by decide +kernel))
    (SiteRange.one (b := 0x6a2) (h.at69c) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6a5) (h.at6a2) (by decide +kernel))
    (SiteRange.one (b := 0x6a7) (h.at6a5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x6ac) (h.at6a7) (by decide +kernel))
    (SiteRange.one (b := 0x6ae) (h.at6ac) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6b3) (h.at6ae) (by decide +kernel))
    (SiteRange.one (b := 0x6b5) (h.at6b3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x6b8) (h.at6b5) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x6ba) (h.at6b8) (by decide +kernel))
    (SiteRange.one (b := 0x6bc) (h.at6ba) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6be) (h.at6bc) (by decide +kernel))
    (SiteRange.one (b := 0x6c0) (h.at6be) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x6c2) (h.at6c0) (by decide +kernel))
    (SiteRange.one (b := 0x6c6) (h.at6c2) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6cd) (h.at6c6) (by decide +kernel))
    (SiteRange.one (b := 0x6cf) (h.at6cd) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x6d6) (h.at6cf) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x6d9) (h.at6d6) (by decide +kernel))
    (SiteRange.one (b := 0x6db) (h.at6d9) (by decide +kernel))))))))

structure SenderExitSites (r : KernelRun) (t : Nat) : Prop where
  at6db : ExecutesSite r t 0x6db
  at6e0 : ExecutesSite r t 0x6e0
  at6e2 : ExecutesSite r t 0x6e2
  at6e4 : ExecutesSite r t 0x6e4
  at6e9 : ExecutesSite r t 0x6e9
  at6ec : ExecutesSite r t 0x6ec
  at6ef : ExecutesSite r t 0x6ef
  at6f4 : ExecutesSite r t 0x6f4
  at6f7 : ExecutesSite r t 0x6f7
  at6f9 : ExecutesSite r t 0x6f9
  at6ff : ExecutesSite r t 0x6ff
  at701 : ExecutesSite r t 0x701
  at703 : ExecutesSite r t 0x703
  at707 : ExecutesSite r t 0x707
  at709 : ExecutesSite r t 0x709
  at70d : ExecutesSite r t 0x70d
  at70f : ExecutesSite r t 0x70f
  at716 : ExecutesSite r t 0x716
  at71d : ExecutesSite r t 0x71d
  at722 : ExecutesSite r t 0x722
  at729 : ExecutesSite r t 0x729
  at72d : ExecutesSite r t 0x72d
  at734 : ExecutesSite r t 0x734
  at736 : ExecutesSite r t 0x736
  at73a : ExecutesSite r t 0x73a
  at73b : ExecutesSite r t 0x73b
  at73d : ExecutesSite r t 0x73d
  at73f : ExecutesSite r t 0x73f
  at741 : ExecutesSite r t 0x741
  at743 : ExecutesSite r t 0x743
  at744 : ExecutesSite r t 0x744
  at745 : ExecutesSite r t 0x745
  at74c : ExecutesSite r t 0x74c
  at751 : ExecutesSite r t 0x751
  at758 : ExecutesSite r t 0x758

theorem SenderExitSites.range {r : KernelRun} {t : Nat} (h : SenderExitSites r t) :
    SiteRange r t 0x6db 0x75d :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6e0) (h.at6db) (by decide +kernel))
    (SiteRange.one (b := 0x6e2) (h.at6e0) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x6e4) (h.at6e2) (by decide +kernel))
    (SiteRange.one (b := 0x6e9) (h.at6e4) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6ec) (h.at6e9) (by decide +kernel))
    (SiteRange.one (b := 0x6ef) (h.at6ec) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x6f4) (h.at6ef) (by decide +kernel))
    (SiteRange.one (b := 0x6f7) (h.at6f4) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x6f9) (h.at6f7) (by decide +kernel))
    (SiteRange.one (b := 0x6ff) (h.at6f9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x701) (h.at6ff) (by decide +kernel))
    (SiteRange.one (b := 0x703) (h.at701) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x707) (h.at703) (by decide +kernel))
    (SiteRange.one (b := 0x709) (h.at707) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x70d) (h.at709) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x70f) (h.at70d) (by decide +kernel))
    (SiteRange.one (b := 0x716) (h.at70f) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x71d) (h.at716) (by decide +kernel))
    (SiteRange.one (b := 0x722) (h.at71d) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x729) (h.at722) (by decide +kernel))
    (SiteRange.one (b := 0x72d) (h.at729) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x734) (h.at72d) (by decide +kernel))
    (SiteRange.one (b := 0x736) (h.at734) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x73a) (h.at736) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x73b) (h.at73a) (by decide +kernel))
    (SiteRange.one (b := 0x73d) (h.at73b) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x73f) (h.at73d) (by decide +kernel))
    (SiteRange.one (b := 0x741) (h.at73f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x743) (h.at741) (by decide +kernel))
    (SiteRange.one (b := 0x744) (h.at743) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x745) (h.at744) (by decide +kernel))
    (SiteRange.one (b := 0x74c) (h.at745) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x751) (h.at74c) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x758) (h.at751) (by decide +kernel))
    (SiteRange.one (b := 0x75d) (h.at758) (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
