import Harness.Proofs.ProcessTransportConnectSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites

structure SetupSites (r : KernelRun) (t : Nat) : Prop where
  at27d : ExecutesSite r t 0x27d
  at27e : ExecutesSite r t 0x27e
  at281 : ExecutesSite r t 0x281
  at285 : ExecutesSite r t 0x285
  at28c : ExecutesSite r t 0x28c
  at28f : ExecutesSite r t 0x28f
  at293 : ExecutesSite r t 0x293
  at29a : ExecutesSite r t 0x29a
  at2a1 : ExecutesSite r t 0x2a1
  at2a2 : ExecutesSite r t 0x2a2

theorem SetupSites.range {r : KernelRun} {t : Nat} (h : SetupSites r t) :
    SiteRange r t 0x27d 0x2a3 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x27e) (h.at27d) (by decide +kernel))
    (SiteRange.one (b := 0x281) (h.at27e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x285) (h.at281) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x28c) (h.at285) (by decide +kernel))
    (SiteRange.one (b := 0x28f) (h.at28c) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x293) (h.at28f) (by decide +kernel))
    (SiteRange.one (b := 0x29a) (h.at293) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2a1) (h.at29a) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x2a2) (h.at2a1) (by decide +kernel))
    (SiteRange.one (b := 0x2a3) (h.at2a2) (by decide +kernel))))))

structure SeedSites (r : KernelRun) (t : Nat) : Prop where
  at2a3 : ExecutesSite r t 0x2a3
  at2a4 : ExecutesSite r t 0x2a4
  at2a7 : ExecutesSite r t 0x2a7
  at2a9 : ExecutesSite r t 0x2a9
  at2ab : ExecutesSite r t 0x2ab
  at2ac : ExecutesSite r t 0x2ac
  at2ad : ExecutesSite r t 0x2ad
  at2b0 : ExecutesSite r t 0x2b0
  at2b3 : ExecutesSite r t 0x2b3
  at2b7 : ExecutesSite r t 0x2b7
  at2bc : ExecutesSite r t 0x2bc
  at2c1 : ExecutesSite r t 0x2c1
  at2c5 : ExecutesSite r t 0x2c5
  at2c9 : ExecutesSite r t 0x2c9
  at2cf : ExecutesSite r t 0x2cf
  at2d3 : ExecutesSite r t 0x2d3
  at2d7 : ExecutesSite r t 0x2d7
  at2da : ExecutesSite r t 0x2da
  at2dd : ExecutesSite r t 0x2dd
  at2e3 : ExecutesSite r t 0x2e3
  at2e6 : ExecutesSite r t 0x2e6
  at2ec : ExecutesSite r t 0x2ec
  at2ee : ExecutesSite r t 0x2ee
  at2f3 : ExecutesSite r t 0x2f3
  at2fa : ExecutesSite r t 0x2fa
  at2fd : ExecutesSite r t 0x2fd
  at2ff : ExecutesSite r t 0x2ff
  at305 : ExecutesSite r t 0x305
  at30c : ExecutesSite r t 0x30c
  at313 : ExecutesSite r t 0x313
  at31a : ExecutesSite r t 0x31a
  at323 : ExecutesSite r t 0x323
  at32a : ExecutesSite r t 0x32a
  at330 : ExecutesSite r t 0x330
  at336 : ExecutesSite r t 0x336
  at340 : ExecutesSite r t 0x340
  at347 : ExecutesSite r t 0x347

theorem SeedSites.range {r : KernelRun} {t : Nat} (h : SeedSites r t) :
    SiteRange r t 0x2a3 0x352 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x2a4) (h.at2a3) (by decide +kernel))
    (SiteRange.one (b := 0x2a7) (h.at2a4) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2a9) (h.at2a7) (by decide +kernel))
    (SiteRange.one (b := 0x2ab) (h.at2a9) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x2ac) (h.at2ab) (by decide +kernel))
    (SiteRange.one (b := 0x2ad) (h.at2ac) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2b0) (h.at2ad) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x2b3) (h.at2b0) (by decide +kernel))
    (SiteRange.one (b := 0x2b7) (h.at2b3) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x2bc) (h.at2b7) (by decide +kernel))
    (SiteRange.one (b := 0x2c1) (h.at2bc) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2c5) (h.at2c1) (by decide +kernel))
    (SiteRange.one (b := 0x2c9) (h.at2c5) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x2cf) (h.at2c9) (by decide +kernel))
    (SiteRange.one (b := 0x2d3) (h.at2cf) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2d7) (h.at2d3) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x2da) (h.at2d7) (by decide +kernel))
    (SiteRange.one (b := 0x2dd) (h.at2da) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x2e3) (h.at2dd) (by decide +kernel))
    (SiteRange.one (b := 0x2e6) (h.at2e3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2ec) (h.at2e6) (by decide +kernel))
    (SiteRange.one (b := 0x2ee) (h.at2ec) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x2f3) (h.at2ee) (by decide +kernel))
    (SiteRange.one (b := 0x2fa) (h.at2f3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x2fd) (h.at2fa) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x2ff) (h.at2fd) (by decide +kernel))
    (SiteRange.one (b := 0x305) (h.at2ff) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x30c) (h.at305) (by decide +kernel))
    (SiteRange.one (b := 0x313) (h.at30c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x31a) (h.at313) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x323) (h.at31a) (by decide +kernel))
    (SiteRange.one (b := 0x32a) (h.at323) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x330) (h.at32a) (by decide +kernel))
    (SiteRange.one (b := 0x336) (h.at330) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x340) (h.at336) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x347) (h.at340) (by decide +kernel))
    (SiteRange.one (b := 0x352) (h.at347) (by decide +kernel))))))))

structure AwaitSites (r : KernelRun) (t : Nat) : Prop where
  at352 : ExecutesSite r t 0x352
  at357 : ExecutesSite r t 0x357
  at35e : ExecutesSite r t 0x35e
  at361 : ExecutesSite r t 0x361
  at367 : ExecutesSite r t 0x367
  at36a : ExecutesSite r t 0x36a
  at36c : ExecutesSite r t 0x36c
  at371 : ExecutesSite r t 0x371
  at374 : ExecutesSite r t 0x374
  at376 : ExecutesSite r t 0x376
  at379 : ExecutesSite r t 0x379
  at37c : ExecutesSite r t 0x37c
  at37e : ExecutesSite r t 0x37e
  at384 : ExecutesSite r t 0x384
  at389 : ExecutesSite r t 0x389
  at38b : ExecutesSite r t 0x38b
  at38d : ExecutesSite r t 0x38d
  at392 : ExecutesSite r t 0x392
  at394 : ExecutesSite r t 0x394
  at396 : ExecutesSite r t 0x396
  at399 : ExecutesSite r t 0x399
  at39b : ExecutesSite r t 0x39b
  at3a2 : ExecutesSite r t 0x3a2
  at3a9 : ExecutesSite r t 0x3a9
  at3ac : ExecutesSite r t 0x3ac

theorem AwaitSites.range {r : KernelRun} {t : Nat} (h : AwaitSites r t) :
    SiteRange r t 0x352 0x3b1 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x357) (h.at352) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x35e) (h.at357) (by decide +kernel))
    (SiteRange.one (b := 0x361) (h.at35e) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x367) (h.at361) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x36a) (h.at367) (by decide +kernel))
    (SiteRange.one (b := 0x36c) (h.at36a) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x371) (h.at36c) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x374) (h.at371) (by decide +kernel))
    (SiteRange.one (b := 0x376) (h.at374) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x379) (h.at376) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x37c) (h.at379) (by decide +kernel))
    (SiteRange.one (b := 0x37e) (h.at37c) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x384) (h.at37e) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x389) (h.at384) (by decide +kernel))
    (SiteRange.one (b := 0x38b) (h.at389) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x38d) (h.at38b) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x392) (h.at38d) (by decide +kernel))
    (SiteRange.one (b := 0x394) (h.at392) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x396) (h.at394) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x399) (h.at396) (by decide +kernel))
    (SiteRange.one (b := 0x39b) (h.at399) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3a2) (h.at39b) (by decide +kernel))
    (SiteRange.one (b := 0x3a9) (h.at3a2) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x3ac) (h.at3a9) (by decide +kernel))
    (SiteRange.one (b := 0x3b1) (h.at3ac) (by decide +kernel)))))))

structure ExitSites (r : KernelRun) (t : Nat) : Prop where
  at3b1 : ExecutesSite r t 0x3b1
  at3b3 : ExecutesSite r t 0x3b3
  at3b5 : ExecutesSite r t 0x3b5
  at3b7 : ExecutesSite r t 0x3b7
  at3be : ExecutesSite r t 0x3be
  at3c0 : ExecutesSite r t 0x3c0
  at3c2 : ExecutesSite r t 0x3c2
  at3c5 : ExecutesSite r t 0x3c5
  at3c8 : ExecutesSite r t 0x3c8
  at3ca : ExecutesSite r t 0x3ca
  at3cc : ExecutesSite r t 0x3cc
  at3d3 : ExecutesSite r t 0x3d3
  at3da : ExecutesSite r t 0x3da
  at3e4 : ExecutesSite r t 0x3e4
  at3e9 : ExecutesSite r t 0x3e9
  at3ed : ExecutesSite r t 0x3ed
  at3ee : ExecutesSite r t 0x3ee
  at3f0 : ExecutesSite r t 0x3f0
  at3f2 : ExecutesSite r t 0x3f2
  at3f3 : ExecutesSite r t 0x3f3

theorem ExitSites.range {r : KernelRun} {t : Nat} (h : ExitSites r t) :
    SiteRange r t 0x3b1 0x3f4 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3b3) (h.at3b1) (by decide +kernel))
    (SiteRange.one (b := 0x3b5) (h.at3b3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x3b7) (h.at3b5) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x3be) (h.at3b7) (by decide +kernel))
    (SiteRange.one (b := 0x3c0) (h.at3be) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3c2) (h.at3c0) (by decide +kernel))
    (SiteRange.one (b := 0x3c5) (h.at3c2) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x3c8) (h.at3c5) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x3ca) (h.at3c8) (by decide +kernel))
    (SiteRange.one (b := 0x3cc) (h.at3ca) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3d3) (h.at3cc) (by decide +kernel))
    (SiteRange.one (b := 0x3da) (h.at3d3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x3e4) (h.at3da) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x3e9) (h.at3e4) (by decide +kernel))
    (SiteRange.one (b := 0x3ed) (h.at3e9) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x3ee) (h.at3ed) (by decide +kernel))
    (SiteRange.one (b := 0x3f0) (h.at3ee) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x3f2) (h.at3f0) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x3f3) (h.at3f2) (by decide +kernel))
    (SiteRange.one (b := 0x3f4) (h.at3f3) (by decide +kernel)))))))

structure ConfigureSites (r : KernelRun) (t : Nat) : Prop where
  at1519 : ExecutesSite r t 0x1519
  at1523 : ExecutesSite r t 0x1523
  at1527 : ExecutesSite r t 0x1527
  at152b : ExecutesSite r t 0x152b
  at1535 : ExecutesSite r t 0x1535
  at1539 : ExecutesSite r t 0x1539
  at1543 : ExecutesSite r t 0x1543
  at1546 : ExecutesSite r t 0x1546
  at154b : ExecutesSite r t 0x154b
  at154e : ExecutesSite r t 0x154e
  at1551 : ExecutesSite r t 0x1551
  at1556 : ExecutesSite r t 0x1556
  at1559 : ExecutesSite r t 0x1559
  at155e : ExecutesSite r t 0x155e
  at1563 : ExecutesSite r t 0x1563

theorem ConfigureSites.range {r : KernelRun} {t : Nat} (h : ConfigureSites r t) :
    SiteRange r t 0x1519 0x1568 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1523) (h.at1519) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1527) (h.at1523) (by decide +kernel))
    (SiteRange.one (b := 0x152b) (h.at1527) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1535) (h.at152b) (by decide +kernel))
    (SiteRange.one (b := 0x1539) (h.at1535) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1543) (h.at1539) (by decide +kernel))
    (SiteRange.one (b := 0x1546) (h.at1543) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x154b) (h.at1546) (by decide +kernel))
    (SiteRange.one (b := 0x154e) (h.at154b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1551) (h.at154e) (by decide +kernel))
    (SiteRange.one (b := 0x1556) (h.at1551) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1559) (h.at1556) (by decide +kernel))
    (SiteRange.one (b := 0x155e) (h.at1559) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1563) (h.at155e) (by decide +kernel))
    (SiteRange.one (b := 0x1568) (h.at1563) (by decide +kernel))))))

theorem ranges {r : KernelRun} {t : Nat} (setup : SetupSites r t) (seed : SeedSites r t)
    (wait : AwaitSites r t) (leave : ExitSites r t) (configure : ConfigureSites r t) :
    SiteRange r t 0x27d 0x3f4 ∧ SiteRange r t 0x1519 0x1568 :=
  ⟨setup.range.join (seed.range.join (wait.range.join leave.range)), configure.range⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
