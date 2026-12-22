import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure PushSites (r : KernelRun) (t : Nat) : Prop where
  atceb : ExecutesSite r t 0xceb
  atcec : ExecutesSite r t 0xcec
  atcef : ExecutesSite r t 0xcef
  atcf1 : ExecutesSite r t 0xcf1
  atcf3 : ExecutesSite r t 0xcf3
  atcf5 : ExecutesSite r t 0xcf5
  atcf6 : ExecutesSite r t 0xcf6
  atcfc : ExecutesSite r t 0xcfc
  atcff : ExecutesSite r t 0xcff
  atd01 : ExecutesSite r t 0xd01
  atd04 : ExecutesSite r t 0xd04
  atd0a : ExecutesSite r t 0xd0a
  atd10 : ExecutesSite r t 0xd10
  atd12 : ExecutesSite r t 0xd12
  atd18 : ExecutesSite r t 0xd18
  atd1f : ExecutesSite r t 0xd1f
  atd22 : ExecutesSite r t 0xd22
  atd28 : ExecutesSite r t 0xd28
  atd2e : ExecutesSite r t 0xd2e
  atd35 : ExecutesSite r t 0xd35
  atd3b : ExecutesSite r t 0xd3b
  atd3e : ExecutesSite r t 0xd3e
  atd42 : ExecutesSite r t 0xd42
  atd44 : ExecutesSite r t 0xd44
  atd4a : ExecutesSite r t 0xd4a
  atd4d : ExecutesSite r t 0xd4d
  atd54 : ExecutesSite r t 0xd54
  atd57 : ExecutesSite r t 0xd57
  atd5b : ExecutesSite r t 0xd5b
  atd5e : ExecutesSite r t 0xd5e
  atd61 : ExecutesSite r t 0xd61
  atd65 : ExecutesSite r t 0xd65
  atd68 : ExecutesSite r t 0xd68
  atd6d : ExecutesSite r t 0xd6d
  atd70 : ExecutesSite r t 0xd70
  atd75 : ExecutesSite r t 0xd75
  atd77 : ExecutesSite r t 0xd77
  atd79 : ExecutesSite r t 0xd79
  atd7f : ExecutesSite r t 0xd7f
  atd85 : ExecutesSite r t 0xd85
  atd87 : ExecutesSite r t 0xd87
  atd89 : ExecutesSite r t 0xd89
  atd8e : ExecutesSite r t 0xd8e
  atd95 : ExecutesSite r t 0xd95
  atd9c : ExecutesSite r t 0xd9c
  atda2 : ExecutesSite r t 0xda2
  atda8 : ExecutesSite r t 0xda8
  atdab : ExecutesSite r t 0xdab
  atdb2 : ExecutesSite r t 0xdb2
  atdb5 : ExecutesSite r t 0xdb5
  atdb7 : ExecutesSite r t 0xdb7
  atdbe : ExecutesSite r t 0xdbe
  atdc1 : ExecutesSite r t 0xdc1
  atdc4 : ExecutesSite r t 0xdc4
  atdca : ExecutesSite r t 0xdca
  atdcc : ExecutesSite r t 0xdcc
  atdd1 : ExecutesSite r t 0xdd1
  atdd3 : ExecutesSite r t 0xdd3
  atdd4 : ExecutesSite r t 0xdd4
  atdd6 : ExecutesSite r t 0xdd6
  atdd8 : ExecutesSite r t 0xdd8
  atdda : ExecutesSite r t 0xdda
  atddb : ExecutesSite r t 0xddb

theorem PushSites.range {r : KernelRun} {t : Nat} (h : PushSites r t) :
    SiteRange r t 0xceb 0xddc :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcec) (h.atceb) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xcef) (h.atcec) (by decide +kernel))
    (SiteRange.one (b := 0xcf1) (h.atcef) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcf3) (h.atcf1) (by decide +kernel))
    (SiteRange.one (b := 0xcf5) (h.atcf3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xcf6) (h.atcf5) (by decide +kernel))
    (SiteRange.one (b := 0xcfc) (h.atcf6) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcff) (h.atcfc) (by decide +kernel))
    (SiteRange.one (b := 0xd01) (h.atcff) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd04) (h.atd01) (by decide +kernel))
    (SiteRange.one (b := 0xd0a) (h.atd04) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd10) (h.atd0a) (by decide +kernel))
    (SiteRange.one (b := 0xd12) (h.atd10) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd18) (h.atd12) (by decide +kernel))
    (SiteRange.one (b := 0xd1f) (h.atd18) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd22) (h.atd1f) (by decide +kernel))
    (SiteRange.one (b := 0xd28) (h.atd22) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd2e) (h.atd28) (by decide +kernel))
    (SiteRange.one (b := 0xd35) (h.atd2e) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd3b) (h.atd35) (by decide +kernel))
    (SiteRange.one (b := 0xd3e) (h.atd3b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd42) (h.atd3e) (by decide +kernel))
    (SiteRange.one (b := 0xd44) (h.atd42) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd4a) (h.atd44) (by decide +kernel))
    (SiteRange.one (b := 0xd4d) (h.atd4a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd54) (h.atd4d) (by decide +kernel))
    (SiteRange.one (b := 0xd57) (h.atd54) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd5b) (h.atd57) (by decide +kernel))
    (SiteRange.one (b := 0xd5e) (h.atd5b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd61) (h.atd5e) (by decide +kernel))
    (SiteRange.one (b := 0xd65) (h.atd61) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd68) (h.atd65) (by decide +kernel))
    (SiteRange.one (b := 0xd6d) (h.atd68) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd70) (h.atd6d) (by decide +kernel))
    (SiteRange.one (b := 0xd75) (h.atd70) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd77) (h.atd75) (by decide +kernel))
    (SiteRange.one (b := 0xd79) (h.atd77) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd7f) (h.atd79) (by decide +kernel))
    (SiteRange.one (b := 0xd85) (h.atd7f) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd87) (h.atd85) (by decide +kernel))
    (SiteRange.one (b := 0xd89) (h.atd87) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xd8e) (h.atd89) (by decide +kernel))
    (SiteRange.one (b := 0xd95) (h.atd8e) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xd9c) (h.atd95) (by decide +kernel))
    (SiteRange.one (b := 0xda2) (h.atd9c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xda8) (h.atda2) (by decide +kernel))
    (SiteRange.one (b := 0xdab) (h.atda8) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xdb2) (h.atdab) (by decide +kernel))
    (SiteRange.one (b := 0xdb5) (h.atdb2) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xdb7) (h.atdb5) (by decide +kernel))
    (SiteRange.one (b := 0xdbe) (h.atdb7) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xdc1) (h.atdbe) (by decide +kernel))
    (SiteRange.one (b := 0xdc4) (h.atdc1) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xdca) (h.atdc4) (by decide +kernel))
    (SiteRange.one (b := 0xdcc) (h.atdca) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xdd1) (h.atdcc) (by decide +kernel))
    (SiteRange.one (b := 0xdd3) (h.atdd1) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xdd4) (h.atdd3) (by decide +kernel))
    (SiteRange.one (b := 0xdd6) (h.atdd4) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xdd8) (h.atdd6) (by decide +kernel))
    (SiteRange.one (b := 0xdda) (h.atdd8) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xddb) (h.atdda) (by decide +kernel))
    (SiteRange.one (b := 0xddc) (h.atddb) (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
