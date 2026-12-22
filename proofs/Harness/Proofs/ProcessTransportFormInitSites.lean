import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure InitCallsSites (r : KernelRun) (t : Nat) : Prop where
  at13d4 : ExecutesSite r t 0x13d4
  at13db : ExecutesSite r t 0x13db
  at13e0 : ExecutesSite r t 0x13e0
  at13e7 : ExecutesSite r t 0x13e7
  at13ec : ExecutesSite r t 0x13ec
  at13f3 : ExecutesSite r t 0x13f3

theorem InitCallsSites.range {r : KernelRun} {t : Nat} (h : InitCallsSites r t) :
    SiteRange r t 0x13d4 0x13f8 :=
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x13db) (h.at13d4) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x13e0) (h.at13db) (by decide +kernel))
    (SiteRange.one (b := 0x13e7) (h.at13e0) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x13ec) (h.at13e7) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x13f3) (h.at13ec) (by decide +kernel))
    (SiteRange.one (b := 0x13f8) (h.at13f3) (by decide +kernel)))))

structure InitStreamSites (r : KernelRun) (t : Nat) : Prop where
  at1ebaa : ExecutesSite r t 0x1ebaa
  at1ebab : ExecutesSite r t 0x1ebab
  at1ebae : ExecutesSite r t 0x1ebae
  at1ebb3 : ExecutesSite r t 0x1ebb3
  at1ebb5 : ExecutesSite r t 0x1ebb5
  at1ebb6 : ExecutesSite r t 0x1ebb6

theorem InitStreamSites.range {r : KernelRun} {t : Nat} (h : InitStreamSites r t) :
    SiteRange r t 0x1ebaa 0x1ebbb :=
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1ebab) (h.at1ebaa) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1ebae) (h.at1ebab) (by decide +kernel))
    (SiteRange.one (b := 0x1ebb3) (h.at1ebae) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x1ebb5) (h.at1ebb3) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1ebb6) (h.at1ebb5) (by decide +kernel))
    (SiteRange.one (b := 0x1ebbb) (h.at1ebb6) (by decide +kernel)))))

structure InitConfigSites (r : KernelRun) (t : Nat) : Prop where
  at1f26f : ExecutesSite r t 0x1f26f
  at1f270 : ExecutesSite r t 0x1f270
  at1f273 : ExecutesSite r t 0x1f273
  at1f278 : ExecutesSite r t 0x1f278
  at1f27a : ExecutesSite r t 0x1f27a
  at1f27b : ExecutesSite r t 0x1f27b

theorem InitConfigSites.range {r : KernelRun} {t : Nat} (h : InitConfigSites r t) :
    SiteRange r t 0x1f26f 0x1f280 :=
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1f270) (h.at1f26f) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1f273) (h.at1f270) (by decide +kernel))
    (SiteRange.one (b := 0x1f278) (h.at1f273) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x1f27a) (h.at1f278) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1f27b) (h.at1f27a) (by decide +kernel))
    (SiteRange.one (b := 0x1f280) (h.at1f27b) (by decide +kernel)))))

structure InitRootsSites (r : KernelRun) (t : Nat) : Prop where
  at260f5 : ExecutesSite r t 0x260f5
  at260f6 : ExecutesSite r t 0x260f6
  at260f9 : ExecutesSite r t 0x260f9
  at260fe : ExecutesSite r t 0x260fe
  at26100 : ExecutesSite r t 0x26100
  at26101 : ExecutesSite r t 0x26101

theorem InitRootsSites.range {r : KernelRun} {t : Nat} (h : InitRootsSites r t) :
    SiteRange r t 0x260f5 0x26106 :=
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x260f6) (h.at260f5) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x260f9) (h.at260f6) (by decide +kernel))
    (SiteRange.one (b := 0x260fe) (h.at260f9) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x26100) (h.at260fe) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x26101) (h.at26100) (by decide +kernel))
    (SiteRange.one (b := 0x26106) (h.at26101) (by decide +kernel)))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
