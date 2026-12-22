import Harness.Proofs.ProcessTransportCloseSitesInterface
import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure CloseBodySites (r : KernelRun) (t : Nat) : Prop where
  atba6 : ExecutesSite r t 0xba6
  atbac : ExecutesSite r t 0xbac
  atbaf : ExecutesSite r t 0xbaf
  atbb2 : ExecutesSite r t 0xbb2
  atbb4 : ExecutesSite r t 0xbb4
  atbb5 : ExecutesSite r t 0xbb5
  atbb8 : ExecutesSite r t 0xbb8
  atbb9 : ExecutesSite r t 0xbb9
  atbba : ExecutesSite r t 0xbba
  atbbf : ExecutesSite r t 0xbbf
  atbc2 : ExecutesSite r t 0xbc2
  atbc9 : ExecutesSite r t 0xbc9
  atbcf : ExecutesSite r t 0xbcf
  atbd5 : ExecutesSite r t 0xbd5
  atbd7 : ExecutesSite r t 0xbd7
  atbdc : ExecutesSite r t 0xbdc
  atbdf : ExecutesSite r t 0xbdf
  atbe1 : ExecutesSite r t 0xbe1
  atbe6 : ExecutesSite r t 0xbe6
  atbe8 : ExecutesSite r t 0xbe8
  atbea : ExecutesSite r t 0xbea
  atbf1 : ExecutesSite r t 0xbf1
  atbf3 : ExecutesSite r t 0xbf3
  atbfb : ExecutesSite r t 0xbfb
  atbfd : ExecutesSite r t 0xbfd
  atc03 : ExecutesSite r t 0xc03
  atc08 : ExecutesSite r t 0xc08
  atc0a : ExecutesSite r t 0xc0a
  atc0c : ExecutesSite r t 0xc0c
  atc11 : ExecutesSite r t 0xc11
  atc15 : ExecutesSite r t 0xc15
  atc16 : ExecutesSite r t 0xc16
  atc17 : ExecutesSite r t 0xc17
  atc21 : ExecutesSite r t 0xc21

theorem CloseBodySites.range {r : KernelRun} {t : Nat} (h : CloseBodySites r t) :
    SiteRange r t 0xba6 0xc22 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xbac) (h.atba6) (by decide +kernel))
    (SiteRange.one (b := 0xbaf) (h.atbac) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xbb2) (h.atbaf) (by decide +kernel))
    (SiteRange.one (b := 0xbb4) (h.atbb2) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xbb5) (h.atbb4) (by decide +kernel))
    (SiteRange.one (b := 0xbb8) (h.atbb5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xbb9) (h.atbb8) (by decide +kernel))
    (SiteRange.one (b := 0xbba) (h.atbb9) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xbbf) (h.atbba) (by decide +kernel))
    (SiteRange.one (b := 0xbc2) (h.atbbf) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xbc9) (h.atbc2) (by decide +kernel))
    (SiteRange.one (b := 0xbcf) (h.atbc9) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xbd5) (h.atbcf) (by decide +kernel))
    (SiteRange.one (b := 0xbd7) (h.atbd5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xbdc) (h.atbd7) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xbdf) (h.atbdc) (by decide +kernel))
    (SiteRange.one (b := 0xbe1) (h.atbdf) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xbe6) (h.atbe1) (by decide +kernel))
    (SiteRange.one (b := 0xbe8) (h.atbe6) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xbea) (h.atbe8) (by decide +kernel))
    (SiteRange.one (b := 0xbf1) (h.atbea) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xbf3) (h.atbf1) (by decide +kernel))
    (SiteRange.one (b := 0xbfb) (h.atbf3) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xbfd) (h.atbfb) (by decide +kernel))
    (SiteRange.one (b := 0xc03) (h.atbfd) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc08) (h.atc03) (by decide +kernel))
    (SiteRange.one (b := 0xc0a) (h.atc08) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc0c) (h.atc0a) (by decide +kernel))
    (SiteRange.one (b := 0xc11) (h.atc0c) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc15) (h.atc11) (by decide +kernel))
    (SiteRange.one (b := 0xc16) (h.atc15) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc17) (h.atc16) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xc21) (h.atc17) (by decide +kernel))
    (SiteRange.one (b := 0xc22) (h.atc21) (by decide +kernel))))))))

structure CloseCallSites (r : KernelRun) (t : Nat) : Prop where
  at1873 : ExecutesSite r t 0x1873

theorem CloseCallSites.range {r : KernelRun} {t : Nat} (h : CloseCallSites r t) :
    SiteRange r t 0x1873 0x1878 :=
    (SiteRange.one (b := 0x1878) (h.at1873) (by decide +kernel))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
