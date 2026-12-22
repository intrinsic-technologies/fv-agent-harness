import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure AckSites (r : KernelRun) (t : Nat) : Prop where
  atef7 : ExecutesSite r t 0xef7
  atefd : ExecutesSite r t 0xefd
  ateff : ExecutesSite r t 0xeff
  atf01 : ExecutesSite r t 0xf01
  atf03 : ExecutesSite r t 0xf03
  atf09 : ExecutesSite r t 0xf09
  atf0b : ExecutesSite r t 0xf0b
  atf0d : ExecutesSite r t 0xf0d
  atf0f : ExecutesSite r t 0xf0f
  atf10 : ExecutesSite r t 0xf10
  atf13 : ExecutesSite r t 0xf13
  atf15 : ExecutesSite r t 0xf15
  atf16 : ExecutesSite r t 0xf16
  atf18 : ExecutesSite r t 0xf18
  atf1b : ExecutesSite r t 0xf1b
  atf22 : ExecutesSite r t 0xf22
  atf26 : ExecutesSite r t 0xf26
  atf2d : ExecutesSite r t 0xf2d
  atf30 : ExecutesSite r t 0xf30
  atf35 : ExecutesSite r t 0xf35
  atf3c : ExecutesSite r t 0xf3c
  atf42 : ExecutesSite r t 0xf42
  atf4c : ExecutesSite r t 0xf4c
  atf57 : ExecutesSite r t 0xf57
  atf5d : ExecutesSite r t 0xf5d
  atf5f : ExecutesSite r t 0xf5f
  atf64 : ExecutesSite r t 0xf64
  atf6b : ExecutesSite r t 0xf6b
  atf72 : ExecutesSite r t 0xf72
  atf73 : ExecutesSite r t 0xf73
  atf75 : ExecutesSite r t 0xf75
  atf76 : ExecutesSite r t 0xf76

theorem AckSites.range {r : KernelRun} {t : Nat} (h : AckSites r t) :
    SiteRange r t 0xef7 0xf77 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xefd) (h.atef7) (by decide +kernel))
    (SiteRange.one (b := 0xeff) (h.atefd) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf01) (h.ateff) (by decide +kernel))
    (SiteRange.one (b := 0xf03) (h.atf01) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf09) (h.atf03) (by decide +kernel))
    (SiteRange.one (b := 0xf0b) (h.atf09) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf0d) (h.atf0b) (by decide +kernel))
    (SiteRange.one (b := 0xf0f) (h.atf0d) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf10) (h.atf0f) (by decide +kernel))
    (SiteRange.one (b := 0xf13) (h.atf10) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf15) (h.atf13) (by decide +kernel))
    (SiteRange.one (b := 0xf16) (h.atf15) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf18) (h.atf16) (by decide +kernel))
    (SiteRange.one (b := 0xf1b) (h.atf18) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf22) (h.atf1b) (by decide +kernel))
    (SiteRange.one (b := 0xf26) (h.atf22) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf2d) (h.atf26) (by decide +kernel))
    (SiteRange.one (b := 0xf30) (h.atf2d) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf35) (h.atf30) (by decide +kernel))
    (SiteRange.one (b := 0xf3c) (h.atf35) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf42) (h.atf3c) (by decide +kernel))
    (SiteRange.one (b := 0xf4c) (h.atf42) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf57) (h.atf4c) (by decide +kernel))
    (SiteRange.one (b := 0xf5d) (h.atf57) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf5f) (h.atf5d) (by decide +kernel))
    (SiteRange.one (b := 0xf64) (h.atf5f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf6b) (h.atf64) (by decide +kernel))
    (SiteRange.one (b := 0xf72) (h.atf6b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf73) (h.atf72) (by decide +kernel))
    (SiteRange.one (b := 0xf75) (h.atf73) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf76) (h.atf75) (by decide +kernel))
    (SiteRange.one (b := 0xf77) (h.atf76) (by decide +kernel)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
