import Harness.Proofs.ServiceWallTimeSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime

structure Starts (r : KernelRun) (t : Nat) : Prop where
  atf77 : ExecutesSite r t 0xf77
  atf78 : ExecutesSite r t 0xf78
  atf7b : ExecutesSite r t 0xf7b
  atf7d : ExecutesSite r t 0xf7d
  atf7f : ExecutesSite r t 0xf7f
  atf82 : ExecutesSite r t 0xf82
  atf87 : ExecutesSite r t 0xf87
  atf8e : ExecutesSite r t 0xf8e
  atf8f : ExecutesSite r t 0xf8f
  atf92 : ExecutesSite r t 0xf92
  atf94 : ExecutesSite r t 0xf94
  atf95 : ExecutesSite r t 0xf95
  atf99 : ExecutesSite r t 0xf99
  atf9c : ExecutesSite r t 0xf9c
  atfa0 : ExecutesSite r t 0xfa0
  atfa3 : ExecutesSite r t 0xfa3
  atfa8 : ExecutesSite r t 0xfa8
  atfab : ExecutesSite r t 0xfab
  atfae : ExecutesSite r t 0xfae
  atfb1 : ExecutesSite r t 0xfb1
  atfb5 : ExecutesSite r t 0xfb5
  atfbd : ExecutesSite r t 0xfbd
  atfc4 : ExecutesSite r t 0xfc4
  atfcb : ExecutesSite r t 0xfcb
  atfcf : ExecutesSite r t 0xfcf
  atfd6 : ExecutesSite r t 0xfd6
  atfda : ExecutesSite r t 0xfda
  atfe0 : ExecutesSite r t 0xfe0
  atfe4 : ExecutesSite r t 0xfe4
  atfe6 : ExecutesSite r t 0xfe6
  atfe9 : ExecutesSite r t 0xfe9
  atfec : ExecutesSite r t 0xfec
  atfef : ExecutesSite r t 0xfef
  atff2 : ExecutesSite r t 0xff2
  atff4 : ExecutesSite r t 0xff4
  atff7 : ExecutesSite r t 0xff7
  atffb : ExecutesSite r t 0xffb
  atffc : ExecutesSite r t 0xffc
  atffe : ExecutesSite r t 0xffe
  atfff : ExecutesSite r t 0xfff

theorem Starts.range {r : KernelRun} {t : Nat} (h : Starts r t) :
    SiteRange r t 0xf77 0x1000 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf78) h.atf77 (by decide +kernel))
    (SiteRange.one (b := 0xf7b) h.atf78 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf7d) h.atf7b (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xf7f) h.atf7d (by decide +kernel))
    (SiteRange.one (b := 0xf82) h.atf7f (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf87) h.atf82 (by decide +kernel))
    (SiteRange.one (b := 0xf8e) h.atf87 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf8f) h.atf8e (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xf92) h.atf8f (by decide +kernel))
    (SiteRange.one (b := 0xf94) h.atf92 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xf95) h.atf94 (by decide +kernel))
    (SiteRange.one (b := 0xf99) h.atf95 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xf9c) h.atf99 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xfa0) h.atf9c (by decide +kernel))
    (SiteRange.one (b := 0xfa3) h.atfa0 (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xfa8) h.atfa3 (by decide +kernel))
    (SiteRange.one (b := 0xfab) h.atfa8 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xfae) h.atfab (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xfb1) h.atfae (by decide +kernel))
    (SiteRange.one (b := 0xfb5) h.atfb1 (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xfbd) h.atfb5 (by decide +kernel))
    (SiteRange.one (b := 0xfc4) h.atfbd (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xfcb) h.atfc4 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xfcf) h.atfcb (by decide +kernel))
    (SiteRange.one (b := 0xfd6) h.atfcf (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xfda) h.atfd6 (by decide +kernel))
    (SiteRange.one (b := 0xfe0) h.atfda (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xfe4) h.atfe0 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xfe6) h.atfe4 (by decide +kernel))
    (SiteRange.one (b := 0xfe9) h.atfe6 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xfec) h.atfe9 (by decide +kernel))
    (SiteRange.one (b := 0xfef) h.atfec (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xff2) h.atfef (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xff4) h.atff2 (by decide +kernel))
    (SiteRange.one (b := 0xff7) h.atff4 (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xffb) h.atff7 (by decide +kernel))
    (SiteRange.one (b := 0xffc) h.atffb (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xffe) h.atffc (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xfff) h.atffe (by decide +kernel))
    (SiteRange.one (b := 0x1000) h.atfff (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
